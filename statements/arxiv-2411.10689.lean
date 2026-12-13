import Mathlib

namespace OMA.S_arxiv_2411_10689

abbrev Lang := ℕ → Type
abbrev Model (L : Lang) (X : Type) := ∀ {k : ℕ}, L k → (Fin k → X) → Prop

def pull {L : Lang} {X Y : Type} (A : Model L Y) (f : X → Y) : Model L X :=
  fun r v => A r (f ∘ v)

structure Obj (L : Lang) where
  size : ℕ
  model : Model L (Fin size)

def Emb {L : Lang} (A B : Obj L) (f : Fin A.size → Fin B.size) : Prop :=
  Function.Injective f ∧ ∀ {k} (r : L k) v, A.model r v ↔ B.model r (f ∘ v)

inductive Atom (L : Lang) (k : ℕ) where
  | eqv (i j : Fin k)
  | rel {a : ℕ} (r : L a) (v : Fin a → Fin k)

def Atom.holds {L : Lang} {k : ℕ} {X : Type} (M : Model L X) (x : Fin k → X) :
    Atom L k → Prop
  | .eqv i j => x i = x j
  | .rel r v => M r (x ∘ v)

structure Pattern (L : Lang) (n : ℕ) where
  extra : ℕ
  yes : List (Atom L (n + extra))
  no : List (Atom L (n + extra))

def Pattern.excluded {L : Lang} {n : ℕ} (p : Pattern L n) (B : Obj L)
    (f : Fin n → Fin B.size) : Prop :=
  ∀ y : Fin p.extra → Fin B.size,
    ¬ ((∀ a ∈ p.yes, a.holds B.model (Fin.append f y)) ∧
       (∀ a ∈ p.no, ¬ a.holds B.model (Fin.append f y)))

structure Rules (L : Lang) where
  mem : Obj L → Prop
  forbid : (A : Obj L) → Set (Pattern L A.size)

def Strong {L : Lang} (C : Rules L) (A B : Obj L) (f : Fin A.size → Fin B.size) : Prop :=
  Emb A B f ∧ ∀ (e : Equiv.Perm (Fin A.size))
    (p : Pattern L A.size), p ∈ C.forbid ⟨A.size, pull A.model e⟩ → p.excluded B (f ∘ e)

def Smooth {L : Lang} (C : Rules L) : Prop :=
  (∀ (A B : Obj L) (e : Fin A.size ≃ Fin B.size), Emb A B e → C.mem A → C.mem B) ∧
  (∀ (A B D : Obj L), C.mem A → C.mem B → C.mem D → ∀ f g,
    Strong C A B f → Strong C B D g → Strong C A D (g ∘ f)) ∧
  (∃ E : Model L (Fin 0), C.mem ⟨0,E⟩ ∧ ∀ B, C.mem B →
    Strong C ⟨0,E⟩ B Fin.elim0)

abbrev Maps {L : Lang} := (A B : Obj L) → (Fin A.size → Fin B.size) → Prop

def HasGeneric {L : Lang} (mem : Obj L → Prop) (strong : Maps (L := L)) : Prop :=
  Countable {A // mem A} ∧
  ∀ A B C, mem A → mem B → mem C → ∀ f g, strong A B f → strong A C g →
    ∃ D, mem D ∧ ∃ u v, strong B D u ∧ strong C D v ∧ u ∘ f = v ∘ g

abbrev SumLang (L K : Lang) : Lang := fun a => L a ⊕ K a

def left {L K : Lang} (A : Obj (SumLang L K)) : Obj L :=
  ⟨A.size, fun r v => A.model (.inl r) v⟩

def right {L K : Lang} (A : Obj (SumLang L K)) : Obj K :=
  ⟨A.size, fun r v => A.model (.inr r) v⟩

theorem main : ∀ (L K : Lang), Countable (Σ a, L a) → Countable (Σ a, K a) →
    ∀ (C : Rules L) (D : Rules K), Smooth C → Smooth D →
    HasGeneric C.mem (Strong C) → HasGeneric D.mem (Strong D) →
    HasGeneric (fun A : Obj (SumLang L K) => C.mem (left A) ∧ D.mem (right A))
      (fun A B f => Strong C (left A) (left B) f ∧ Strong D (right A) (right B) f) := by sorry

end OMA.S_arxiv_2411_10689
