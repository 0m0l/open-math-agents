import Mathlib

namespace OMA.S_hp_unique_fold_every_length

inductive Monomer where
  | H
  | P
  deriving DecidableEq

def sqDist (p q : ℤ × ℤ) : ℕ :=
  (p.1 - q.1).natAbs ^ 2 + (p.2 - q.2).natAbs ^ 2

def adj (p q : ℤ × ℤ) : Prop := sqDist p q = 1

instance (p q : ℤ × ℤ) : Decidable (adj p q) :=
  inferInstanceAs (Decidable (sqDist p q = 1))

def IsFold {n : ℕ} (f : Fin n → ℤ × ℤ) : Prop :=
  Function.Injective f ∧
    ∀ i : Fin n, (h : i.val + 1 < n) → adj (f i) (f ⟨i.val + 1, h⟩)

def contacts {n : ℕ} (s : Fin n → Monomer) (f : Fin n → ℤ × ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p =>
    p.1.val + 1 < p.2.val ∧ s p.1 = Monomer.H ∧ s p.2 = Monomer.H ∧
      adj (f p.1) (f p.2))).card

def IsOptimal {n : ℕ} (s : Fin n → Monomer) (f : Fin n → ℤ × ℤ) : Prop :=
  IsFold f ∧ ∀ g : Fin n → ℤ × ℤ, IsFold g → contacts s g ≤ contacts s f

def SameShape {n : ℕ} (f g : Fin n → ℤ × ℤ) : Prop :=
  ∃ T : (ℤ × ℤ) ≃ (ℤ × ℤ),
    (∀ p q : ℤ × ℤ, sqDist (T p) (T q) = sqDist p q) ∧
    ∀ i : Fin n, g i = T (f i)

theorem main : ∀ n : ℕ, 6 ≤ n →
    ∃ s : Fin n → Monomer, ∃ f : Fin n → ℤ × ℤ,
      IsOptimal s f ∧ ∀ g : Fin n → ℤ × ℤ, IsOptimal s g → SameShape f g := by sorry

end OMA.S_hp_unique_fold_every_length
