import Mathlib

/-!
# Mizzi's Section 7 cycle-structure conjectures for unstable and TF-cousin graphs

Source: https://arxiv.org/html/2603.27559v5, Sections 1 and 7.
Credit: @Quantum4242
The registered target uses finite connected simple graphs, with no additional
non-bipartite or vertex-determining assumptions.
-/

namespace OMA.S_arxiv_2603_27559_sec7

variable {V : Type*}

/-- A simple cycle, allowing extra chords in the ambient graph. -/
structure Cycle (A : V → V → Prop) (n : ℕ) where
  vertex : ℕ → V
  length_ge : 3 ≤ n
  distinct : ∀ i j, i < n → j < n → vertex i = vertex j → i = j
  step : ∀ i, i + 1 < n → A (vertex i) (vertex (i + 1))
  close : A (vertex (n - 1)) (vertex 0)

/-- Disjointness is about vertices, not just edges. -/
def Separate {A : V → V → Prop} {n m : ℕ}
    (c : Cycle A n) (d : Cycle A m) : Prop :=
  ∀ i j, i < n → j < m → c.vertex i ≠ d.vertex j

def Simple (A : V → V → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ (∀ x y, A x y ↔ A y x)

def Connected (A : V → V → Prop) : Prop :=
  ∀ x y, ∃ n : ℕ, ∃ f : ℕ → V,
    f 0 = x ∧ f n = y ∧ ∀ i, i < n → A (f i) (f (i+1))

def Iso {W : Type*} (A : V → V → Prop) (B : W → W → Prop) : Prop :=
  ∃ e : V ≃ W, ∀ x y, A x y ↔ B (e x) (e y)

def CDC (A : V → V → Prop) (u v : V × Bool) : Prop :=
  u.2 ≠ v.2 ∧ A u.1 v.1

def Asymmetric (A : V → V → Prop) : Prop :=
  ∀ e : V ≃ V, (∀ x y, A x y ↔ A (e x) (e y)) → ∀ x, e x = x

/-- For an asymmetric graph, the expected automorphisms of its CDC
are exactly identity and the simultaneous layer swap. -/
def UnstableAsymmetric (A : V → V → Prop) : Prop :=
  Asymmetric A ∧ ∃ e : (V × Bool) ≃ (V × Bool),
    (∀ x y, CDC A x y ↔ CDC A (e x) (e y)) ∧
    (∃ x, e x ≠ x) ∧ (∃ x, e x ≠ (x.1, !x.2))

def HasTwo (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ c d : Cycle A k, Separate c d

def HasMixed (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ c : Cycle A k, ∃ d : Cycle A (2*k), Separate c d

/-- Mizzi v5 first conjecture, with finite vertex sets relabelled Fin n. -/
def Original1 : Prop :=
  ∀ (n : ℕ) (A B : Fin n → Fin n → Prop),
    Simple A → Simple B → Connected A → Connected B →
    ¬ Iso A B → Iso (CDC A) (CDC B) →
    ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧
      ((HasTwo A k ∧ Nonempty (Cycle B (2*k))) ∨
       (HasTwo B k ∧ Nonempty (Cycle A (2*k))))

/-- Mizzi v5 second conjecture (does not require disjointness). -/
def Original2 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → Prop),
    Simple A → Connected A → UnstableAsymmetric A →
    ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧
      Nonempty (Cycle A k) ∧ Nonempty (Cycle A (2*k))

/-- Stronger conclusion claimed by the paper proof. -/
def Strengthened2 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → Prop),
    Simple A → Connected A → UnstableAsymmetric A →
    ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧ HasMixed A k

theorem main : Original1 ∧ Original2 := by sorry

end OMA.S_arxiv_2603_27559_sec7
