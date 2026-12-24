import Mathlib

/-!
The coordinate-evaluation construction extends to the opposite of the category
of finite sets and injections. Restriction to order-preserving injections on
nonempty ordinals gives the semi-simplicial space in the question. We also
construct the induced continuous evaluation on its geometric realization.

Use the one-step quotient model for a sphere smashed with a loop space:
collapse the union of the boundary times the loop space and the cube times
the constant loop. Loop spaces use the subspace compact-open topology.
-/
namespace OMA.S_mo_361513
noncomputable section
open scoped Classical
variable {X : Type} [TopologicalSpace X] (b : X)

abbrev Box (n : ℕ) := Fin n → Set.Icc (0 : ℝ) 1
def edge {n : ℕ} (t : Box n) : Prop :=
  ∃ i, (t i).val = 0 ∨ (t i).val = 1

abbrev Loops (n : ℕ) := {f : C(Box n, X) // ∀ t, edge t → f t = b}
abbrev Pair (n : ℕ) := Box n × Loops b n
def wedge {n : ℕ} (x : Pair b n) : Prop :=
  edge x.1 ∨ ∀ t, x.2.val t = b
abbrev Level (n : ℕ) := Quot (fun x y : Pair b n => wedge b x ∧ wedge b y)
def point {n : ℕ} (x : Pair b n) : Level b n := Quot.mk _ x

def plug {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) : Box n :=
  fun j => if h : ∃ k, e k = j then s h.choose else t j

abbrev Diagram := ∀ m n : ℕ, (Fin m ↪ Fin n) → C(Level b n, Level b m)
abbrev Delta (n : ℕ) := {w : Fin n → ℝ // (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1}
abbrev Pieces := Σ p : ℕ, Delta (p+1) × Level b (p+1)

/-- Glue each face of the simplex to the lower summand by its structure map. -/
inductive Glue (d : Diagram b) : Pieces b → Pieces b → Prop
  | face {p q : ℕ} (e : Fin (p+1) ↪ Fin (q+1)) (he : StrictMono e)
      (u : Delta (p+1)) (v : Delta (q+1)) (h₁ : ∀ k, v.val (e k) = u.val k)
      (h₂ : ∀ j, (¬ ∃ k, e k = j) → v.val j = 0) (x : Level b (q+1)) :
      Glue d ⟨q, v, x⟩ ⟨p, u, d _ _ e x⟩

theorem main : ∀ {Y : Type} [TopologicalSpace Y] (y : Y),
    ∃ d : Diagram y,
      (∀ m n (e : Fin m ↪ Fin n) (x : Pair y n),
        ∃ g : Loops y m, (∀ s, g.val s = x.2.val (plug e x.1 s)) ∧
          d m n e (point y x) = point y (x.1 ∘ e, g)) ∧
      (∀ n (x : Level y n), d n n (Function.Embedding.refl _) x = x) ∧
      (∀ l m n (e : Fin l ↪ Fin m) (a : Fin m ↪ Fin n) (x : Level y n),
        d l m e (d m n a x) = d l n (e.trans a) x) ∧
      ∃ ε : C(Quot (Glue y d), Y), ∀ p (u : Delta (p+1)) (x : Pair y (p+1)),
        ε (Quot.mk _ ⟨p, u, point y x⟩) = x.2.val x.1 := by
  sorry
end
end OMA.S_mo_361513
