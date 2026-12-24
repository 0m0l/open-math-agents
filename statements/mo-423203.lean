import Mathlib.CategoryTheory.Abelian.Basic

/-!
# MO 423203. A line bundle realizing a bounded complex

Let W = X × (ℙ¹)^n and π : W → X, where n is the number of differentials.
Use C = coherent sheaves on W and D = the derived category on X.
V i consists of vector bundles pulled back from the first i factors.
Maps between them descend to those factors because the projection has
direct image O. Thus V i is closed under sums and kernels of surjections.
Rows begin at a dummy zero in degree -1. Start with the pullback of the
given complex. Its derived pushforward R is the original complex since
Rπ_* O = O. The value of R on rows failing d² = 0 can be arbitrary.

Here are the standard inputs on W.
* For a bundle B using i < n factors, take T = B ⊗ O(-1)² on the next
  ℙ¹. The two homogeneous coordinates give an epimorphism T → B, and
  Rπ_* T = 0 by the cohomology of O(-1). Write dead for this vanishing.
* Adding a summand T to a term, with incoming component zero, leaves
  R unchanged if T is dead. Indeed, the original row is a subcomplex
  with quotient T in a single degree.
* A complex ending in an epimorphism can be truncated at its kernel.
  The inclusion is a quasi-isomorphism by exactness.
* The line bundle input is the projective bundle formula given in the
  question, composed with π. For a single bundle K the witness is
  O(1) on ℙ(K*) over W. Zero rank is harmless (empty projectivization,
  or use O(-1) on a new ℙ¹ over the zero-rank components).

We construct the new differentials, checking d² = 0 at each step.
The conclusion exhibits a single bundle K on W as well as the final
line bundle realization. Neither realization of a longer row nor
lifting an arbitrary map of derived objects is assumed.
-/

open CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

namespace OMA.S_mo_423203

inductive Row (C : Type 1) [Category.{0} C] [Abelian C] : C → Type 1
  | nil : Row C 0
  | snoc {X Y : C} (p : Row C X) (d : X ⟶ Y) : Row C Y

variable {C : Type 1} [Category.{0} C] [Abelian C] {X Y : C}

def length : {Z : C} → Row C Z → ℕ
  | _, .nil => 0
  | _, .snoc p _ => length p + 1

def fits : {Z : C} → Row C Z → (Z ⟶ Y) → Prop
  | _, .nil, _ => True
  | _, .snoc _ a, d => a ≫ d = 0

def valid (V : C → Prop) : {Z : C} → Row C Z → Prop
  | _, .nil => True
  | Z, .snoc p d => valid V p ∧ V Z ∧ fits p d

noncomputable def single (Z : C) : Row C Z := Row.nil.snoc 0

structure Geometry (C D : Type 1) [Category.{0} C] [Abelian C] [Category.{0} D]
    (n : ℕ) where
  V : ℕ → C → Prop
  dead : C → Prop
  R : ∀ {Z : C}, Row C Z → D
  next : ∀ i Z, V i Z → V (i+1) Z
  sum : ∀ i A T, V i A → V i T → V i (A ⊞ T)
  ker : ∀ i A B (e : A ⟶ B), V i A → V i B → Epi e → V i (kernel e)
  coordinates : ∀ i, i < n → ∀ B, V i B →
    ∃ T, V (i+1) T ∧ dead T ∧ ∃ u : T ⟶ B, Epi u
  add : ∀ {L A B T : C} (p : Row C L) (d : L ⟶ A) (e : A ⟶ B) (u : T ⟶ B),
    dead T → valid (fun _ => True) ((p.snoc d).snoc e) →
    Nonempty (R ((p.snoc d).snoc e) ≅
      R ((p.snoc (d ≫ biprod.inl)).snoc (biprod.desc e u)))
  truncate : ∀ {L A B : C} (p : Row C L) (d : L ⟶ A) (e : A ⟶ B) (k : L ⟶ kernel e),
    Epi e → valid (fun _ => True) ((p.snoc d).snoc e) → k ≫ kernel.ι e = d →
    Nonempty (R ((p.snoc d).snoc e) ≅ R (p.snoc k))

theorem main : ∀ (C D : Type 1) [Category.{0} C] [Abelian C] [Category.{0} D]
    (n : ℕ) (G : Geometry C D n) (Lines : Type 1) (direct : Lines → D),
    (∀ Z, G.V n Z → ∃ l, Nonempty (G.R (single Z) ≅ direct l)) →
    ∀ (X : C) (p : Row C X), length p = n + 1 → valid (G.V 0) p →
    ∃ (K : C) (l : Lines), G.V n K ∧ Nonempty (G.R p ≅ G.R (single K)) ∧
      Nonempty (G.R p ≅ direct l) := by
  sorry

end OMA.S_mo_423203
