import Mathlib

/-!
Source: https://mathoverflow.net/questions/467837
Paper: https://webspace.science.uu.nl/~kalle101/homstab1980.pdf, §§2.3–2.6 and 2.13–2.17.

In §2.15, for positive rank, why is `O(X) ∩ F` `d`-connected by induction,
and how are the hypotheses of Lemma 2.13(i) checked? The smaller instances
are Theorem 2.6(iii) for the base and 2.6(iv) for the links. The statement
below expresses this induction step as an implication from precisely these
instances, treating (iii) as the empty-tail case of (iv). The ambient ring
is arbitrary for this implication. The paper's stable range hypothesis is
used to establish the induction hypothesis, not to apply it here.

The question also asks why §2.14 uses size `2n` for (i). The size inequalities
below express the strict decreases for the base and links in §2.15 and for
the same-rank call from (iii) to (i) or (ii) in §2.17. The latter call would
have equal size if size depended only on rank.

Lean indices start at zero. The parameter `n` below is one less than the
positive rank in §2.15. The parameter `δ` is either zero or one. The
connectivity indices and the sizes are integers, as in the paper.
-/

namespace OMA.S_mo_467837

universe u

/-- The countably generated free right module, written as a left module over
the opposite ring. -/
abbrev Vec (R : Type u) [Ring R] := ℕ →₀ Rᵐᵒᵖ

/-- A list is unimodular if its vectors are distinct and have dual coordinate
functionals. The empty list is admitted here to represent an empty tail. -/
def Unimodular {R : Type u} [Ring R] (s : List (Vec R)) : Prop :=
  s.Nodup ∧ ∀ v ∈ s, ∃ f : Vec R →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ,
    f v = 1 ∧ ∀ w ∈ s, w ≠ v → f w = 0

/-- The ordered nonempty sequences in `X` that are unimodular after
appending the fixed tail. -/
def FrameFamily {R : Type u} [Ring R] (X : Set (Vec R)) (tail : List (Vec R)) :
    Set (List (Vec R)) :=
  {s | s ≠ [] ∧ (∀ v ∈ s, v ∈ X) ∧ Unimodular (s ++ tail)}

abbrev FramePoset {R : Type u} [Ring R] (X : Set (Vec R)) (tail : List (Vec R)) :=
  ↥(FrameFamily X tail)

instance {R : Type u} [Ring R] (X : Set (Vec R)) (tail : List (Vec R)) :
    PartialOrder (FramePoset X tail) where
  le s t := s.val.Sublist t.val
  le_refl s := List.Sublist.refl s.val
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Subtype.ext (h₁.antisymm h₂)

/-- Closure under nonempty ordered subsequences. -/
def ChainClosed {R : Type u} [Ring R] (F : Set (List (Vec R))) : Prop :=
  ∀ s ∈ F, ∀ t : List (Vec R), t ≠ [] → t.Sublist s → t ∈ F

/-- The affine set `R^n + e_(n+1) δ`. -/
def singleSlice {R : Type u} [Ring R] (n : ℕ) (δ : Rᵐᵒᵖ) : Set (Vec R) :=
  {v | v n = δ ∧ ∀ i, n < i → v i = 0}

/-- The union of the two affine sets from Theorem 2.6(iii) and (iv). -/
def doubleSlice {R : Type u} [Ring R] (n : ℕ) (δ : Rᵐᵒᵖ) : Set (Vec R) :=
  {v | v n = δ ∧ (v (n + 1) = 0 ∨ v (n + 1) = 1) ∧
    ∀ i, n + 1 < i → v i = 0}

/-- The subset `X` of the affine set of rank `n + 1` chosen in §2.15. -/
def cut {R : Type u} [Ring R] (n : ℕ) (δ : Rᵐᵒᵖ) : Set (Vec R) :=
  {v | v ∈ singleSlice (n + 1) δ ∧ (v n = 0 ∨ v n = 1)}

noncomputable def realization (P : Type u) [PartialOrder P] : TopCat.{u} :=
  SSet.toTop.obj (CategoryTheory.nerve P)

/-- Below degree zero there are no sphere conditions. At degree minus one
only nonemptiness is required, and below minus one there is no condition. -/
def ConnectedThrough (d : ℤ) (Y : TopCat.{u}) : Prop :=
  (-1 ≤ d → Nonempty Y) ∧
  ∀ j : ℕ, (j : ℤ) ≤ d →
    ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), Y),
      f.Nullhomotopic

/-- The size from §2.14, with a tail of length zero for cases (i) and (iii). -/
def inductionSize (n k : ℕ) (twoSlices : Bool) : ℤ :=
  2 * (n : ℤ) - (k : ℤ) + if twoSlices then 1 else 0

theorem main :
    (∀ (R : Type u) [Ring R] (n sdim : ℕ) (δ : Rᵐᵒᵖ),
      δ = 0 ∨ δ = 1 →
      let d : ℤ := (n : ℤ) - 1 - sdim
      let X := cut n δ
      let A := singleSlice (n + 1) δ
      let B := doubleSlice n δ
      (∀ tail : List (Vec R), Unimodular tail →
        ConnectedThrough (d - tail.length) (realization (FramePoset B tail))) →
      ChainClosed (FrameFamily A []) ∧
      ConnectedThrough d (realization (FramePoset X [])) ∧
      (∀ s : FramePoset A [], (¬ ∀ v ∈ s.val, v ∈ X) →
        ConnectedThrough (d - s.val.length) (realization (FramePoset X s.val)))) ∧
    (∀ n k : ℕ,
      inductionSize n k true < inductionSize (n + 1) 0 false ∧
      inductionSize n k false < inductionSize n 0 true) := by
  sorry

end OMA.S_mo_467837
