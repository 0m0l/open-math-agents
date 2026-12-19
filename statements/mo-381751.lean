import Mathlib

/-!
# Zero-area-free embeddings in an integer grid

Source: https://mathoverflow.net/questions/381751
Credit: @Venkat-RJ

The question asks to determine the smallest grid side for each point count.
We request an algorithm computing the exact minimum. The author also asks in
the comments whether polynomial grid size suffices. Coordinates lie in [0,m]
on both axes. The selected vertices of a polygon are distinct and occur in
one cyclic order. We use a transverse crossing in the relative interiors of
two edges for a self-crossing polygon, the usual proper edge-crossing convention.
Collinear sites are permitted by the source.

The regions whose areas are compared are the bounded components of the
complement of the entire trace. The author explicitly counts contact even
at a single point. A coloring assigns opposite colors to any two distinct
bounded faces with intersecting closures. We require a coloring to exist and
the area difference to be nonzero for every such coloring. Interchanging all
colors then preserves the property.
-/

namespace OMA.S_mo_381751

open Set MeasureTheory

abbrev Point := ℝ × ℝ
abbrev Grid (m : ℕ) := Fin (m+1) × Fin (m+1)

def point {m : ℕ} (x : Grid m) : Point := (x.1.val,x.2.val)

def toPoint {k m : ℕ} (v : Fin k → Grid m) (i : Fin k) : Point := point (v i)

def trace {k m : ℕ} (v : Fin k → Grid m) : Set Point :=
  ⋃ i, segment ℝ (toPoint v i) (toPoint v (finRotate k i))

def crosses (a b c d : Point) : Prop :=
  (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) ≠ 0 ∧
    ∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1,
      (1-s) • a + s • b = (1-t) • c + t • d

def selfCrossing {k m : ℕ} (v : Fin k → Grid m) : Prop :=
  ∃ i j, crosses (toPoint v i) (toPoint v (finRotate k i))
    (toPoint v j) (toPoint v (finRotate k j))

def face (T U : Set Point) : Prop :=
  Bornology.IsBounded U ∧ ∃ p ∉ T, U = connectedComponentIn Tᶜ p

def coloring (T : Set Point) (f : Set Point → Bool) : Prop :=
  ∀ U V, face T U → face T V → U ≠ V → (closure U ∩ closure V).Nonempty → f U ≠ f V

noncomputable def coloredArea (T : Set Point) (f : Set Point → Bool) (b : Bool) : ENNReal :=
  volume (⋃ U ∈ {U : Set Point | face T U ∧ f U = b}, U)

def good {m : ℕ} (S : Finset (Grid m)) : Prop :=
  ∀ (k : ℕ) (v : Fin k → Grid m), 4 ≤ k → Function.Injective v →
    (∀ i, v i ∈ S) → selfCrossing v →
    (∃ f, coloring (trace v) f) ∧
    ∀ f, coloring (trace v) f → coloredArea (trace v) f false ≠ coloredArea (trace v) f true

def attainable (n m : ℕ) : Prop := ∃ S : Finset (Grid m), S.card = n ∧ good S

theorem main : ∃ f : ℕ → ℕ, Computable f ∧
    (∀ n, IsLeast {m | attainable n m} (f n)) ∧
    ∃ C k : ℕ, ∀ n, f n ≤ C*(n+1)^k := by
  sorry

end OMA.S_mo_381751
