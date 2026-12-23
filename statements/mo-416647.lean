import Mathlib

/-!
# The most pseudorandom subgraph of a dense graph

Source: https://mathoverflow.net/questions/416647.

The host is the simple graph on `2 ^ t` labeled vertices in which two vertices
are adjacent when their words differ in every coordinate. The density bound
counts ordered adjacent pairs. Jumbledness is tested on disjoint sides in the
host vertex set, with the center bounded below by any fixed positive number.
The two conclusions exclude power savings for linear and polynomial side sizes.

The word graph and the use of boxes follow Peng, Rödl, and Ruciński,
Holes in Graphs, Section 3 (https://doi.org/10.37236/1618).
Sampling at the scale of one expected vertex in a small box and bounding
its occupancy by an exponential moment give the bound at polynomial scales.
-/

namespace OMA.S_mo_416647

abbrev Vertex (t : ℕ) := Fin (2 ^ t)
abbrev Word (t : ℕ) := Fin t → Fin (2 * t)
abbrev Box (t : ℕ) := Fin t → Finset (Fin (2 * t))

def InBox {t : ℕ} (B : Box t) (w : Word t) : Prop := ∀ i, w i ∈ B i

noncomputable def wordBox {t : ℕ} (B : Box t) : Finset (Word t) := by
  classical
  exact Finset.univ.filter (InBox B)

noncomputable def occupied {t : ℕ} (a : Vertex t → Word t) (B : Box t) :
    Finset (Vertex t) := by
  classical
  exact Finset.univ.filter (fun v => InBox B (a v))

def adj {t : ℕ} (a : Vertex t → Word t) (v w : Vertex t) : Prop :=
  ∀ i, a v i ≠ a w i

def cutoff (t : ℕ) := 4 * t ^ 2 + 6

def Sparse {t : ℕ} (a : Vertex t → Word t) : Prop :=
  ∀ B : Box t, (wordBox B).card * 2 ^ t ≤ Fintype.card (Word t) →
    (occupied a B).card < cutoff t

noncomputable def edges {t : ℕ} (E : Vertex t → Vertex t → Prop)
    (A B : Finset (Vertex t)) : ℕ := by
  classical
  exact ((A ×ˢ B).filter (fun vw => E vw.1 vw.2)).card

def Dense {t : ℕ} (a : Vertex t → Word t) : Prop :=
  (2 ^ t : ℕ) ^ 2 ≤ 8 * edges (adj a) Finset.univ Finset.univ

def Jumbled {t : ℕ} (E : Vertex t → Vertex t → Prop) (A B : Finset (Vertex t))
    (p β : ℝ) : Prop :=
  ∀ U ⊆ A, ∀ V ⊆ B,
    |(edges E U V : ℝ) - p * U.card * V.card| ≤ β * Real.sqrt (U.card * V.card)

theorem main :
    ∀ (p₀ d α ε γ C : ℝ), 0 < p₀ → 0 < d → 0 < α → 0 < ε → 0 < γ → 0 < C →
      ∀ n₀ : ℕ, ∃ (t : ℕ) (a : Vertex t → Word t),
        2 ≤ t ∧ n₀ ≤ 2 ^ t ∧ Dense a ∧
        (∀ (E : Vertex t → Vertex t → Prop) (A B : Finset (Vertex t)) (p β : ℝ),
          (∀ v w, E v w → adj a v w) → Disjoint A B → A.card = B.card → p₀ ≤ p →
          d * (2 : ℝ) ^ t ≤ A.card → Jumbled E A B p β →
          C * ((2 : ℝ) ^ t) ^ (1 - ε) < β) ∧
        (∀ (E : Vertex t → Vertex t → Prop) (A B : Finset (Vertex t)) (p β : ℝ),
          (∀ v w, E v w → adj a v w) → Disjoint A B → A.card = B.card → p₀ ≤ p →
          ((2 : ℝ) ^ t) ^ α ≤ A.card → Jumbled E A B p β →
          C * (A.card : ℝ) ^ (1 - γ) < β) := by sorry

end OMA.S_mo_416647
