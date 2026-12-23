import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- MathOverflow 368174, THC, question (2): direct passage to the plane.
Buser, Conway, Doyle and Semmler, Some planar isospectral domains,
section 4, pair 7_1. Number sides by their opposite vertex.
We certify an actual planar realization, including absence of ANY
unintended identifications of closed triangles, and distinguish the
two domains by diameter. The final matrix identities certify the
finite transplantation data independent of the metric. The analytic
isospectrality theorem itself is not part of this geometric question. -/
namespace OMA.S_mo_368174
abbrev I := Fin 7
abbrev C := Fin 3
abbrev Z := ℤ × ℤ
abbrev Atlas := Fin 2 → I → C → Z

def side : Fin 2 → C → I → I :=
  ![![![1, 0, 5, 3, 4, 2, 6], ![2, 1, 0, 4, 3, 5, 6], ![4, 6, 2, 3, 0, 5, 1]], ![![4, 1, 3, 2, 0, 5, 6], ![1, 0, 2, 3, 6, 5, 4], ![2, 5, 0, 3, 4, 1, 6]]]

def base : C → Z := ![(0,0),(20,0),(5,15)]
def d2 (p q : Z) := (p.1-q.1)^2 + (p.2-q.2)^2

def simplex (u : C → ℝ) : Prop := (∀ k, 0 ≤ u k) ∧ ∑ k, u k = 1

noncomputable def pt (a : C → Z) (u : C → ℝ) : ℂ :=
  ∑ k, u k • (⟨(a k).1,(a k).2⟩ : ℂ)

/-- Equality of abstract points by crossing precisely the glued sides
containing the barycentric point. The empty walk is allowed. -/
def linked (b : Fin 2) (u : C → ℝ) (i j : I) : Prop :=
  ∃ w : List C, (∀ k ∈ w, u k = 0) ∧ w.foldl (fun x c => side b c x) i = j

def transplant (M : I → I → ℤ) : Prop :=
  (∀ c i j, M (side 1 c i) j = M i (side 0 c j)) ∧
  ∀ i j, (∑ k, (2*M k i - 1)*M k j) = if i = j then 4 else 0

theorem main : ∃ V : Atlas,
    (∀ b, V b 0 = base) ∧
    (∀ b i k l, d2 (V b i k) (V b i l) = d2 (base k) (base l)) ∧
    (∀ b i c k, k ≠ c → V b i k = V b (side b c i) k) ∧
    (∀ b i j u v, simplex u → simplex v →
      (pt (V b i) u = pt (V b j) v ↔ u = v ∧ linked b u i j)) ∧
    (∃ i j u v, simplex u ∧ simplex v ∧
      3330 ≤ dist (pt (V 0 i) u) (pt (V 0 j) v) ^ 2) ∧
    (∀ i j u v, simplex u → simplex v →
      dist (pt (V 1 i) u) (pt (V 1 j) v) ^ 2 ≤ 3280) ∧
    ∃ M, transplant M := by
  sorry

end OMA.S_mo_368174
