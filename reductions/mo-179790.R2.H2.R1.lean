import OMAReductions.R_mo_179790_R2
import Mathlib.Topology.Compactness.Compact

-- Reduction mo-179790.R2.H2.R1 of step mo-179790.R2.H2
-- Credit: @qixingyiguan

/-!
# Finite obstructions to choosing slice fixed points

For a given product endomorphism, a monotone choice in either coordinate
suffices. When all the choices in that direction range over finite sets,
compactness turns failure of monotonicity into a finite list of incompatible
comparisons. This uses no topology on the ordered factors.
-/

namespace OMA.R_mo_179790_R2_H2_R1

open Set OMA.S_mo_179790

/-- A finite obstruction in the second coordinate. Interchanging factors
covers an obstruction in the first coordinate as well. -/
def H1 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], Infinite P → Infinite Q →
    FPP P → FPP Q →
    ∀ F : P × Q →o P × Q,
    (∀ x : P, Finite {y : Q // (F (x,y)).2 = y}) →
    (∃ E : Finset (P × P), ¬ ∃ s : ∀ x : P, {y : Q // (F (x,y)).2 = y},
      ∀ e ∈ E, e.1 ≤ e.2 → (s e.1).val ≤ (s e.2).val) →
    ∃ z, F z = z

/-- Both directions have an infinite slice and neither admits a monotone
choice for this particular map. -/
def H2 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], Infinite P → Infinite Q →
    FPP P → FPP Q →
    ∀ F : P × Q →o P × Q,
    (∃ x : P, Infinite {y : Q // (F (x,y)).2 = y}) →
    (∃ y : Q, Infinite {x : P // (F (x,y)).1 = x}) →
    (¬ ∃ s : P →o Q, ∀ x, (F (x,s x)).2 = s x) →
    (¬ ∃ t : Q →o P, ∀ y, (F (t y,y)).1 = t y) →
    ∃ z, F z = z

/-- Finitely satisfiable binary constraints on a family of finite domains. -/
theorem compact_choice {I : Type} (A : I → Type) (ha : ∀ i, Finite (A i))
    (R : ∀ i j, A i → A j → Prop)
    (h : ∀ E : Finset (I × I), ∃ s : ∀ i, A i,
      ∀ e ∈ E, R e.1 e.2 (s e.1) (s e.2)) :
    ∃ s : ∀ i, A i, ∀ i j, R i j (s i) (s j) := by
  classical
  let : ∀ i, TopologicalSpace (A i) := fun _ => ⊥
  have : ∀ i, DiscreteTopology (A i) := fun _ => ⟨rfl⟩
  have : ∀ i, Finite (A i) := ha
  let C (e : I × I) : Set (∀ i, A i) := {s | R e.1 e.2 (s e.1) (s e.2)}
  have closed (e : I × I) : IsClosed (C e) := by
    let D : Set (A e.1 × A e.2) := {p | R e.1 e.2 p.1 p.2}
    have hc : Continuous (fun s : ∀ i, A i => (s e.1, s e.2)) :=
      (continuous_apply e.1).prodMk (continuous_apply e.2)
    exact (isClosed_discrete D).preimage hc
  have finite_sat (E : Finset (I × I)) : (univ ∩ ⋂ e ∈ E, C e).Nonempty := by
    obtain ⟨s, hs⟩ := h E
    exact ⟨s, mem_univ _, mem_iInter₂.mpr hs⟩
  obtain ⟨s, _, hs⟩ := isCompact_univ.inter_iInter_nonempty C closed finite_sat
  exact ⟨s, fun i j => mem_iInter.mp hs (i,j)⟩

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

private theorem obstruction (h1 : H1) (ip : Infinite P) (iq : Infinite Q)
    (hp : FPP P) (hq : FPP Q) (F : P × Q →o P × Q)
    (bad : ¬ ∃ z, F z = z) :
    (∃ x : P, Infinite {y : Q // (F (x,y)).2 = y}) ∧
    (¬ ∃ s : P →o Q, ∀ x, (F (x,s x)).2 = s x) := by
  classical
  have noChoice : ¬ ∃ s : P →o Q, ∀ x, (F (x,s x)).2 = s x := by
    rintro ⟨s, hs⟩
    let g : P →o P := ⟨fun x => (F (x,s x)).1,
      fun _ _ h => (F.monotone (Prod.mk_le_mk.mpr ⟨h, s.monotone h⟩)).1⟩
    obtain ⟨x, hx⟩ := hp g
    exact bad ⟨(x,s x), Prod.ext (show (F (x,s x)).1 = x from hx) (hs x)⟩
  refine ⟨?_, noChoice⟩
  by_contra hn
  let A (x : P) := {y : Q // (F (x,y)).2 = y}
  have ha (x : P) : Finite (A x) := by
    by_contra hf
    exact hn ⟨x, not_finite_iff_infinite.mp hf⟩
  let R (x x' : P) (y : A x) (y' : A x') := x ≤ x' → y.val ≤ y'.val
  have sat (E : Finset (P × P)) : ∃ s : ∀ x, A x,
      ∀ e ∈ E, R e.1 e.2 (s e.1) (s e.2) := by
    by_contra he
    exact bad (h1 P Q ip iq hp hq F ha ⟨E, he⟩)
  obtain ⟨s, hs⟩ := compact_choice A ha R sat
  exact noChoice ⟨⟨fun x => (s x).val, fun x y h => hs x y h⟩, fun x => (s x).property⟩

theorem main : H1 → H2 → OMA.R_mo_179790_R2.H2 := by
  intro h1 h2 P Q _ _ ip iq hp hq _ _ F
  by_contra bad
  obtain ⟨infQ, nq⟩ := obstruction h1 ip iq hp hq F bad
  let G : Q × P →o Q × P :=
    ⟨fun z => (F z.swap).swap, fun _ _ h =>
      let k := F.monotone (Prod.mk_le_mk.mpr ⟨h.2, h.1⟩)
      ⟨k.2, k.1⟩⟩
  have bad' : ¬ ∃ z, G z = z := by
    rintro ⟨⟨y,x⟩, hz⟩
    exact bad ⟨(x,y), congrArg Prod.swap hz⟩
  obtain ⟨infP, np⟩ := obstruction h1 iq ip hq hp G bad'
  exact bad (h2 P Q ip iq hp hq F infQ infP nq np)

end OMA.R_mo_179790_R2_H2_R1
