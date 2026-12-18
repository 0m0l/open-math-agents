import OMAStatements.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs
import Mathlib

/-!
# Arc-disjoint strong spanning subdigraphs: reduction to minimally `k`-arc-strong digraphs

The Bang-Jensen–Yeo conjecture asks for a `k` such that every `k`-arc-strong digraph splits its
arcs into two classes, each spanning a strongly connected digraph.

**What is proved here.** Having two arc-disjoint strong spanning subdigraphs is monotone under
adding arcs: if a spanning subdigraph `D' ⊆ D` has such a split, extending the colouring to
`D` keeps both classes strong. Every `k`-arc-strong digraph `D` contains a spanning subdigraph
`D'` that is still `k`-arc-strong and has the fewest arcs among such subdigraphs.
Such a `D'` is *minimally* `k`-arc-strong: deleting any single arc `(x, y)` destroys
`k`-arc-strength, i.e. some set `F` of fewer than `k` further arcs disconnects `D' - (x, y)`.
Digraphs on at most one vertex are trivially handled. So the conjecture (with the same `k`)
reduces to minimally `k`-arc-strong digraphs on at least two vertices.

The reduction also records the degree structure of minimal digraphs, as a separate step:

* `H1` (the open core): for some `k ≥ 1`, every minimally `k`-arc-strong loopless digraph on at
  least two vertices that has a vertex of out-degree `k` or of in-degree `k` has two
  arc-disjoint strong spanning subdigraphs.
* `H2` (a Mader-type degree lemma, provable): every minimally `k`-arc-strong loopless digraph
  (`k ≥ 1`, at least two vertices) has a vertex of out-degree exactly `k` or of in-degree
  exactly `k`. Proof sketch: every arc leaves a *tight* set `X` (`|∂⁺X| = k`); among all
  nonempty proper tight out-sets and tight in-sets take one of minimum size. If it has two
  vertices or more it contains an arc (degrees are `≥ k`), and uncrossing with the tight set of
  that arc (submodularity of `|∂⁺|`, or passing to the complement when the union is everything)
  yields a smaller tight set; so it is a singleton.
-/

namespace OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R2

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs (IsStrong)

/-- The open core: minimally `k`-arc-strong digraphs with a vertex of out- or in-degree `k`. -/
def H1 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop),
    2 ≤ Fintype.card V → (∀ v, ¬ D v v) →
    (∀ F : Finset (V × V), F.card < k → IsStrong fun a b => D a b ∧ (a, b) ∉ F) →
    (∀ x y, D x y → ∃ F : Finset (V × V), F.card < k ∧
      ¬ IsStrong fun a b => (D a b ∧ (a, b) ≠ (x, y)) ∧ (a, b) ∉ F) →
    (∃ v, {w | D v w}.ncard = k ∨ {w | D w v}.ncard = k) →
    ∃ c : V → V → Fin 2, ∀ i : Fin 2, IsStrong fun a b => D a b ∧ c a b = i

/-- Mader-type degree lemma: a minimally `k`-arc-strong digraph has a vertex of out-degree `k`
or of in-degree `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop),
    2 ≤ Fintype.card V → (∀ v, ¬ D v v) →
    (∀ F : Finset (V × V), F.card < k → IsStrong fun a b => D a b ∧ (a, b) ∉ F) →
    (∀ x y, D x y → ∃ F : Finset (V × V), F.card < k ∧
      ¬ IsStrong fun a b => (D a b ∧ (a, b) ≠ (x, y)) ∧ (a, b) ∉ F) →
    ∃ v, {w | D v w}.ncard = k ∨ {w | D w v}.ncard = k

/-- Pass to an arc-minimal `k`-arc-strong spanning subdigraph, use the degree lemma `H2` to meet
the hypotheses of `H1`, and extend the resulting split back to all arcs. -/
theorem main : H1 → H2 →
    type_of% @OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs.main := by
  rintro ⟨k, hk, h1⟩ h2
  refine ⟨k, ?_⟩
  intro V _ _ D hloop hstrong
  classical
  by_cases hV : 2 ≤ Fintype.card V
  swap
  · refine ⟨fun _ _ => 0, fun i => ?_⟩
    intro x y
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [Subsingleton.elim x y]
  -- the arc set of `D` and the family of its `k`-arc-strong arc subsets
  let KS : Finset (V × V) → Prop := fun A =>
    ∀ F : Finset (V × V), F.card < k → IsStrong fun a b => (a, b) ∈ A ∧ (a, b) ∉ F
  let arcs : Finset (V × V) := Finset.univ.filter fun p => D p.1 p.2
  let fam : Finset (Finset (V × V)) := arcs.powerset.filter KS
  have hne : fam.Nonempty := by
    refine ⟨arcs, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, ?_⟩⟩
    intro F hF
    have heq : (fun a b => (a, b) ∈ arcs ∧ (a, b) ∉ F) = (fun a b => D a b ∧ (a, b) ∉ F) := by
      funext a b
      simp [arcs]
    rw [heq]
    exact hstrong F hF
  obtain ⟨A, hAfam, hAmin⟩ := Finset.exists_min_image fam Finset.card hne
  obtain ⟨hAsub', hAks⟩ := Finset.mem_filter.mp hAfam
  have hAsub : A ⊆ arcs := Finset.mem_powerset.mp hAsub'
  have hAD : ∀ a b, (a, b) ∈ A → D a b := by
    intro a b h
    have h' := hAsub h
    simpa [arcs] using h'
  let D' : V → V → Prop := fun a b => (a, b) ∈ A
  have hloop' : ∀ v, ¬ D' v v := fun v h => hloop v (hAD v v h)
  have hks' : ∀ F : Finset (V × V), F.card < k → IsStrong fun a b => D' a b ∧ (a, b) ∉ F :=
    hAks
  have hmin' : ∀ x y, D' x y → ∃ F : Finset (V × V), F.card < k ∧
      ¬ IsStrong fun a b => (D' a b ∧ (a, b) ≠ (x, y)) ∧ (a, b) ∉ F := by
    intro x y hxy
    have hnot : ¬ KS (A.erase (x, y)) := by
      intro hks
      have hmem : A.erase (x, y) ∈ fam :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hAsub), hks⟩
      have hle := hAmin _ hmem
      have hlt := Finset.card_erase_lt_of_mem (show (x, y) ∈ A from hxy)
      omega
    have hnot' : ∃ F : Finset (V × V), F.card < k ∧
        ¬ IsStrong fun a b => (a, b) ∈ A.erase (x, y) ∧ (a, b) ∉ F := by
      by_contra hcon
      apply hnot
      intro F hF
      by_contra h
      exact hcon ⟨F, hF, h⟩
    obtain ⟨F, hF, hns⟩ := hnot'
    refine ⟨F, hF, ?_⟩
    have heq : (fun a b => (D' a b ∧ (a, b) ≠ (x, y)) ∧ (a, b) ∉ F) =
        (fun a b => (a, b) ∈ A.erase (x, y) ∧ (a, b) ∉ F) := by
      funext a b
      apply propext
      simp only [D', Finset.mem_erase]
      tauto
    rw [heq]
    exact hns
  obtain ⟨c, hc⟩ := h1 V D' hV hloop' hks' hmin' (h2 k hk V D' hV hloop' hks' hmin')
  refine ⟨c, fun i x y => ?_⟩
  have key : Relation.ReflTransGen (fun a b => D' a b ∧ c a b = i) x y := hc i x y
  show Relation.ReflTransGen (fun a b => D a b ∧ c a b = i) x y
  induction key with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.tail ih ⟨hAD _ _ hab.1, hab.2⟩

end OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R2
