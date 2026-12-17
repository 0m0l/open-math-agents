import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R1

/-!
After deleting a common-root out-branching, an unreachable target forces at
least w - 1 unreachable vertices in every cyclic layer. At equality all
free incoming arcs in the next exterior layer are determined. This reduces
root transfer to choosing a pair with a nearly covered layer, then finding
residual paths through the resulting extremal interface.
-/

namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H2_R1

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching
open OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1

section

variable {V : Type} {D : Digraph V} {u v : V} {B C : Set (V × V)}
variable {w m : ℕ} {label : V → ZMod m} {R : V → Prop}

/-- Paths in the complement of a fixed out-branching suffice. -/
theorem complete_pair (hb : IsOutBranching D u B)
    (h : ∀ x, Relation.ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) x v) :
    ∃ A I, IsOutBranching D u A ∧ IsInBranching D v I ∧ Disjoint A I := by
  let F : Set (V × V) := {e | D.Adj e.1 e.2 ∧ e ∉ B}
  obtain ⟨I, hIF, hI⟩ := liftIn D v F (fun _ he => he.1) h
  exact ⟨B, I, hb, hI, Set.disjoint_left.mpr (fun _ hB hI' => (hIF hI').2 hB)⟩

theorem reroot (hb : IsOutBranching D u B) (hc : IsInBranching D u C) (hbc : Disjoint B C)
    (hv : Relation.ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u v) :
    ∃ A I, IsOutBranching D u A ∧ IsInBranching D v I ∧ Disjoint A I := by
  apply complete_pair hb
  intro x
  apply Relation.ReflTransGen.trans _ hv
  have sub : (fun a b : V => (a,b) ∈ C) ≤ (fun a b : V => D.Adj a b ∧ (a,b) ∉ B) :=
    fun a b he => ⟨hc.1 (a,b) he, fun inB => Set.disjoint_left.mp hbc inB he⟩
  exact Relation.ReflTransGen.mono sub x u (hc.2.2.2 x)

theorem freePred_bound [Fintype V] (hb : IsOutBranching D u B) {y : V} (hne : y ≠ u)
    (deg : w ≤ {x | D.Adj x y}.ncard) :
    w - 1 ≤ {x | D.Adj x y ∧ (x,y) ∉ B}.ncard := by
  classical
  obtain ⟨a, _, only⟩ := hb.2.2.1 y hne
  let F : Set V := {x | D.Adj x y ∧ (x,y) ∉ B}
  have sub : {x | D.Adj x y} ⊆ insert a F := by
    intro x hx
    by_cases h : (x,y) ∈ B
    · exact Set.mem_insert_iff.mpr (Or.inl (only x h))
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨hx, h⟩)
  have upper := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le a F)
  change w - 1 ≤ F.ncard
  omega

theorem freePred_subset (adv : ∀ x y, D.Adj x y → label y = label x + 1)
    (closed : ∀ x y, R x → D.Adj x y → (x,y) ∉ B → R y)
    {j : ZMod m} {y : V} (layer : label y = j + 1) (hy : ¬ R y) :
    {x | D.Adj x y ∧ (x,y) ∉ B} ⊆ {x | label x = j ∧ ¬ R x} := by
  rintro x ⟨arc, free⟩
  exact ⟨add_right_cancel ((adv x y arc).symm.trans layer), fun hx => hy (closed x y hx arc free)⟩

theorem every_layer_bound [Fintype V] (hb : IsOutBranching D u B) (hw : 2 ≤ w) (hm : 0 < m)
    (adv : ∀ x y, D.Adj x y → label y = label x + 1) (deg : ∀ y, w ≤ {x | D.Adj x y}.ncard)
    (hu : R u) (hv : ¬ R v) (closed : ∀ x y, R x → D.Adj x y → (x,y) ∉ B → R y) :
    ∀ j, w - 1 ≤ {x | label x = j ∧ ¬ R x}.ncard := by
  let E (j : ZMod m) : Set V := {x | label x = j ∧ ¬ R x}
  have step (j : ZMod m) (h : (E (j + 1)).Nonempty) : w - 1 ≤ (E j).ncard := by
    obtain ⟨y, layer, hy⟩ := h
    have ne : y ≠ u := by rintro rfl; exact hy hu
    exact (freePred_bound hb ne (deg y)).trans (Set.ncard_le_ncard (freePred_subset adv closed layer hy))
  have back (j : ZMod m) (h : (E (j + 1)).Nonempty) : (E j).Nonempty := by
    apply (Set.ncard_pos (Set.toFinite _)).mp
    have := step j h
    omega
  have iter (n : ℕ) : (E (label v - (n : ZMod m))).Nonempty := by
    induction n with
    | zero => simpa using (show (E (label v)).Nonempty from ⟨v, rfl, hv⟩)
    | succ n ih =>
      apply back
      have e : label v - ((n + 1 : ℕ) : ZMod m) + 1 = label v - (n : ZMod m) := by
        push_cast
        abel
      rwa [e]
  let : NeZero m := ⟨hm.ne'⟩
  intro j
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (label v - (j + 1))
  have eq : label v - (n : ZMod m) = j + 1 := by rw [hn]; abel
  exact step j (eq ▸ iter n)

/-- At the lower bound, the free predecessors are exactly the exterior layer,
and the tree parent is the only reachable predecessor. -/
theorem tight_interface [Fintype V] (hb : IsOutBranching D u B) (hu : R u)
    (adv : ∀ x y, D.Adj x y → label y = label x + 1) (deg : ∀ y, w ≤ {x | D.Adj x y}.ncard)
    (closed : ∀ x y, R x → D.Adj x y → (x,y) ∉ B → R y)
    {j : ZMod m} (he : {x | label x = j ∧ ¬ R x}.ncard = w - 1) :
    ∀ y, label y = j + 1 → ¬ R y →
      {x | D.Adj x y ∧ (x,y) ∉ B} = {x | label x = j ∧ ¬ R x} ∧
      ∃! a, R a ∧ D.Adj a y := by
  intro y layer hy
  have ne : y ≠ u := by rintro rfl; exact hy hu
  have eq := Set.eq_of_subset_of_ncard_le (freePred_subset adv closed layer hy)
    (he.le.trans (freePred_bound hb ne (deg y)))
  refine ⟨eq, ?_⟩
  obtain ⟨a, ha, only⟩ := hb.2.2.1 y ne
  have arc := hb.1 (a,y) ha
  have accessible : R a := by
    by_contra hn
    have mem : a ∈ {x | label x = j ∧ ¬ R x} :=
      ⟨add_right_cancel ((adv a y arc).symm.trans layer), hn⟩
    rw [← eq] at mem
    exact mem.2 ha
  refine ⟨a, ⟨accessible, arc⟩, ?_⟩
  rintro z ⟨hz, edge⟩
  apply only
  by_contra hn
  exact hy (closed z y hz edge hn)

end

/-- Select a common-root pair with a route to v or a cyclic layer having at
most w - 1 vertices still unreachable after deleting its out-branching. -/
def H1 : Prop := ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w m : ℕ) (label : V → ZMod m),
  k ≤ w → 4 ≤ m → w ≤ m → Even m → (∀ x y, D.Adj x y → label y = label x + 1) →
  (∀ x, w ≤ {y | D.Adj x y}.ncard ∧ {y | D.Adj x y}.ncard ≤ w + 1) →
  (∀ x, w ≤ {y | D.Adj y x}.ncard ∧ {y | D.Adj y x}.ncard ≤ w + 1) →
  (∀ x, {y | D.Adj x y}.ncard + {y | D.Adj y x}.ncard ≤ 2 * w + 1) →
  IsArcStrong D w →
  (∀ x, ∃ B C, IsOutBranching D x B ∧ IsInBranching D x C ∧ Disjoint B C) →
  ∀ u v, u ≠ v → ∃ B C, IsOutBranching D u B ∧ IsInBranching D u C ∧ Disjoint B C ∧
    let R (x : V) := Relation.ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u x
    R v ∨ ∃ j : ZMod m, {x | label x = j ∧ ¬ R x}.ncard ≤ w - 1

/-- Under the forced incidence pattern at an extremal layer, select an
out-branching whose complement routes every vertex to the prescribed v. -/
def H2 : Prop := ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w m : ℕ) (label : V → ZMod m),
  k ≤ w → 4 ≤ m → w ≤ m → Even m → (∀ x y, D.Adj x y → label y = label x + 1) →
  (∀ x, w ≤ {y | D.Adj x y}.ncard ∧ {y | D.Adj x y}.ncard ≤ w + 1) →
  (∀ x, w ≤ {y | D.Adj y x}.ncard ∧ {y | D.Adj y x}.ncard ≤ w + 1) →
  (∀ x, {y | D.Adj x y}.ncard + {y | D.Adj y x}.ncard ≤ 2 * w + 1) →
  IsArcStrong D w →
  (∀ x, ∃ B C, IsOutBranching D x B ∧ IsInBranching D x C ∧ Disjoint B C) →
  ∀ u v, u ≠ v → ∀ B C, IsOutBranching D u B → IsInBranching D u C → Disjoint B C →
    let R (x : V) := Relation.ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u x
    ¬ R v → (∃ j : ZMod m, {x | label x = j ∧ ¬ R x}.ncard = w - 1 ∧
      ∀ y, label y = j + 1 → ¬ R y →
        {x | D.Adj x y ∧ (x,y) ∉ B} = {x | label x = j ∧ ¬ R x} ∧
        ∃! a, R a ∧ D.Adj a y) →
    ∃ A, IsOutBranching D u A ∧
      ∀ x, Relation.ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ A) x v

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1.H2 := by
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
  refine ⟨max 2 (max k₁ k₂), ?_⟩
  rintro V inst D w hkw hs ⟨⟨m, label, hm, hwm, he, adv⟩, hout, hin, hsum⟩ common u v huv
  obtain ⟨B, C, hb, hc, hbc, reachOrSmall⟩ :=
    h₁ V D w m label (by omega) hm hwm he adv hout hin hsum hs common u v huv
  let R (x : V) := Relation.ReflTransGen (fun a b => D.Adj a b ∧ (a,b) ∉ B) u x
  have hu : R u := .refl
  have closed (x y : V) (hx : R x) (arc : D.Adj x y) (free : (x,y) ∉ B) : R y :=
    hx.tail ⟨arc, free⟩
  by_cases hv : R v
  · exact reroot hb hc hbc hv
  · obtain ⟨j, upper⟩ := reachOrSmall.resolve_left hv
    have lower := every_layer_bound hb (by omega : 2 ≤ w) (by omega : 0 < m) adv
      (fun y => (hin y).1) hu hv closed j
    have eq : {x | label x = j ∧ ¬ R x}.ncard = w - 1 := le_antisymm upper lower
    have tight := tight_interface hb hu adv (fun y => (hin y).1) closed eq
    obtain ⟨A, hA, paths⟩ := h₂ V D w m label (by omega) hm hwm he adv hout hin hsum
      hs common u v huv B C hb hc hbc hv ⟨j, eq, tight⟩
    exact complete_pair hA paths

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H2_R1
