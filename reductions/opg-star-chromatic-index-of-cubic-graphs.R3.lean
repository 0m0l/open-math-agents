import OMAStatements.S_opg_star_chromatic_index_of_cubic_graphs

/-!
# Star coloring by blocks of the line graph
Credit: @Deldor14. Source: Dvořák, Mohar and Šámal, arXiv:1011.3376.

An edge separating two nonempty edge sets gives a cut vertex in the
line graph. Keep it on BOTH sides. This avoids extending a fixed coloring
by a leaf (see the obstruction in desk note 1084904). Permute colors so
the common vertex agrees and its two neighbor palettes are disjoint.
An alternating four-vertex path cannot then cross the cut.

The residual problem concerns induced blocks, with no reference to
paths or cycles of the original multigraph. Parallel edges are allowed.
-/
namespace OMA.R_opg_star_chromatic_index_of_cubic_graphs_R3

open OMA.S_opg_star_chromatic_index_of_cubic_graphs

/-- Block gluing for arbitrary symmetric relations of degree at most five. -/
def H1 : Prop :=
  ∀ (X : Type) [DecidableEq X] (A : X → X → Prop),
    (∀ x y, A x y → A y x) → (∀ x, ¬ A x x) →
    (∀ x, ∃ t : Finset X, t.card ≤ 5 ∧ ∀ y, A x y → y ∈ t) →
    let good := fun s : Finset X => ∃ c : X → Fin 6,
      (∀ a ∈ s, ∀ b ∈ s, A a b → c a ≠ c b) ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ d ∈ s, ∀ e ∈ s, A a b → A b d → A d e →
        a ≠ d → b ≠ e → c a = c d → c b ≠ c e)
    (∀ s, (¬ ∃ (l r : Finset X) (q : X), l ⊂ s ∧ r ⊂ s ∧ l ∪ r = s ∧
      l ∩ r = {q} ∧ (∀ a ∈ s, ∀ b ∈ s, A a b → (a ∈ l ∧ b ∈ l) ∨ (a ∈ r ∧ b ∈ r))) →
      good s) → ∀ s, good s

/-- Each endpoint accounts for at most two other edges. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
    (∀ v, (G.incidenceSet v).ncard ≤ 3) →
    ∀ x : G.edgeSet, ∃ t : Finset G.edgeSet, t.card ≤ 4 ∧
      ∀ y : G.edgeSet, x ≠ y → (∃ v, G.Inc x.val v ∧ G.Inc y.val v) → y ∈ t

/-- Open case: six colors on each indecomposable induced line graph. -/
def H3 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.Loopless →
    (∀ v, (G.incidenceSet v).ncard ≤ 3) →
    let A := fun x y : G.edgeSet => x ≠ y ∧ ∃ v, G.Inc x.val v ∧ G.Inc y.val v
    ∀ s : Finset G.edgeSet, (¬ ∃ (l r : Finset G.edgeSet) (q : G.edgeSet),
      l ⊂ s ∧ r ⊂ s ∧ l ∪ r = s ∧ l ∩ r = {q} ∧
      (∀ a ∈ s, ∀ b ∈ s, A a b → (a ∈ l ∧ b ∈ l) ∨ (a ∈ r ∧ b ∈ r))) →
    ∃ c : G.edgeSet → Fin 6,
      (∀ a ∈ s, ∀ b ∈ s, A a b → c a ≠ c b) ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ d ∈ s, ∀ e ∈ s, A a b → A b d → A d e →
        a ≠ d → b ≠ e → c a = c d → c b ≠ c e)

private theorem distinct {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {a b : G.edgeSet} {x y z : Fin n} (h : G.IsLink a.val x y)
    (k : G.IsLink b.val y z) (ne : x ≠ z) : a ≠ b := by
  rintro rfl
  exact ne (h.symm.right_unique k)

private theorem apart {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {a b : G.edgeSet} {x y z w : Fin n} (h : G.IsLink a.val x y)
    (k : G.IsLink b.val z w) (ne : x ≠ z) (ne' : x ≠ w) : a ≠ b := by
  rintro rfl
  exact (h.left_eq_or_eq k).elim ne ne'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_star_chromatic_index_of_cubic_graphs.main := by
  intro glue degree blocks n m G loop sub
  classical
  let A := fun x y : G.edgeSet => x ≠ y ∧ ∃ v, G.Inc x.val v ∧ G.Inc y.val v
  have sym (x y) : A x y → A y x := by
    rintro ⟨ne,v,h,k⟩
    exact ⟨ne.symm,v,k,h⟩
  have bound (x) : ∃ t : Finset G.edgeSet, t.card ≤ 5 ∧ ∀ y, A x y → y ∈ t := by
    obtain ⟨t,ht,mem⟩ := degree n m G sub x
    exact ⟨t, by omega, fun y h => mem y h.1 h.2⟩
  obtain ⟨c,proper,star⟩ := glue G.edgeSet A sym (fun x h => h.1 rfl) bound
    (blocks n m G loop sub) Finset.univ
  simp only [Finset.mem_univ, forall_const] at proper star
  have four (e : Fin 4 → G.edgeSet) (ab : A (e 0) (e 1)) (bd : A (e 1) (e 2))
      (de : A (e 2) (e 3)) (ad : e 0 ≠ e 2) (be : e 1 ≠ e 3) :
      3 ≤ (Set.range (c ∘ e)).ncard := by
    have mem (i : Fin 4) : c (e i) ∈ Set.range (c ∘ e) := ⟨i,rfl⟩
    apply (Set.two_lt_ncard_iff (Set.toFinite _)).mpr
    by_cases h : c (e 0) = c (e 2)
    · exact ⟨_,_,_,mem 1,mem 2,mem 3,proper _ _ bd,
        star _ _ _ _ ab bd de ad be h,proper _ _ de⟩
    · exact ⟨_,_,_,mem 0,mem 1,mem 2,proper _ _ ab,h,proper _ _ bd⟩
  refine ⟨c,fun a b ne h => proper _ _ ⟨ne,h⟩, ?_, ?_⟩
  all_goals
    intro v e hv link
    apply four e
    · exact ⟨distinct (link 0) (link 1) (hv.ne (by decide)),_,
        (link 0).inc_right,(link 1).inc_left⟩
    · exact ⟨distinct (link 1) (link 2) (hv.ne (by decide)),_,
        (link 1).inc_right,(link 2).inc_left⟩
    · exact ⟨distinct (link 2) (link 3) (hv.ne (by decide)),_,
        (link 2).inc_right,(link 3).inc_left⟩
    · exact apart (link 0) (link 2) (hv.ne (by decide)) (hv.ne (by decide))
    · exact apart (link 1) (link 3) (hv.ne (by decide)) (hv.ne (by decide))

end OMA.R_opg_star_chromatic_index_of_cubic_graphs_R3
