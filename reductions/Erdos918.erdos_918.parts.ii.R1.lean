import FormalConjectures.ErdosProblems.«918»

/-!
# Erdős 918(ii), induced form: an array of natural labels

Part (ii) asks for a graph on ℵ_(ω+1) vertices with chromatic cardinal ℵ₁
whose induced subgraphs on ℵ_ω vertices are all countably colorable.

This step reduces it to the same pair of statements as the merged step
`reductions/Erdos918.erdos_918.variants.all_subgraphs.parts.ii.R1`, whose
construction is adapted here. Let κ = ℵ_(ω+1), with columns ordered by its
initial ordinal.

* `H1`: for at most ℵ_ω rows of a κ-columned array of naturals, one late
  column witnesses every eventual disagreement among them at once (regularity
  of κ).
* `H2`: some κ by κ array of naturals defeats every natural labelling of its
  rows: two rows with the same label disagree in all sufficiently late columns.

Given both, the graph on rows × ω₁-tags, joining two vertices when their rows
eventually disagree and their tags differ, has chromatic cardinal exactly ℵ₁
(a countable coloring repeats a color on two tags over every row, and `H2`
then produces a monochromatic edge). Any ℵ_ω vertices meet at most ℵ_ω rows,
so the column given by `H1` colors the induced subgraph on them properly with
naturals. The rows and columns live in `Type 0`; the graph lives in any
universe.
-/

universe u v
open Cardinal SimpleGraph
open scoped Ordinal

namespace OMA.R_Erdos918_erdos_918_parts_ii_R1

/-- All eventual inequalities on a small family hold simultaneously in
each sufficiently late column. -/
def H1 : Prop :=
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  ∀ W : Type, #W ≤ ℵ_ ω → ∀ F : W → I → ℕ,
    ∃ i : I, ∀ j ≥ i, ∀ x y : W,
      (∃ t : I, ∀ k ≥ t, F x k ≠ F y k) → F x j ≠ F y j

/-- A fixed array defeats every assignment of natural labels to its rows. -/
def H2 : Prop :=
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  ∃ F : I → I → ℕ, ∀ c : I → ℕ, ∃ x y : I,
    c x = c y ∧ ∃ t : I, ∀ k ≥ t, F x k ≠ F y k

/-- A coloring by a countable type bounds the chromatic cardinal by ℵ₀. -/
theorem chromaticCardinal_le_aleph0_of_coloring {V : Type u} (K : SimpleGraph V) {C' : Type v}
    [Countable C'] (c : K.Coloring C') : K.chromaticCardinal ≤ Cardinal.aleph0 := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat C'
  have c' : K.Coloring (ULift.{u} ℕ) :=
    Coloring.mk (fun x => ULift.up (g (c x)))
      (fun hxy heq => c.valid hxy (hg (ULift.up_injective heq)))
  have hmem : Cardinal.mk (ULift.{u} ℕ) ∈
      {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (K.Coloring C)} :=
    ⟨ULift.{u} ℕ, rfl, ⟨c'⟩⟩
  calc K.chromaticCardinal ≤ Cardinal.mk (ULift.{u} ℕ) := csInf_le' hmem
    _ = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

/-- The same bound from any function separating adjacent vertices. -/
theorem chromaticCardinal_le_aleph0_of_fun {V : Type u} (K : SimpleGraph V) {C' : Type v}
    [Countable C'] (f : V → C') (hf : ∀ x y, K.Adj x y → f x ≠ f y) :
    K.chromaticCardinal ≤ Cardinal.aleph0 :=
  chromaticCardinal_le_aleph0_of_coloring K (Coloring.mk f (fun h => hf _ _ h))

/-- Conversely, chromatic cardinal at most ℵ₀ gives a coloring by naturals. -/
theorem nonempty_coloring_nat_of_le_aleph0 {V : Type u} (K : SimpleGraph V)
    (h : K.chromaticCardinal ≤ Cardinal.aleph0) : Nonempty (K.Coloring ℕ) := by
  have hne : {κ : Cardinal.{u} | ∃ (C : Type u) (_ : Cardinal.mk C = κ),
      Nonempty (K.Coloring C)}.Nonempty :=
    ⟨Cardinal.mk V, V, rfl, ⟨K.selfColoring⟩⟩
  obtain ⟨C, hC, ⟨c⟩⟩ := csInf_mem hne
  have hCle : Cardinal.mk C ≤ Cardinal.aleph0 := by
    rw [hC]
    exact h
  have hCc : Countable C := Cardinal.mk_le_aleph0_iff.mp hCle
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat C
  exact ⟨Coloring.mk (fun x => g (c x)) (fun hxy heq => c.valid hxy (hg heq))⟩

/-- Lifting a relation to a product with distinct tags caps the necessary
palette at ℵ₁. A countable coloring would repeat a color on two tags over
every vertex, so could already color the original relation. -/
theorem tag_construction {X T : Type u} (hT : #T = ℵ₁)
    (R : X → X → Prop) (hs : ∀ {x y}, R x y → R y x)
    (hbad : ∀ c : X → ℕ, ∃ x y, c x = c y ∧ R x y) :
    ∃ G : SimpleGraph (X × T), G.chromaticCardinal = ℵ₁ ∧
      ∀ x y : X × T, G.Adj x y ↔ R x.1 y.1 ∧ x.2 ≠ y.2 := by
  classical
  let G : SimpleGraph (X × T) := {
    Adj := fun x y ↦ R x.1 y.1 ∧ x.2 ≠ y.2
    symm := ⟨fun _ _ h ↦ ⟨hs h.1, h.2.symm⟩⟩
    loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  refine ⟨G, le_antisymm ?_ ?_, fun _ _ ↦ Iff.rfl⟩
  · have c : G.Coloring T := Coloring.mk Prod.snd (fun h ↦ h.2)
    exact csInf_le' ⟨T, hT, ⟨c⟩⟩
  · rw [aleph_one_le_iff]
    by_contra! hle
    obtain ⟨c⟩ := nonempty_coloring_nat_of_le_aleph0 G hle
    have reps (x : X) : ∃ a b : T, c (x,a) = c (x,b) ∧ a ≠ b := by
      by_contra! h
      have hinj : Function.Injective (fun a : T ↦ c (x,a)) := fun a b ↦ h a b
      have hcount : Countable T := ⟨_, hinj⟩
      have := Cardinal.mk_le_aleph0_iff.mpr hcount
      rw [hT] at this
      exact Cardinal.aleph0_lt_aleph_one.not_ge this
    choose a b he hne using reps
    obtain ⟨x, y, heq, hxy⟩ := hbad fun x ↦ c (x,a x)
    by_cases hab : a x = a y
    · exact c.valid (show G.Adj (x,a x) (y,b y) from
        ⟨hxy, hab ▸ hne y⟩) (heq.trans (he y))
    · exact c.valid (show G.Adj (x,a x) (y,a y) from ⟨hxy, hab⟩) heq

/-- The induced-subgraph witness. A single late column colors the induced
subgraph on any ℵ_ω vertices, since they project to at most ℵ_ω rows. -/
theorem array_to_induced_graph (hcol : H1) (harr : H2) :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal ≤ ℵ₀ := by
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  let X := ULift.{u} I
  let T := (ℵ₁ : Cardinal.{u}).ord.ToType
  have hX : #X = ℵ_ (ω + 1) := by simp [X, I]
  have hT : #T = ℵ₁ := Cardinal.mk_ord_toType _
  obtain ⟨F, hF⟩ := harr
  let R : X → X → Prop := fun x y ↦ ∃ t : I, ∀ j ≥ t, F x.down j ≠ F y.down j
  have hs : ∀ {x y}, R x y → R y x := by
    rintro x y ⟨t, ht⟩
    exact ⟨t, fun j hj ↦ (ht j hj).symm⟩
  have hbad : ∀ c : X → ℕ, ∃ x y, c x = c y ∧ R x y := by
    intro c
    obtain ⟨x, y, he, hd⟩ := hF (fun i ↦ c (ULift.up i))
    exact ⟨ULift.up x, ULift.up y, he, hd⟩
  obtain ⟨G, hG, hadj⟩ := tag_construction hT R hs hbad
  refine ⟨X × T, G, ?_, hG, ?_⟩
  · simp only [Cardinal.mk_prod, Cardinal.lift_id, hX, hT]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph _)
      (Cardinal.aleph_le_aleph.mpr (by exact le_add_self)) (Cardinal.aleph_pos _).ne'
  · intro W hW
    let project : W → I := fun x ↦ x.val.1.down
    let S : Set I := Set.range project
    have hS : #S ≤ ℵ_ ω := by
      have h := Cardinal.mk_range_le_lift (f := project)
      apply Cardinal.lift_le.{u}.mp
      simpa only [S, hW, Cardinal.lift_aleph, Ordinal.lift_omega0, Cardinal.lift_uzero] using h
    obtain ⟨i, hi⟩ := hcol S hS (fun x ↦ F x.val)
    apply chromaticCardinal_le_aleph0_of_fun (G.induce W) (fun x ↦ F (project x) i)
    intro x y hxy
    have hr : R x.val.1 y.val.1 := ((hadj _ _).mp hxy).1
    exact hi i le_rfl ⟨project x, x, rfl⟩ ⟨project y, y, rfl⟩ hr

theorem main : H1 → H2 → type_of% @Erdos918.erdos_918.parts.ii :=
  array_to_induced_graph

end OMA.R_Erdos918_erdos_918_parts_ii_R1
