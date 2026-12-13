import OMAStatements.S_opg_characterizing_aleph_0_aleph_1_graphs

/-!
# Passing from arbitrary minor models to disjoint blocks on the countable side

A branch set avoiding the countable side is a singleton, by connectedness.
Only countably many branch sets can meet that side. Consequently an
uncountable set of right vertices survives as actual points. Its incidence
with the left branch sets is witnessed entirely on their disjoint traces
on the countable side. Neither connectedness of the traces nor preservation
of nonedges is needed.
-/

namespace OMA.R_opg_characterizing_aleph_0_aleph_1_graphs_R1

open Cardinal SimpleGraph OMA.S_opg_characterizing_aleph_0_aleph_1_graphs

/-- Construction problem on neighbourhoods. For disjoint blocks P on the
countable side, take distinct right points b and retain any infinite sets D
of block indices hit by their neighbourhoods. These incidences must split
into two large pieces and obstruct an injective tree-ray labelling. -/
def H1 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (A B : Set V), IsA0A1With G A B ∧
    ∀ (W : Type) (L U : Set W), Disjoint L U → #L = ℵ₀ → ¬ U.Countable →
    ∀ (P : W → Set V) (b : W → V) (D : W → Set W),
      (∀ x ∈ L, P x ⊆ A) →
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (P x) (P y)) →
      Set.InjOn b U → (∀ y ∈ U, b y ∈ B) →
      (∀ y ∈ U, D y ⊆ L ∧ (D y).Infinite) →
      (∀ y ∈ U, ∀ x ∈ D y, ∃ v ∈ P x, G.Adj (b y) v) →
      (∃ L₁ L₂ U₁ U₂ : Set W, L₁ ⊆ L ∧ L₂ ⊆ L ∧ U₁ ⊆ U ∧ U₂ ⊆ U ∧
        Disjoint L₁ L₂ ∧ Disjoint U₁ U₂ ∧ ¬ U₁.Countable ∧ ¬ U₂.Countable ∧
        (∀ y ∈ U₁, (D y ∩ L₁).Infinite) ∧ (∀ y ∈ U₂, (D y ∩ L₂).Infinite)) ∧
      ¬ ∃ f : W → List Bool ⊕ (ℕ → Bool), Set.InjOn f (L ∪ U) ∧
        ∀ y ∈ U, ∀ x ∈ D y, treeRay.Adj (f y) (f x)

/-- An uncountable right subfamily with infinite traces gives the
required cardinalities and degrees inside the induced graph. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) (L R X Y : Set W), IsA0A1With H L R →
    X ⊆ L → Y ⊆ R → ¬ Y.Countable →
    (∀ y ∈ Y, (H.neighborSet y ∩ X).Infinite) → InducedA0A1 H X Y

lemma exceptional_countable {V W : Type} {A : Set V} (ha : #A = ℵ₀)
    (br : W → Set V) (sep : ∀ x y, x ≠ y → Disjoint (br x) (br y)) :
    {w | ∃ a ∈ A, a ∈ br w}.Countable := by
  have count : A.Countable := Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp ha.le)
  have fibres (a : V) : {w | a ∈ br w}.Subsingleton := by
    intro x hx y hy
    by_contra ne
    exact Set.disjoint_left.mp (sep x y ne) hx hy
  have small : (⋃ a ∈ A, {w | a ∈ br w}).Countable :=
    count.biUnion (fun a _ => (fibres a).countable)
  apply small.mono
  intro w hw
  obtain ⟨a, haA, haw⟩ := hw
  rw [Set.mem_iUnion₂]
  exact ⟨a, haA, haw⟩

lemma surviving_points {V : Type} {G : SimpleGraph V} {A B S : Set V}
    (part : IsA0A1With G A B) (conn : (G.induce S).Connected)
    (miss : ¬ ∃ a ∈ A, a ∈ S) :
    (∀ x ∈ S, x ∈ B) ∧ S.Subsingleton := by
  have right : ∀ x ∈ S, x ∈ B := by
    intro x hx
    have h : x ∈ A ∪ B := part.2.1.symm ▸ Set.mem_univ x
    exact h.resolve_left (fun ha => miss ⟨x, ha, hx⟩)
  have noEdge : ∀ x y : S, ¬ (G.induce S).Adj x y := by
    intro x y xy
    exact miss ⟨x.val, (part.2.2.1 _ _ xy).mpr (right _ y.property), x.property⟩
  have same (x y : S) : x = y := by
    obtain ⟨walk⟩ := conn x y
    cases walk with
    | nil => rfl
    | cons e _ => exact (noEdge _ _ e).elim
  exact ⟨right, fun x hx y hy => congrArg Subtype.val (same ⟨x, hx⟩ ⟨y, hy⟩)⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_characterizing_aleph_0_aleph_1_graphs.main := by
  intro build inducePart
  obtain ⟨V, G, A, B, part, traces⟩ := build
  refine ⟨V, G, ⟨A, B, part⟩, ?_⟩
  intro W H model bip
  obtain ⟨br, ne, sep, conn, edges⟩ := model
  obtain ⟨L, R, sides⟩ := bip
  let E := {w | ∃ a ∈ A, a ∈ br w}
  let U := R \ E
  have sub : U ⊆ R := Set.sdiff_subset
  have small : E.Countable := exceptional_countable part.2.2.2.1 br sep
  have large : ¬ U.Countable := by
    intro hu
    have cr : R.Countable := (hu.union small).mono (by
      intro y hy
      by_cases he : y ∈ E
      · exact Or.inr he
      · exact Or.inl ⟨hy, he⟩)
    have bound := mk_le_aleph0_iff.mpr cr.to_subtype
    rw [sides.2.2.2.2.1] at bound
    exact aleph0_lt_aleph_one.not_ge bound
  choose b hb using ne
  have inj : Function.Injective b := by
    intro x y eq
    by_contra h
    exact Set.disjoint_left.mp (sep x y h) (hb x) (eq.symm ▸ hb y)
  have point (y : W) (hy : y ∈ U) := surviving_points part (conn y) hy.2
  let P := fun x => br x ∩ A
  have hit : ∀ y ∈ U, ∀ x ∈ H.neighborSet y, ∃ v ∈ P x, G.Adj (b y) v := by
    intro y hy x hx
    obtain ⟨u, hu, v, hv, uv⟩ := edges y x hx
    have ub := (point y hy).1 u hu
    have va := (part.2.2.1 v u uv.symm).mpr ub
    exact ⟨v, ⟨hv, va⟩, (point y hy).2 hu (hb y) ▸ uv⟩
  have nb : ∀ y ∈ U, H.neighborSet y ⊆ L ∧ (H.neighborSet y).Infinite := by
    intro y hy
    refine ⟨?_, sides.2.2.2.2.2 y (sub hy)⟩
    intro x hx
    exact (sides.2.2.1 x y (H.adj_symm hx)).mpr (sub hy)
  obtain ⟨split, obstruction⟩ := traces W L U (sides.1.mono_right sub) sides.2.2.2.1 large
    P b H.neighborSet (fun _ _ => Set.inter_subset_right)
    (fun x _ y _ h => (sep x y h).mono Set.inter_subset_left Set.inter_subset_left)
    inj.injOn (fun y hy => (point y hy).1 _ (hb y)) nb hit
  constructor
  · obtain ⟨L₁, L₂, U₁, U₂, l₁, l₂, u₁, u₂, dl, du, c₁, c₂, d₁, d₂⟩ := split
    exact ⟨L, R, sides, L₁, L₂, U₁, U₂, l₁, l₂, u₁.trans sub, u₂.trans sub, dl, du,
      inducePart W H L R L₁ U₁ sides l₁ (u₁.trans sub) c₁ d₁,
      inducePart W H L R L₂ U₂ sides l₂ (u₂.trans sub) c₂ d₂⟩
  · rintro ⟨f, hf, map⟩
    exact obstruction ⟨f, hf.injOn, fun y _ x hx => map y x hx⟩

end OMA.R_opg_characterizing_aleph_0_aleph_1_graphs_R1
