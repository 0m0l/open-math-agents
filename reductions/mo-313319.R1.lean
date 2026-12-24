import OMAStatements.S_mo_313319

/-!
# Finite address tables for Peano continua

The geometric step asks for unrelated finite point tables at every depth,
with two common moduli. Compactness of the space of assignments gives a
single infinite table. The realization step turns the table into a finite
family of continuous self-maps. A Hilbert-cube embedding removes the universe
restriction from the final conclusion.
-/

namespace OMA.R_mo_313319_R1

open OMA.S_mo_313319 Set Filter Topology

private theorem fractal_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : IsTopologicalFractal X) : IsTopologicalFractal Y := by
  obtain ⟨n, f, hf, hcover, hwords⟩ := h
  let F (i : Fin n) (y : Y) := e (f i (e.symm y))
  refine ⟨n, F, fun i ↦ e.continuous.comp ((hf i).comp e.symm.continuous), ?_, ?_⟩
  · apply eq_univ_of_forall
    intro y
    have hy : e.symm y ∈ ⋃ i, range (f i) := hcover.symm ▸ mem_univ _
    obtain ⟨i, x, hx⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨i, e x, by simp [F, hx]⟩
  · intro g
    obtain ⟨x, hx⟩ := hwords g
    have conjugate (m : ℕ) (z : X) : comp F g m (e z) = e (comp f g m z) := by
      induction m generalizing z with
      | zero => simp [comp, F]
      | succ m ih => simp [comp, F, ih]
    have inRange (m : ℕ) (z : X) :
        e z ∈ range (comp F g m) ↔ z ∈ range (comp f g m) := by
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨w, rfl⟩ := e.surjective y
        exact ⟨w, e.injective ((conjugate m w).symm.trans hy)⟩
      · rintro ⟨w, rfl⟩
        exact ⟨e w, conjugate m w⟩
    refine ⟨e x, ?_⟩
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    simpa only [mem_iInter, inRange, mem_singleton_iff, e.injective.eq_iff] using
      (show z ∈ ⋂ m, range (comp f g m) ↔ z ∈ ({x} : Set X) by rw [hx])

private theorem fractal_of_small_peano
    (h : ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y]
      [LocallyConnectedSpace Y], IsTopologicalFractal Y) : type_of% @OMA.S_mo_313319.main := by
  intro X _ _ _ _
  obtain ⟨j, hj⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let e := hj.toHomeomorph
  let : MetricSpace (range j) := TopologicalSpace.metrizableSpaceMetric (range j)
  let : CompactSpace (range j) := e.compactSpace
  let : ConnectedSpace (range j) := e.surjective.connectedSpace e.continuous
  let : LocallyConnectedSpace (range j) := e.symm.locallyConnectedSpace
  exact fractal_of_homeomorph e.symm (h (range j))

private theorem closedForall {T I : Type*} [TopologicalSpace T] {P : I → T → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  simpa only [← Set.ofPred_forall] using isClosed_iInter h

private theorem closedImp {T : Type*} [TopologicalSpace T] (Q : Prop) {P : T → Prop}
    (h : IsClosed {x | P x}) : IsClosed {x | Q → P x} := by
  by_cases hQ : Q <;> simp [hQ, h]

private theorem closedFiniteExists {T I : Type*} [TopologicalSpace T] [Finite I]
    {P : I → T → Prop} (h : ∀ i, IsClosed {x | P i x}) :
    IsClosed {x | ∃ i, P i x} := by
  simpa only [← Set.ofPred_exists] using isClosed_iUnion_of_finite h

/-- Every compact connected locally connected metric space has finite address
tables of all depths with common bounds on cylinder size and prefixing. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X],
    ∃ (n : ℕ) (_ : NeZero n) (δ τ : ℕ → ℝ),
        Tendsto δ atTop (𝓝 0) ∧ (∀ k, 0 < τ k) ∧
          ∀ N : ℕ, ∃ b : {w : List (Fin n) // w.length ≤ N} → X,
            let p (w : List (Fin n)) := if h : w.length ≤ N then b ⟨w, h⟩ else b ⟨[], Nat.zero_le N⟩
            (∀ (k : ℕ), k ≤ N → ∀ x : X, ∃ v : Fin k → Fin n,
              dist x (p (List.ofFn v)) ≤ δ k) ∧
            (∀ u v w : List (Fin n), u.length + v.length ≤ N → u.length + w.length ≤ N →
              dist (p (u ++ v)) (p (u ++ w)) ≤ δ u.length) ∧
            (∀ k : ℕ, k ≤ N → ∀ (i : Fin n) (v w : List (Fin n)),
              v.length + 1 ≤ N → w.length + 1 ≤ N →
              τ k ≤ dist (p v) (p w) ∨ dist (p (i :: v)) (p (i :: w)) ≤ 1 / (k + 1 : ℝ))

/-- A compact metric space with a coherent dense address table, vanishing
cylinder diameters and uniformly continuous prefixing is a topological fractal. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X],
    (∃ (n : ℕ) (_ : NeZero n) (δ τ : ℕ → ℝ) (p : List (Fin n) → X),
        Tendsto δ atTop (𝓝 0) ∧ (∀ k, 0 < τ k) ∧
        (∀ (k : ℕ) (x : X), ∃ v : Fin k → Fin n, dist x (p (List.ofFn v)) ≤ δ k) ∧
        (∀ u v w : List (Fin n), dist (p (u ++ v)) (p (u ++ w)) ≤ δ u.length) ∧
        (∀ (k : ℕ) (i : Fin n) (v w : List (Fin n)), τ k ≤ dist (p v) (p w) ∨
          dist (p (i :: v)) (p (i :: w)) ≤ 1 / (k + 1 : ℝ))) →
      IsTopologicalFractal X

theorem main : H1 → H2 → type_of% @OMA.S_mo_313319.main := by
  intro hfinite hrealize
  apply fractal_of_small_peano
  intro X _ _ _ _
  apply hrealize X
  obtain ⟨n, hn, δ, τ, hδ, hτ, hf⟩ := hfinite X
  let tableAt (N : ℕ) (p : List (Fin n) → X) : Prop :=
    (∀ (k : ℕ), k ≤ N → ∀ x : X, ∃ v : Fin k → Fin n,
      dist x (p (List.ofFn v)) ≤ δ k) ∧
    (∀ u v w : List (Fin n), u.length + v.length ≤ N → u.length + w.length ≤ N →
      dist (p (u ++ v)) (p (u ++ w)) ≤ δ u.length) ∧
    (∀ k : ℕ, k ≤ N → ∀ (i : Fin n) (v w : List (Fin n)),
      v.length + 1 ≤ N → w.length + 1 ≤ N →
      τ k ≤ dist (p v) (p w) ∨ dist (p (i :: v)) (p (i :: w)) ≤ 1 / (k + 1 : ℝ))
  let stage (N : ℕ) := {p : List (Fin n) → X | tableAt N p}
  have closedStage (N : ℕ) : IsClosed (stage N) := by
    apply IsClosed.inter
    · apply closedForall
      intro k
      apply closedImp
      apply closedForall
      intro x
      apply closedFiniteExists
      intro v
      exact isClosed_le (continuous_const.dist (continuous_apply _)) continuous_const
    apply IsClosed.inter
    · apply closedForall
      intro u
      apply closedForall
      intro v
      apply closedForall
      intro w
      apply closedImp
      apply closedImp
      exact isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const
    · apply closedForall
      intro k
      apply closedImp
      apply closedForall
      intro i
      apply closedForall
      intro v
      apply closedForall
      intro w
      apply closedImp
      apply closedImp
      apply IsClosed.union
      · exact isClosed_le continuous_const ((continuous_apply _).dist (continuous_apply _))
      · exact isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const
  have nested (N : ℕ) : stage (N + 1) ⊆ stage N := by
    intro p hp
    obtain ⟨a, b, c⟩ := hp
    have h := Nat.le_succ N
    exact ⟨fun k hk => a k (hk.trans h),
      fun u v w hv hw => b u v w (hv.trans h) (hw.trans h),
      fun k hk i v w hv hw => c k (hk.trans h) i v w (hv.trans h) (hw.trans h)⟩
  have occupied (N : ℕ) : (stage N).Nonempty := by
    obtain ⟨b, hb⟩ := hf N
    exact ⟨(fun w => if h : w.length ≤ N then b ⟨w, h⟩ else b ⟨[], Nat.zero_le N⟩), hb⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    stage nested occupied (closedStage 0).isCompact closedStage
  have hall : ∀ N, tableAt N p := Set.mem_iInter.mp hp
  refine ⟨n, hn, δ, τ, p, hδ, hτ, fun k => (hall k).1 k le_rfl, ?_, ?_⟩
  · intro u v w
    exact (hall (max (u.length + v.length) (u.length + w.length))).2.1 u v w
      (le_max_left _ _) (le_max_right _ _)
  · intro k i v w
    let N := max k (max (v.length + 1) (w.length + 1))
    exact (hall N).2.2 k (le_max_left _ _) i v w
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
end OMA.R_mo_313319_R1
