import OMAStatements.S_arxiv_2609_19038

/-!
For the Borel assertion use the word process of Ruijun Wang, arXiv:2612.06963,
Lemma 2.1. Instead of bounding each longest common subsequence separately,
forbid a cover of one word by all n witnesses together. Repeated witnesses
with the same initial label are allowed. H2 is a sufficient finite word
problem at the conjectured palette size. The paper proves a larger bound.

For the Baire assertion it suffices to find a coloring on a residual
forward invariant set. The extension requires no regularity on its complement.
-/

namespace OMA.R_arxiv_2609_19038_R2

open OMA.S_arxiv_2609_19038 Filter

-- The universe transfer helpers and the corresponding part of main are
-- adapted from @dynamicwebpaige, R1, open-math-agents PR 188902.
private lemma polishSpace_small (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    Small.{0} X := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨Empty, ⟨Equiv.equivEmpty X⟩⟩
  · obtain ⟨g, _, hg⟩ := PolishSpace.exists_nat_nat_continuous_surjective X
    exact small_of_surjective hg

private lemma generatedGraph_adj_of_conj {X Y : Type*} {n : ℕ}
    (e : X ≃ Y) (F : Fin n → X → X) (G : Fin n → Y → Y)
    (hFG : ∀ i x, G i (e x) = e (F i x)) {x y : X} :
    (generatedGraph F).Adj x y → (generatedGraph G).Adj (e x) (e y) := by
  intro hadj
  rw [generatedGraph, SimpleGraph.fromRel_adj] at hadj ⊢
  refine ⟨fun h => hadj.1 (e.injective h), ?_⟩
  rcases hadj.2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    exact ⟨i, (hFG i x).trans (congrArg e hi)⟩
  · right
    exact ⟨i, (hFG i y).trans (congrArg e hi)⟩

private lemma admitsBorelColoring_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (F : Fin n → X → X) (G : Fin n → Y → Y)
    (hFG : ∀ i x, G i (e x) = e (F i x))
    (h : admitsBorelColoring (generatedGraph G) k) :
    admitsBorelColoring (generatedGraph F) k := by
  rcases h with ⟨c, hc⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => c (e x)) ?_, fun a => ?_⟩
  · intro x y hxy
    exact c.valid (generatedGraph_adj_of_conj e.toEquiv F G hFG hxy)
  · exact (hc a).preimage e.continuous.measurable

private lemma baireColoring_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n k : ℕ} (e : X ≃ₜ Y) (F : Fin n → X → X) (G : Fin n → Y → Y)
    (hFG : ∀ i x, G i (e x) = e (F i x))
    (h : ∃ c : (generatedGraph G).Coloring (Fin k), ∀ a, BaireMeasurableSet {y | c y = a}) :
    ∃ c : (generatedGraph F).Coloring (Fin k), ∀ a, BaireMeasurableSet {x | c x = a} := by
  rcases h with ⟨c, hc⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => c (e x)) ?_, fun a => ?_⟩
  · intro x y hxy
    exact c.valid (generatedGraph_adj_of_conj e.toEquiv F G hFG hxy)
  · exact (hc a).preimage e.continuous e.isOpenMap

/-! ### Part 4: Hypotheses `H1`, `H2`, `H3`, and the main reduction -/

/-- A word family excluding monotone covers compresses a Borel coloring. -/
def H1 : Prop :=
  ∀ (n k q N : ℕ) (W : Fin k → ℕ → Fin q), 0 < N →
    (∀ (a : Fin k) (b : Fin n → Fin k) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False) →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      (∃ c : (generatedGraph F).Coloring (Fin k), ∀ a, MeasurableSet {x | c x = a}) →
      ∃ c : (generatedGraph F).Coloring (Fin q), ∀ a, MeasurableSet {x | c x = a}

/-- Only the first N letters matter. Each covering track may pause or skip letters. -/
def H2 : Prop :=
  ∀ n k : ℕ, 0 < n → 2*n+1 ≤ k → ∃ (N : ℕ) (W : Fin (k+1) → ℕ → Fin k), 0 < N ∧
    ∀ (a : Fin (k+1)) (b : Fin n → Fin (k+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False

/-- Extension across an arbitrary complement of a forward invariant set. -/
def H3 : Prop :=
  ∀ (n : ℕ) (X : Type) (F : Fin n → X → X) (A : Set X) (d : X → Fin (2*n+1)),
    (∀ x ∈ A, ∀ i, F i x ∈ A) →
    (∀ x ∈ A, ∀ i, x ≠ F i x → d x ≠ d (F i x)) →
    ∃ c : (generatedGraph F).Coloring (Fin (2*n+1)), ∀ x ∈ A, c x = d x

/-- Partial coloring on a residual forward invariant domain. -/
def H4 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ∃ (A : Set X) (d : X → Fin (2*n+1)), A ∈ residual X ∧
        (∀ x ∈ A, ∀ i, F i x ∈ A) ∧
        (∀ x ∈ A, ∀ i, x ≠ F i x → d x ≠ d (F i x)) ∧
        ∀ a, BaireMeasurableSet {x | d x = a}

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_arxiv_2609_19038.main := by
  intro compress words extend partialColor n hn X _ _ _ _ F hF
  have : Small.{0} X := polishSpace_small X
  let e : X ≃ Shrink.{0} X := equivShrink X
  let : TopologicalSpace (Shrink.{0} X) := TopologicalSpace.induced e.symm inferInstance
  have : PolishSpace (Shrink.{0} X) := e.symm.polishSpace_induced
  let : MeasurableSpace (Shrink.{0} X) := borel (Shrink.{0} X)
  have : BorelSpace (Shrink.{0} X) := ⟨rfl⟩
  let he : X ≃ₜ Shrink.{0} X := (e.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  let F' : Fin n → Shrink.{0} X → Shrink.{0} X := fun i y => he (F i (he.symm y))
  have hF' : ∀ i, Measurable (F' i) := fun i =>
    he.continuous.measurable.comp ((hF i).comp he.symm.continuous.measurable)
  have hconj : ∀ i x, F' i (he x) = he (F i x) := fun i x => by
    simp [F']
  have hconj_symm : ∀ i y, F i (he.symm y) = he.symm (F' i y) := fun i y => by
    simp [F']
  have hborel' : (∃ k, admitsBorelColoring (generatedGraph F') k) →
      admitsBorelColoring (generatedGraph F') (2 * n + 1) := by
    rintro ⟨k, hk⟩
    induction k with
    | zero =>
      obtain ⟨c,hc⟩ := hk
      have : IsEmpty (Shrink.{0} X) := ⟨fun x => Fin.elim0 (c x)⟩
      refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_, ?_⟩
      · intro x
        exact isEmptyElim x
      · intro a
        exact (Set.toFinite _).measurableSet
    | succ k ih =>
      by_cases hk' : 2*n+1 ≤ k
      · obtain ⟨N,W,hN,hW⟩ := words n k hn hk'
        exact ih (compress n (k+1) k N W hN hW _ F' hF' hk)
      · obtain ⟨c,hc⟩ := hk
        let e' := Fin.castLEEmb (show k+1 ≤ 2*n+1 by omega)
        refine ⟨SimpleGraph.Coloring.mk (fun x => e' (c x)) ?_, ?_⟩
        · intro x y he
          exact e'.injective.ne (c.valid he)
        · intro a
          have hm : Measurable (fun x => c x) := measurable_to_countable (fun x => hc _)
          exact measurableSet_eq_fun ((measurable_of_countable e').comp hm) measurable_const
  have hbaire' : ∃ c : (generatedGraph F').Coloring (Fin (2 * n + 1)),
      ∀ a, BaireMeasurableSet {x | c x = a} := by
    obtain ⟨A,d,hA,hi,hp,hb⟩ := partialColor n hn _ F' hF'
    obtain ⟨c,hc⟩ := extend n _ F' A d hi hp
    refine ⟨c,fun a => (hb a).congr ?_⟩
    filter_upwards [hA] with x hx
    change (d x = a) = (c x = a)
    rw [hc x hx]
  refine ⟨?_, baireColoring_of_homeomorph he F F' hconj hbaire'⟩
  rintro ⟨k, hk⟩
  have hk' : admitsBorelColoring (generatedGraph F') k :=
    admitsBorelColoring_of_homeomorph he.symm F' F hconj_symm hk
  exact admitsBorelColoring_of_homeomorph he F F' hconj (hborel' ⟨k, hk'⟩)

end OMA.R_arxiv_2609_19038_R2
