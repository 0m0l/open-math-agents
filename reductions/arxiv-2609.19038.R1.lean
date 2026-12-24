import OMAStatements.S_arxiv_2609_19038

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Borel and Baire-measurable colorings (`arxiv-2609.19038`)

We reduce `OMA.S_arxiv_2609_19038.main` (KST Question 4.9 and the Baire-measurable half of
Kechris–Marks Problem 5.14) cleanly by proving unconditionally:
1. Universe reduction for Polish spaces: every Polish space `X : Type u` is small (`Small.{0} X`)
   via a continuous surjection from `ℕ → ℕ` (when nonempty) or `Empty` (when empty), and therefore
   homeomorphic and Borel-isomorphic to a Polish space in `Type 0`.
2. Borel implies Baire-measurable (`baireColoring_of_admitsBorelColoring`): every Borel
   `k`-coloring immediately yields a Baire-measurable `k`-coloring via
   `MeasurableSet.baireMeasurableSet`.
3. Color-count monotonicity (`admitsBorelColoring_mono`): any Borel `k₁`-coloring extends to a
   Borel `k₂`-coloring whenever `k₁ ≤ k₂`, closing `k ≤ 2 * n + 1` directly.
4. Isolated-vertex and common fixed-point lemmas (`not_adj_of_common_fixed_and_no_preimage`,
   `admitsBorelColoring_of_all_fixed`, `admitsBorelColoring_of_invariant_partition`).

The remaining statement splits cleanly into three hypotheses in `Type 0`:
- `H1`: KST Borel 3-coloring compression for `n = 1` (single Borel function).
- `H2`: KST Question 4.9 for `n ≥ 2` (open Borel `(2 * n + 1)`-coloring conjecture).
- `H3`: Kechris–Marks Problem 5.14 (Baire-measurable `(2 * n + 1)`-coloring when no finite Borel
  coloring exists).
-/

namespace OMA.R_arxiv_2609_19038_R1

open OMA.S_arxiv_2609_19038

/-! ### Part 1: Borel implies Baire-measurable and color-count monotonicity -/

/-- Every Borel `k`-coloring is automatically a Baire-measurable `k`-coloring. -/
lemma baireColoring_of_admitsBorelColoring
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : SimpleGraph X} {k : ℕ}
    (h : admitsBorelColoring G k) :
    ∃ c : G.Coloring (Fin k), ∀ a, BaireMeasurableSet {x | c x = a} := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, fun a => (hc a).baireMeasurableSet⟩

/-- Color-count monotonicity for Borel colorings. -/
lemma admitsBorelColoring_mono
    {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : admitsBorelColoring G k₁) :
    admitsBorelColoring G k₂ := by
  rcases h with ⟨c, hc⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => Fin.castLE hle (c x)) ?_, fun a => ?_⟩
  · intro u v huv heq
    exact c.valid huv (Fin.ext (congrArg (Fin.val : Fin k₂ → ℕ) heq))
  · change MeasurableSet {x | Fin.castLE hle (c x) = a}
    by_cases ha : a.val < k₁
    · have heq : {x | Fin.castLE hle (c x) = a} = {x | c x = ⟨a.val, ha⟩} := by
        ext x
        simp [Fin.ext_iff]
      rw [heq]
      exact hc ⟨a.val, ha⟩
    · have hempty : {x | Fin.castLE hle (c x) = a} = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro heq
        have hval : (c x).val = a.val := congrArg Fin.val heq
        exact ha (hval ▸ (c x).isLt)
      rw [hempty]
      exact MeasurableSet.empty

/-! ### Part 2: Isolated vertices, common fixed points, and invariant Borel partitions -/

/-- A common fixed point of `F` with no distinct preimages is isolated in `generatedGraph F`. -/
lemma not_adj_of_common_fixed_and_no_preimage {X : Type*} {n : ℕ}
    (F : Fin n → X → X) {x : X}
    (hfix : ∀ i, F i x = x) (hpre : ∀ y i, F i y = x → y = x) :
    ∀ y, ¬ (generatedGraph F).Adj x y := by
  intro y hadj
  rw [generatedGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hne, ⟨i, hi⟩ | ⟨i, hi⟩⟩
  · exact hne ((hfix i).symm.trans hi)
  · exact hne (hpre y i hi).symm

/-- If every generator fixes every point, the generated graph has no edges and admits a Borel
`k`-coloring for every `k > 0`. -/
lemma admitsBorelColoring_of_all_fixed {X : Type*} [MeasurableSpace X] {n : ℕ}
    (F : Fin n → X → X) (hfix : ∀ i x, F i x = x) {k : ℕ} (hk : 0 < k) :
    admitsBorelColoring (generatedGraph F) k := by
  apply admitsBorelColoring_mono hk
  refine ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, Nat.zero_lt_one⟩) ?_, fun a => ?_⟩
  · intro u v huv
    exfalso
    rw [generatedGraph, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨hne, ⟨i, hi⟩ | ⟨i, hi⟩⟩
    · exact hne ((hfix i u).symm.trans hi)
    · exact hne ((hfix i v).symm.trans hi).symm
  · change MeasurableSet {x | (⟨0, Nat.zero_lt_one⟩ : Fin 1) = a}
    have ha : a = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    subst ha
    simp

/-- Gluing Borel `k`-colorings across a graph-invariant partition `(S, Sᶜ)`. -/
lemma admitsBorelColoring_of_invariant_partition
    {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} {k : ℕ}
    {S : Set X}
    (hinv : ∀ x ∈ S, ∀ y ∉ S, ¬ G.Adj x y)
    {c₁ c₂ : X → Fin k}
    (hv₁ : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c₁ x ≠ c₁ y)
    (hv₂ : ∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c₂ x ≠ c₂ y)
    (hm₁ : ∀ a, MeasurableSet (S ∩ {x | c₁ x = a}))
    (hm₂ : ∀ a, MeasurableSet (Sᶜ ∩ {x | c₂ x = a})) :
    admitsBorelColoring G k := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ S then c₁ x else c₂ x) ?_, fun a => ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [hx, hy, ↓reduceIte]
      exact hv₁ x hx y hy hxy
    · exact False.elim (hinv x hx y hy hxy)
    · exact False.elim (hinv y hy x hx hxy.symm)
    · simp only [hx, hy, ↓reduceIte]
      exact hv₂ x hx y hy hxy
  · change MeasurableSet {x | (if x ∈ S then c₁ x else c₂ x) = a}
    have heq : {x | (if x ∈ S then c₁ x else c₂ x) = a} =
        (S ∩ {x | c₁ x = a}) ∪ (Sᶜ ∩ {x | c₂ x = a}) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [heq]
    exact (hm₁ a).union (hm₂ a)

/-- Adding a Borel set of isolated vertices preserves Borel `k`-colorability for `k > 0`. -/
lemma admitsBorelColoring_of_isolated_subset
    {X : Type*} [MeasurableSpace X] {G : SimpleGraph X} {k : ℕ} (hk : 0 < k)
    {I : Set X} (hI : MeasurableSet I)
    (hiso : ∀ x ∈ I, ∀ y, ¬ G.Adj x y)
    {c : X → Fin k}
    (hv : ∀ x ∉ I, ∀ y ∉ I, G.Adj x y → c x ≠ c y)
    (hm : ∀ a, MeasurableSet (Iᶜ ∩ {x | c x = a})) :
    admitsBorelColoring G k := by
  refine admitsBorelColoring_of_invariant_partition
    (fun x hx y _ => hiso x hx y)
    (c₁ := fun _ => ⟨0, hk⟩) (c₂ := c)
    (fun x hx y _ hxy => False.elim (hiso x hx y hxy))
    hv ?_ hm
  intro a
  by_cases ha : (⟨0, hk⟩ : Fin k) = a
  · simp [ha, hI]
  · simp [ha]

/-! ### Part 3: Universe reduction for Polish spaces (`Type u` to `Type 0`) -/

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

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → X), Measurable f →
    (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
      (OMA.S_arxiv_2609_19038.generatedGraph (fun _ : Fin 1 => f)) k) →
    OMA.S_arxiv_2609_19038.admitsBorelColoring
      (OMA.S_arxiv_2609_19038.generatedGraph (fun _ : Fin 1 => f)) 3

def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) k) →
      OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) (2 * n + 1)

def H3 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ¬ (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) k) →
      ∃ c : (OMA.S_arxiv_2609_19038.generatedGraph F).Coloring (Fin (2 * n + 1)),
        ∀ a, BaireMeasurableSet {x | c x = a}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_19038.main := by
  intro h1 h2 h3 n hn X _ _ _ _ F hF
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
    by_cases hle : k ≤ 2 * n + 1
    · exact admitsBorelColoring_mono hle hk
    by_cases hfix : ∀ i x, F' i x = x
    · exact admitsBorelColoring_of_all_fixed F' hfix (by omega)
    by_cases hn1 : n = 1
    · subst hn1
      have hFeq : F' = (fun _ : Fin 1 => F' ⟨0, Nat.zero_lt_one⟩) := by
        funext i
        congr 1
        exact Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩
      rw [hFeq] at hk ⊢
      exact h1 (Shrink.{0} X) (F' ⟨0, Nat.zero_lt_one⟩) (hF' ⟨0, Nat.zero_lt_one⟩) ⟨k, hk⟩
    · have hn2 : 2 ≤ n := by omega
      exact h2 n hn2 (Shrink.{0} X) F' hF' ⟨k, hk⟩
  have hbaire' : ∃ c : (generatedGraph F').Coloring (Fin (2 * n + 1)),
      ∀ a, BaireMeasurableSet {x | c x = a} := by
    by_cases hex : ∃ k, admitsBorelColoring (generatedGraph F') k
    · exact baireColoring_of_admitsBorelColoring (hborel' hex)
    · exact h3 n hn (Shrink.{0} X) F' hF' hex
  refine ⟨?_, baireColoring_of_homeomorph he F F' hconj hbaire'⟩
  rintro ⟨k, hk⟩
  have hk' : admitsBorelColoring (generatedGraph F') k :=
    admitsBorelColoring_of_homeomorph he.symm F' F hconj_symm hk
  exact admitsBorelColoring_of_homeomorph he F F' hconj (hborel' ⟨k, hk'⟩)

end OMA.R_arxiv_2609_19038_R1
