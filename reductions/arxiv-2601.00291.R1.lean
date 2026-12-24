import OMAStatements.S_arxiv_2601_00291
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace TerraBoxLimit

private def inBox (n m : ℕ) (z : ℤ × ℤ) : Prop :=
  -(m : ℤ) ≤ z.1 ∧ z.1 ≤ m ∧ -(m : ℤ) ≤ z.2 ∧ z.2 ≤ 2*(n : ℤ)+1+m

private def ConnectedBox (R : (ℤ × ℤ) → (ℤ × ℤ) → Prop) (n m : ℕ) (x : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (fun z w ↦ inBox n m z ∧ inBox n m w ∧ R z w) (0,0) x

theorem box_mono {n m k : ℕ} (hm : m ≤ k) {z : ℤ × ℤ} (hz : inBox n m z) :
    inBox n k z := by
  have h : (m : ℤ) ≤ k := by exact_mod_cast hm
  unfold inBox at *
  omega

theorem vertex_in_box (n : ℕ) (z : ℤ × ℤ) : ∃ m, inBox n m z := by
  refine ⟨z.1.natAbs + z.2.natAbs, ?_⟩
  have h1 : z.1 ≤ (z.1.natAbs : ℤ) := Int.le_natAbs
  have h2 : -z.1 ≤ (z.1.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.1))
  have h3 : z.2 ≤ (z.2.natAbs : ℤ) := Int.le_natAbs
  have h4 : -z.2 ≤ (z.2.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.2))
  have h5 : 0 ≤ (z.1.natAbs : ℤ) := Nat.cast_nonneg _
  have h6 : 0 ≤ (z.2.natAbs : ℤ) := Nat.cast_nonneg _
  have hb1 : -z.1 ≤ |z.1| := neg_le_abs _
  have hb2 : -z.2 ≤ |z.2| := neg_le_abs _
  have hc1 : z.1 ≤ |z.1| := le_abs_self _
  have hc2 : z.2 ≤ |z.2| := le_abs_self _
  have ha1 : 0 ≤ |z.1| := abs_nonneg _
  have ha2 : 0 ≤ |z.2| := abs_nonneg _
  have hn : 0 ≤ (n : ℤ) := Nat.cast_nonneg _
  unfold inBox
  push_cast
  omega

theorem connectedBox_mono {R : (ℤ × ℤ) → (ℤ × ℤ) → Prop} {n m k : ℕ}
    (hm : m ≤ k) {x : ℤ × ℤ} (h : ConnectedBox R n m x) : ConnectedBox R n k x := by
  induction h with
  | refl => exact .refl
  | tail h hr ih => exact ih.tail ⟨box_mono hm hr.1, box_mono hm hr.2.1, hr.2.2⟩

theorem connected_iff_exists_box (R : (ℤ × ℤ) → (ℤ × ℤ) → Prop) (n : ℕ)
    (x : ℤ × ℤ) : Relation.ReflTransGen R (0,0) x ↔ ∃ m, ConnectedBox R n m x := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .refl⟩
    | @tail y z h hr ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨a, ha⟩ := vertex_in_box n y
      obtain ⟨b, hb⟩ := vertex_in_box n z
      refine ⟨max m (max a b), ?_⟩
      exact (connectedBox_mono (Nat.le_max_left _ _) hm).tail
        ⟨box_mono (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) ha,
         box_mono (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hb, hr⟩
  · rintro ⟨m, h⟩
    induction h with
    | refl => exact .refl
    | tail h hr ih => exact ih.tail hr.2.2

theorem measure_connected_eq_iSup {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → (ℤ × ℤ) → (ℤ × ℤ) → Prop) (n : ℕ) (x : ℤ × ℤ) :
    μ {ω | Relation.ReflTransGen (R ω) (0,0) x} =
      ⨆ m : ℕ, μ {ω | ConnectedBox (R ω) n m x} := by
  have heq : {ω | Relation.ReflTransGen (R ω) (0,0) x} =
      ⋃ m : ℕ, {ω | ConnectedBox (R ω) n m x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact connected_iff_exists_box (R ω) n x
  rw [heq]
  apply Monotone.measure_iUnion
  intro m k hmk ω hω
  exact connectedBox_mono hmk hω

end TerraBoxLimit

namespace TerraBoxWeights

private def observe {ι Ω : Type*} (X : ι → Ω → Bool) (edges : Finset ι) (ω : Ω) : Finset ι :=
  edges.filter fun i ↦ X i ω = true

private theorem fiber_eq {ι Ω : Type*} [DecidableEq ι] (X : ι → Ω → Bool)
    {edges s : Finset ι} (hs : s ⊆ edges) :
    {ω | observe X edges ω = s} = {ω | ∀ i ∈ edges, X i ω = decide (i ∈ s)} := by
  ext ω
  constructor
  · intro h i hi
    change observe X edges ω = s at h
    have he : i ∈ s ↔ X i ω = true := by
      rw [← h]
      simp [observe, hi]
    cases hX : X i ω <;> simp_all
  · intro h
    change observe X edges ω = s
    ext i
    by_cases hi : i ∈ edges
    · simp [observe, hi, h i hi]
    · have hnot : i ∉ s := fun his ↦ hi (hs his)
      simp [observe, hi, hnot]

theorem measurable_fiber {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (X : ι → Ω → Bool) (hX : ∀ i, Measurable (X i)) {edges s : Finset ι}
    (hs : s ⊆ edges) : MeasurableSet {ω | observe X edges ω = s} := by
  rw [fiber_eq X hs]
  rw [show {ω | ∀ i ∈ edges, X i ω = decide (i ∈ s)} =
      ⋂ i ∈ edges, (X i) ⁻¹' {decide (i ∈ s)} by ext ω; simp]
  exact edges.measurableSet_biInter fun i _ ↦ hX i (MeasurableSet.singleton _)

theorem measure_fiber {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → Bool)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (p : ℝ≥0∞)
    (hp : ∀ i, μ {ω | X i ω = true} = p) {edges s : Finset ι} (hs : s ⊆ edges) :
    μ {ω | observe X edges ω = s} = p ^ s.card * (1 - p) ^ (edges.card - s.card) := by
  have hfalse (i : ι) : μ {ω | X i ω = false} = 1 - p := by
    have hcompl : {ω | X i ω = false} = {ω | X i ω = true}ᶜ := by
      ext ω
      cases X i ω <;> simp
    have ht : MeasurableSet {ω | X i ω = true} := hX i (MeasurableSet.singleton true)
    rw [hcompl, measure_compl ht (measure_ne_top μ _), measure_univ, hp i]
  rw [fiber_eq X hs]
  have h := hind.measure_inter_preimage_eq_mul edges
    (sets := fun i ↦ {decide (i ∈ s)}) (by intro i hi; exact MeasurableSet.singleton _)
  have hform : {ω | ∀ i ∈ edges, X i ω = decide (i ∈ s)} =
      ⋂ i ∈ edges, (X i) ⁻¹' {decide (i ∈ s)} := by
    ext ω
    simp
  rw [hform, h]
  change (∏ i ∈ edges, μ {ω | X i ω = decide (i ∈ s)}) = _
  have hf : edges.filter (· ∈ s) = s := by
    ext i
    simp [and_iff_right_of_imp fun hi ↦ hs hi]
  have hn : edges.filter (· ∉ s) = edges \ s := by
    ext i
    simp
  rw [← Finset.prod_filter_mul_prod_filter_not edges (· ∈ s), hf, hn]
  have hleft : (∏ i ∈ s, μ {ω | X i ω = decide (i ∈ s)}) = p ^ s.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simpa [hi] using hp i
  have hright : (∏ i ∈ edges \ s, μ {ω | X i ω = decide (i ∈ s)}) =
      (1 - p) ^ (edges.card - s.card) := by
    rw [← Finset.card_sdiff_of_subset hs, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by
      have hnot := (Finset.mem_sdiff.mp hi).2
      simpa [hnot] using hfalse i
  rw [hleft, hright]

theorem measure_observe {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → Bool)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (p : ℝ≥0∞)
    (hp : ∀ i, μ {ω | X i ω = true} = p) (edges : Finset ι)
    (test : Finset ι → Prop) [DecidablePred test] :
    μ {ω | test (observe X edges ω)} =
      ∑ s ∈ edges.powerset.filter test, p ^ s.card * (1 - p) ^ (edges.card - s.card) := by
  classical
  let family (s : Finset ι) : Set Ω := {ω | observe X edges ω = s}
  have hobserve (ω : Ω) : observe X edges ω ⊆ edges := Finset.filter_subset _ _
  have hunion : {ω | test (observe X edges ω)} =
      ⋃ s ∈ edges.powerset.filter test, family s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, family]
    constructor
    · intro h
      exact ⟨_, ⟨hobserve ω, h⟩, rfl⟩
    · rintro ⟨s, ⟨_, h⟩, hs⟩
      simpa [hs] using h
  have hdis : (↑(edges.powerset.filter test) : Set (Finset ι)).PairwiseDisjoint family := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun ω ha hb ↦ hab ?_
    exact (show observe X edges ω = a from ha).symm.trans hb
  rw [hunion, measure_biUnion_finset hdis]
  · apply Finset.sum_congr rfl
    intro s hs
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    exact measure_fiber μ X hX hind p hp hsub
  · intro s hs
    exact measurable_fiber X hX (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)

end TerraBoxWeights

namespace TerraRectangle

open OMA.S_arxiv_2601_00291 TerraBoxLimit

private abbrev Vertex := ℤ × ℤ
private abbrev Edge := Vertex × Fin 2

private noncomputable def boxEdges (n m : ℕ) : Finset Edge :=
  let xs := Finset.Icc (-(m : ℤ)) m
  let ys := Finset.Icc (-(m : ℤ)) (2 * (n : ℤ) + 1 + m)
  ((xs.product ys).product Finset.univ).filter fun i ↦
    (i.1 + e i.2).1 ∈ xs ∧ (i.1 + e i.2).2 ∈ ys

theorem mem_boxEdges {n m : ℕ} (i : Edge) :
    i ∈ boxEdges n m ↔ inBox n m i.1 ∧ inBox n m (i.1 + e i.2) := by
  simp [boxEdges, inBox, and_assoc]

private def config (s : Finset Edge) (i : Edge) : Bool := decide (i ∈ s)

theorem box_congr {n m : ℕ} {a b : Edge → Bool} (h : ∀ i ∈ boxEdges n m, a i = b i)
    (x : Vertex) : ConnectedBox (openEdge a) n m x ↔ ConnectedBox (openEdge b) n m x := by
  have hr (z w : Vertex) :
      (inBox n m z ∧ inBox n m w ∧ openEdge a z w) =
        (inBox n m z ∧ inBox n m w ∧ openEdge b z w) := by
    apply propext
    refine and_congr_right fun hz ↦ and_congr_right fun hw ↦ ?_
    simp only [openEdge]
    refine exists_congr fun k ↦ or_congr ?_ ?_
    · refine and_congr_right fun he ↦ ?_
      have hmem : (z, k) ∈ boxEdges n m := (mem_boxEdges _).2 ⟨hz, he ▸ hw⟩
      rw [h _ hmem]
    · refine and_congr_right fun he ↦ ?_
      have hmem : (w, k) ∈ boxEdges n m := (mem_boxEdges _).2 ⟨hw, he ▸ hz⟩
      rw [h _ hmem]
  have hrel := funext fun z ↦ funext fun w ↦ hr z w
  unfold ConnectedBox
  rw [hrel]

private noncomputable def connectedConfigs (n m : ℕ) (x : Vertex) : Finset (Finset Edge) := by
  classical
  exact (boxEdges n m).powerset.filter fun s ↦ ConnectedBox (openEdge (config s)) n m x

private noncomputable def rectangleProb (n m : ℕ) (x : Vertex) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ s ∈ connectedConfigs n m x, p ^ s.card * (1 - p) ^ ((boxEdges n m).card - s.card)

theorem measure_rectangle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Edge → Ω → Bool) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (p : ℝ≥0∞) (hp : ∀ i, μ {ω | X i ω = true} = p)
    (n m : ℕ) (x : Vertex) :
    μ {ω | ConnectedBox (openEdge (fun i ↦ X i ω)) n m x} = rectangleProb n m x p := by
  classical
  let test (s : Finset Edge) := ConnectedBox (openEdge (config s)) n m x
  have heq : {ω | ConnectedBox (openEdge (fun i ↦ X i ω)) n m x} =
      {ω | test (TerraBoxWeights.observe X (boxEdges n m) ω)} := by
    ext ω
    apply box_congr _ x
    intro i hi
    simp [config, TerraBoxWeights.observe, hi]
  rw [heq, TerraBoxWeights.measure_observe μ X hX hind p hp]
  rfl

theorem measure_connected (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Edge → Ω → Bool) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (p : ℝ≥0∞) (hp : ∀ i, μ {ω | X i ω = true} = p)
    (n : ℕ) (x : Vertex) :
    μ {ω | Connected (fun i ↦ X i ω) x} = ⨆ m : ℕ, rectangleProb n m x p := by
  unfold Connected
  rw [measure_connected_eq_iSup μ (fun ω ↦ openEdge (fun i ↦ X i ω)) n x]
  simp_rw [measure_rectangle μ X hX hind p hp]

end TerraRectangle


namespace OMA.R_arxiv_2601_00291_R1

open TerraRectangle

/-- Finite symmetric rectangles at or below the critical bond parameter. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (p : ℝ≥0∞), 0 < n → p ≤ 1 / 2 →
    rectangleProb n m (0, (n : ℤ) + 1) p ≤ rectangleProb n m (0, (n : ℤ)) p

/-- Finite symmetric rectangles at or above the critical bond parameter. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (p : ℝ≥0∞), 0 < n → 1 / 2 ≤ p → p ≤ 1 →
    rectangleProb n m (0, (n : ℤ) + 1) p ≤ rectangleProb n m (0, (n : ℤ)) p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_00291.main := by
  intro hlow hhigh Ω _ μ _ p X _ hp₁ hX hind hp n
  by_cases hn : n = 0
  · subst n
    apply measure_mono
    intro ω _
    exact Relation.ReflTransGen.refl
  · rw [measure_connected Ω μ X hX hind _ hp n, measure_connected Ω μ X hX hind _ hp n]
    apply iSup_mono
    intro m
    rcases le_total (ENNReal.ofReal p) (1 / 2) with h | h
    · exact hlow n m _ (Nat.pos_of_ne_zero hn) h
    · apply hhigh n m _ (Nat.pos_of_ne_zero hn) h
      simpa using ENNReal.ofReal_le_ofReal hp₁

end OMA.R_arxiv_2601_00291_R1
