import OMAStatements.S_mo_126672

-- Problem: Shared stock dimensions for rectangular cutting (mo-126672)
-- Credit: @Sprengmeister-dev

namespace MaterialCut
open OMA.S_mo_126672
open scoped BigOperators

/-- For each left endpoint, maximize the total length of a subset of earlier
intervals, subject to the original coordinate as a budget. Appending the
current interval preserves admissibility at every later separated interval. -/
private theorem compressAxis {I : Type*} [Fintype I] (x w : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 < w i) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ x i) ∧
      (∀ i, ∃ s : Finset I, u i = ∑ k ∈ s, w k) ∧
      (∀ i, ∃ s : Finset I, u i + w i = ∑ k ∈ s, w k) ∧
      (∀ i j, x i + w i ≤ x j → u i + w i ≤ u j) := by
  classical
  let length := fun s : Finset I => ∑ k ∈ s, w k
  let valid := fun (i : I) (s : Finset I) =>
    length s ≤ x i ∧ ∀ k ∈ s, x k + w k ≤ x i
  let family := fun i => (Finset.univ : Finset I).powerset.filter (valid i)
  have mem_family (i : I) (s : Finset I) : s ∈ family i ↔ valid i s := by
    simp [family]
  have empty_valid (i : I) : valid i ∅ := by
    simp [valid, length, hx i]
  have exists_best (i : I) := Finset.exists_max_image (family i) length
    ⟨∅, (mem_family i ∅).2 (empty_valid i)⟩
  let best := fun i => (exists_best i).choose
  have good (i : I) : valid i (best i) :=
    (mem_family i _).1 (exists_best i).choose_spec.1
  have maximal (i : I) (s : Finset I) (hs : valid i s) : length s ≤ length (best i) :=
    (exists_best i).choose_spec.2 s ((mem_family i s).2 hs)
  have fresh (i : I) : i ∉ best i := by
    intro hi
    have h := (good i).2 i hi
    exact (not_lt_of_ge h) (lt_add_of_pos_right _ (hw i))
  have append_length (i : I) :
      length (insert i (best i)) = length (best i) + w i := by
    simp [length, Finset.sum_insert (fresh i), add_comm]
  refine ⟨fun i => length (best i), ?_, fun i => (good i).1,
    fun i => ⟨best i, rfl⟩, fun i => ⟨insert i (best i), (append_length i).symm⟩, ?_⟩
  · intro i
    have h := maximal i ∅ (empty_valid i)
    simpa [length] using h
  · intro i j hij
    rw [← append_length]
    apply maximal
    constructor
    · rw [append_length]
      exact (add_le_add (good i).1 (le_refl (w i))).trans hij
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hij
      · exact ((good i).2 k hk).trans ((le_add_of_nonneg_right (hw i).le).trans hij)

/-- The largest grid value below the old dimension dominates all compressed
edges that fit within that dimension. The lower bound also covers unused types. -/
private theorem gridFloor (G : Finset ℝ) (lo old : ℝ) (h : lo ≤ old) :
    ∃ a ∈ insert lo G, lo ≤ a ∧ a ≤ old ∧ ∀ z ∈ G, z ≤ old → z ≤ a := by
  classical
  let s := (insert lo G).filter (· ≤ old)
  have hlo : lo ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., h⟩
  have hne : s.Nonempty := ⟨lo, hlo⟩
  have ha := Finset.mem_filter.mp (s.max'_mem hne)
  refine ⟨s.max' hne, ha.1, s.le_max' lo hlo, ha.2, ?_⟩
  intro z hz hzle
  exact s.le_max' z (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz, hzle⟩)

private theorem gridOfSum {I : Type*} [Fintype I] (w : I → ℝ) {z : ℝ}
    (hz : ∃ s : Finset I, z = ∑ k ∈ s, w k) : z ∈ subsetSums w := by
  classical
  obtain ⟨s, rfl⟩ := hz
  exact Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩

private theorem compressPacking {Item Sheet TypeIndex : Type*} [Fintype Item] [Fintype TypeIndex]
    (sheet : Item → Sheet) (kind : Sheet → TypeIndex)
    (w h : Item → ℝ) (minW maxW minH maxH : TypeIndex → ℝ)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i)
    (p : Packing Item TypeIndex) (hp : Feasible sheet kind w h minW maxW minH maxH p) :
    ∃ q : Packing Item TypeIndex, Feasible sheet kind w h minW maxW minH maxH q ∧
      OnGrid w h minW minH q ∧
      (∀ i, q.x i ≤ p.x i ∧ q.y i ≤ p.y i) ∧
      (∀ t, q.width t ≤ p.width t ∧ q.height t ≤ p.height t) := by
  classical
  obtain ⟨bounds, fits, sep⟩ := hp
  obtain ⟨x, hx0, hxl, hxg, hxe, hxs⟩ := compressAxis p.x w (fun i => (fits i).1) hw
  obtain ⟨y, hy0, hyl, hyg, hye, hys⟩ := compressAxis p.y h (fun i => (fits i).2.1) hh
  choose W hWg hWlo hWle hWedge using
    fun t => gridFloor (subsetSums w) (minW t) (p.width t) (bounds t).1
  choose H hHg hHlo hHle hHedge using
    fun t => gridFloor (subsetSums h) (minH t) (p.height t) (bounds t).2.2.1
  refine ⟨⟨x, y, W, H⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun t => ⟨hWlo t, (hWle t).trans (bounds t).2.1, hHlo t,
      (hHle t).trans (bounds t).2.2.2⟩
  · intro i
    exact ⟨hx0 i, hy0 i,
      hWedge _ _ (gridOfSum w (hxe i)) ((add_le_add (hxl i) le_rfl).trans (fits i).2.2.1),
      hHedge _ _ (gridOfSum h (hye i)) ((add_le_add (hyl i) le_rfl).trans (fits i).2.2.2)⟩
  · intro i j hne hs
    rcases sep i j hne hs with h1 | h2 | h3 | h4
    · exact Or.inl (hxs _ _ h1)
    · exact Or.inr (Or.inl (hxs _ _ h2))
    · exact Or.inr (Or.inr (Or.inl (hys _ _ h3)))
    · exact Or.inr (Or.inr (Or.inr (hys _ _ h4)))
  · exact fun i => ⟨gridOfSum w (hxg i), gridOfSum h (hyg i)⟩
  · exact fun t => ⟨hWg t, hHg t⟩
  · exact fun i => ⟨hxl i, hyl i⟩
  · exact fun t => ⟨hWle t, hHle t⟩


/-- Minimize over the finite grid and compare with any packing by compressing it. -/
private theorem gridOptimum {I S T : Type*} [Fintype I] [Fintype T]
    {sheet : I → S} {kind : S → T}
    {w h : I → ℝ} {minW maxW minH maxH : T → ℝ}
    (compress : ∀ p : Packing I T, Feasible sheet kind w h minW maxW minH maxH p →
      ∃ q : Packing I T, Feasible sheet kind w h minW maxW minH maxH q ∧
        OnGrid w h minW minH q ∧ (∀ i, q.x i ≤ p.x i ∧ q.y i ≤ p.y i) ∧
        (∀ t, q.width t ≤ p.width t ∧ q.height t ≤ p.height t))
    (cost : (T → ℝ) → (T → ℝ) → ℝ)
    (mono : ∀ W W' H H' : T → ℝ, W ≤ W' → H ≤ H' → cost W H ≤ cost W' H')
    (nonempty : ∃ p : Packing I T, Feasible sheet kind w h minW maxW minH maxH p) :
    ∃ q : Packing I T, Feasible sheet kind w h minW maxW minH maxH q ∧
      OnGrid w h minW minH q ∧
      ∀ p : Packing I T, Feasible sheet kind w h minW maxW minH maxH p →
        cost q.width q.height ≤ cost p.width p.height := by
  classical
  let Code := (I → ↥(subsetSums w)) × (I → ↥(subsetSums h)) ×
    ((t : T) → ↥(insert (minW t) (subsetSums w))) ×
    ((t : T) → ↥(insert (minH t) (subsetSums h)))
  let decode : Code → Packing I T := fun c =>
    ⟨fun i => (c.1 i).val, fun i => (c.2.1 i).val,
     fun t => (c.2.2.1 t).val, fun t => (c.2.2.2 t).val⟩
  have grid (c : Code) : OnGrid w h minW minH (decode c) :=
    ⟨fun i => ⟨(c.1 i).property, (c.2.1 i).property⟩,
     fun t => ⟨(c.2.2.1 t).property, (c.2.2.2 t).property⟩⟩
  have encode (q : Packing I T) (hq : OnGrid w h minW minH q) :
      ∃ c : Code, decode c = q := by
    exact ⟨⟨fun i => ⟨q.x i, (hq.1 i).1⟩, fun i => ⟨q.y i, (hq.1 i).2⟩,
             fun t => ⟨q.width t, (hq.2 t).1⟩, fun t => ⟨q.height t, (hq.2 t).2⟩⟩, rfl⟩
  let codes : Finset Code := Finset.univ.filter
    (fun c => Feasible sheet kind w h minW maxW minH maxH (decode c))
  have mem (c : Code) : c ∈ codes ↔ Feasible sheet kind w h minW maxW minH maxH (decode c) := by
    simp [codes]
  obtain ⟨p, hp⟩ := nonempty
  obtain ⟨q, hq, hg, _, _⟩ := compress p hp
  obtain ⟨c, rfl⟩ := encode q hg
  obtain ⟨best, hb, hmin⟩ := codes.exists_min_image
    (fun k => cost (decode k).width (decode k).height) ⟨c, (mem c).2 hq⟩
  refine ⟨decode best, (mem best).1 hb, grid best, ?_⟩
  intro z hz
  obtain ⟨z', hz', hgrid, _, hsize⟩ := compress z hz
  obtain ⟨d, rfl⟩ := encode z' hgrid
  exact (hmin d ((mem d).2 hz')).trans
    (mono _ _ _ _ (fun t => (hsize t).1) (fun t => (hsize t).2))

end MaterialCut

open MaterialCut in
theorem OMA.solution : type_of% @OMA.S_mo_126672.main := by
  intro I S T _ _ sheet kind w h minW maxW minH maxH hw hh
  have compress := compressPacking sheet kind w h minW maxW minH maxH hw hh
  exact ⟨compress, gridOptimum compress⟩
