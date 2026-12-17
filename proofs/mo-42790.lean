import OMAStatements.S_mo_42790

open OMA.S_mo_42790
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_42790.main := by
  classical
  intro n f hf hs hp
  let d := TopologicalSpace.denseSeq (Space n)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let I := {i : ℕ × ℕ × ℚ // 2 * (i.2.2 : ℝ) < dist (d i.1) (d i.2.1)}
  let K (i : I) := closedBall (d i.val.1) (i.val.2.2 : ℝ)
  let L (i : I) := closedBall (d i.val.2.1) (i.val.2.2 : ℝ)
  let F (i : I) := (f '' K i) ∩ (f '' L i)
  have hK (i : I) : IsCompact (K i) := isCompact_closedBall _ _
  have hL (i : I) : IsCompact (L i) := isCompact_closedBall _ _
  have hsep (i : I) : ∀ x ∈ L i, x ∉ K i := by
    intro x hxL hxK
    have h1 : dist x (d i.val.1) ≤ (i.val.2.2 : ℝ) := hxK
    have h2 : dist x (d i.val.2.1) ≤ (i.val.2.2 : ℝ) := hxL
    have ht := dist_triangle_left (d i.val.1) (d i.val.2.1) x
    have hi := i.property
    linarith
  have hclosed (i : I) : IsClosed (F i) :=
    ((hK i).image hf).isClosed.inter ((hL i).image hf).isClosed
  have hcover : ⋃ i : I, F i = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, hx, z, hz, hxz⟩ := Metric.ediam_pos_iff'.mp (hp y)
    have hpos : 0 < dist x z := dist_pos.mpr hxz
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show dist x z / 8 < dist x z / 4 by linarith)
    have hrpos : (0 : ℝ) < r := by linarith
    obtain ⟨a, ha⟩ := hd.exists_dist_lt x hrpos
    obtain ⟨b, hb⟩ := hd.exists_dist_lt z hrpos
    have htri := dist_triangle4 x (d a) (d b) z
    rw [dist_comm (d b) z] at htri
    have hab : 2 * (r : ℝ) < dist (d a) (d b) := by linarith
    let i : I := ⟨(a, b, r), hab⟩
    apply mem_iUnion.mpr
    refine ⟨i, ⟨⟨x, le_of_lt ha, ?_⟩, ⟨z, le_of_lt hb, ?_⟩⟩⟩
    · exact mem_singleton_iff.mp hx
    · exact mem_singleton_iff.mp hz
  haveI : Countable I := inferInstanceAs (Countable {i : ℕ × ℕ × ℚ // 2 * (i.2.2 : ℝ) < dist (d i.1) (d i.2.1)})
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let V := interior (F i)
  let U := f ⁻¹' V \ K i
  have hVU : f '' U = V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.1
    · intro hy
      obtain ⟨x, hx, hxy⟩ := (interior_subset hy : y ∈ F i).2
      exact ⟨x, ⟨by change f x ∈ V; rw [hxy]; exact hy, hsep i x hx⟩, hxy⟩
  have hU : U.Nonempty := by
    obtain ⟨y, hy⟩ := hi
    change y ∈ V at hy
    rw [← hVU] at hy
    obtain ⟨x, hx, _⟩ := hy
    exact ⟨x, hx⟩
  refine ⟨U, (isOpen_interior.preimage hf).sdiff (hK i).isClosed, hU, hVU.symm ▸ isOpen_interior, ?_⟩
  intro y h
  obtain ⟨x, hxy⟩ := hs y
  have hx : x ∈ f ⁻¹' {y} := hxy
  have hy : y ∈ V := hxy ▸ (h hx).1
  obtain ⟨z, hz, hzy⟩ := (interior_subset hy : y ∈ F i).1
  exact (h (show z ∈ f ⁻¹' {y} from hzy)).2 hz
