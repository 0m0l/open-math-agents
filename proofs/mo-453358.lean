import OMAStatements.S_mo_453358

/- Based on #35717 and #67810. Keep the maximal separated set construction.
Count one cover at a time, using subadditivity to handle overlaps. -/

open OMA.S_mo_453358 Set Metric
open scoped ENat

private theorem half_cover_of_packing {X : Type} [MetricSpace X] {N : ℕ}
    (h : doublingByPacking X N) : coversByHalfBalls X N := by
  classical
  intro x r hr
  let valid (C : Finset X) : Prop :=
    (C : Set X) ⊆ ball x r ∧ distSeparated (r / 2) (C : Set X)
  let sizes (l : ℕ) : Prop := ∃ C : Finset X, C.card = l ∧ valid C
  have h0 : sizes 0 := ⟨∅, rfl, by simp [valid, distSeparated]⟩
  have bound {C : Finset X} (hc : valid C) : C.card ≤ N := by
    have hb := h.2 x r hr (C : Set X) hc.1 hc.2
    simpa [Set.encard_coe_eq_coe_finsetCard] using hb
  obtain ⟨C, hC, hc⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨C, bound hc, ?_⟩
  intro y hy
  by_contra hmiss
  have hfar (c : X) (hcc : c ∈ C) : r / 2 ≤ dist y c := by
    by_contra! hclose
    exact hmiss (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hcc, hclose⟩⟩)
  have hyC : y ∉ C := fun h => by linarith [hfar y h, dist_self y]
  have hnew : valid (insert y C) :=
    ⟨by rw [Finset.coe_insert]; exact Set.insert_subset hy hc.1,
      by rw [Finset.coe_insert]
         exact hc.2.insert fun b hb _ => ⟨hfar b hb, by rw [dist_comm]; exact hfar b hb⟩⟩
  have hmax : (insert y C).card ≤ Nat.findGreatest sizes N :=
    Nat.le_findGreatest (bound hnew) ⟨insert y C, rfl, hnew⟩
  rw [Finset.card_insert_of_notMem hyC, ← hC] at hmax
  omega

private theorem count_cover {X : Type} [MetricSpace X] {M K : ℕ}
    (h : coversByHalfBalls X M) {x : X} {r : ℝ} (hr : 0 < r) {S : Set X}
    (hs : S ⊆ ball x r) (bound : ∀ c, (S ∩ ball c (r / 2)).encard ≤ K) :
    S.encard ≤ (M * K : ℕ) := by
  obtain ⟨C, hC, hc⟩ := h x r hr
  let B (c : X) := S ∩ ball c (r / 2)
  have sub : S ⊆ ⋃ c ∈ C, B c := by
    intro y hy
    obtain ⟨c, hc, hcy⟩ := mem_iUnion₂.mp (hc (hs hy))
    exact mem_iUnion₂.mpr ⟨c, hc, hy, hcy⟩
  calc
    S.encard ≤ _ := (encard_le_encard sub).trans (C.set_encard_biUnion_le B)
    _ ≤ ∑ _c ∈ C, (K : ℕ∞) := Finset.sum_le_sum fun c _ => bound c
    _ = (↑(C.card * K) : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hC)

theorem OMA.solution : type_of% @OMA.S_mo_453358.main := by
  intro X _
  constructor
  · intro M hM h
    refine ⟨Nat.pow_pos hM, ?_⟩
    intro x r hr S hS hsep
    rw [pow_two]
    refine count_cover h hr hS fun c => ?_
    suffices h₁ : (S ∩ ball c (r / 2)).encard ≤ (M * 1 : ℕ) by simpa using h₁
    refine count_cover h (half_pos hr) inter_subset_right fun d => ?_
    rw [Nat.cast_one, encard_le_one_iff]
    intro u v hu hv
    by_contra hne
    have hu' := mem_ball.mp hu.2
    have hv' := mem_ball.mp hv.2
    linarith [hsep hu.1.1 hv.1.1 hne, dist_triangle_right u v d]
  · intro N hN k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using hN.2
    | succ k hk ih =>
      intro x r hr S hS hsep
      rw [pow_succ']
      refine count_cover (half_cover_of_packing hN) hr hS fun c =>
        ih c _ (half_pos hr) _ inter_subset_right ?_
      intro u hu v hv huv
      simpa only [pow_succ', div_div] using hsep hu.1 hv.1 huv
