import OMAStatements.S_mo_492686

open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise Topology

theorem OMA.solution : type_of% @OMA.S_mo_492686.main := by
  let r : Setoid ℝ := {
    r := fun x y => ∃ q : ℚ, x - y = q
    iseqv := by
      constructor
      · intro x
        exact ⟨0, by simp⟩
      · rintro x y ⟨q, hq⟩
        exact ⟨-q, by push_cast; linarith⟩
      · rintro x y z ⟨q, hq⟩ ⟨p, hp⟩
        exact ⟨q + p, by push_cast; linarith⟩ }
  let E := range (Quotient.out : Quotient r → ℝ)
  have hpos : 0 < volume E := by
    by_contra! h
    have hc : (univ : Set ℝ) ⊆ ⋃ q : ℚ, (fun x : ℝ => x + q) ⁻¹' E := by
      intro x _
      let a := Quotient.mk r x
      have ha : r.r a.out x := Quotient.exact a.out_eq
      obtain ⟨q, hq⟩ := ha
      exact mem_iUnion.mpr ⟨q, a, by linarith⟩
    apply (show 0 < volume (univ : Set ℝ) from measure_univ_pos.mpr (NeZero.ne _)).ne'
    refine measure_mono_null hc (measure_iUnion_null fun q => ?_)
    rw [measure_preimage_add_right]
    exact nonpos_iff_eq_zero.mp h
  have hn : ¬ NullMeasurableSet E volume := by
    intro he
    obtain ⟨t, ht, hm, ha⟩ := he.exists_measurable_subset_ae_eq
    have hp : 0 < volume t := by rwa [measure_congr ha]
    have hn := sub_mem_nhds_zero_of_addHaar_pos volume t hm hp
    obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hab.2
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp (hs ⟨hab.1.trans hq, hqb⟩)
    obtain ⟨u, rfl⟩ := ht hx
    obtain ⟨v, rfl⟩ := ht hy
    have huv : Quotient.mk r u.out = Quotient.mk r v.out := Quotient.sound ⟨q, hxy⟩
    rw [u.out_eq, v.out_eq] at huv
    subst v
    exact hq.ne (by simpa using hxy)
  exact ⟨E, hn, fun hm => hn hm.nullMeasurableSet⟩
