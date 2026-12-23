import OMAStatements.S_mo_187065
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by
  refine ⟨fun P _ => ⟨?_, ?_⟩, fun N => ?_⟩
  · unfold OMA.S_mo_187065.invariant
    constructor
    · intro h
      have h0 : (OMA.S_mo_187065.i P : ℤ) * ((OMA.S_mo_187065.i P : ℤ) + 3 +
          2 * (OMA.S_mo_187065.v P : ℤ)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact_mod_cast h1
      · have : (0 : ℤ) ≤ OMA.S_mo_187065.i P := Nat.cast_nonneg _
        have : (0 : ℤ) ≤ OMA.S_mo_187065.v P := Nat.cast_nonneg _
        linarith
    · intro h
      rw [h]
      simp
  · unfold OMA.S_mo_187065.invariant
    have h1 : (0 : ℤ) ≤ OMA.S_mo_187065.i P := Nat.cast_nonneg _
    have h2 : (0 : ℤ) ≤ OMA.S_mo_187065.v P := Nat.cast_nonneg _
    nlinarith [mul_nonneg h1 h2]
  · set M : ℕ := N + 1 with hM
    have hMpos : (0 : ℝ) < M := by rw [hM]; positivity
    let R : Set OMA.S_mo_187065.Plane := Set.Icc (0 : ℝ) M ×ˢ Set.Icc (0 : ℝ) 1
    have hint : interior R = Set.Ioo (0 : ℝ) M ×ˢ Set.Ioo (0 : ℝ) 1 := by
      simp only [R]
      rw [interior_prod_eq, interior_Icc, interior_Icc]
    have hfront : frontier R = R \ (Set.Ioo (0 : ℝ) M ×ˢ Set.Ioo (0 : ℝ) 1) := by
      rw [frontier, (isClosed_Icc.prod isClosed_Icc).closure_eq, hint]
    have hi : OMA.S_mo_187065.i R = 0 := by
      unfold OMA.S_mo_187065.i
      rw [hint]
      have : OMA.S_mo_187065.lattice ⁻¹' (Set.Ioo (0 : ℝ) M ×ˢ Set.Ioo (0 : ℝ) 1) = ∅ := by
        ext ⟨a, b⟩
        simp only [Set.mem_preimage, OMA.S_mo_187065.lattice, Set.mem_prod, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false]
        intro ⟨_, hb0, hb1⟩
        have h0 : (0 : ℤ) < b := by exact_mod_cast hb0
        have h1 : b < 1 := by exact_mod_cast hb1
        omega
      rw [this, Set.ncard_empty]
    have hpoly : OMA.S_mo_187065.IsLatticePolygon R := by
      refine ⟨⟨((M : ℝ) / 2, 1 / 2), ?_⟩, {(0, 0), ((M : ℤ), 0), (0, 1), ((M : ℤ), 1)}, ?_⟩
      · rw [hint]
        refine ⟨⟨by positivity, by linarith⟩, by norm_num, by norm_num⟩
      · have himg : OMA.S_mo_187065.lattice ''
            (({(0, 0), ((M : ℤ), 0), (0, 1), ((M : ℤ), 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
            ({0, (M : ℝ)} : Set ℝ) ×ˢ ({0, 1} : Set ℝ) := by
          ext ⟨x, y⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
            Set.image_singleton, OMA.S_mo_187065.lattice, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq, Int.cast_zero, Int.cast_one,
            Int.cast_natCast]
          tauto
        rw [himg, convexHull_prod, convexHull_pair, convexHull_pair,
          segment_eq_Icc hMpos.le, segment_eq_Icc zero_le_one]
    refine ⟨R, hpoly, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_187065.invariant
      rw [hi]
      simp
    · unfold OMA.S_mo_187065.v
      rw [hfront]
      let T : Finset (ℤ × ℤ) := (Finset.range (N + 1)).image (fun a : ℕ => ((a : ℤ), (0 : ℤ)))
      have hT : (T : Set (ℤ × ℤ)) ⊆ OMA.S_mo_187065.lattice ⁻¹'
          (R \ (Set.Ioo (0 : ℝ) M ×ˢ Set.Ioo (0 : ℝ) 1)) := by
        intro p hp
        simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp
        obtain ⟨a, ha, rfl⟩ := hp
        simp only [Set.mem_preimage, OMA.S_mo_187065.lattice, Set.mem_diff, Set.mem_prod,
          Set.mem_Icc, Set.mem_Ioo, R, Int.cast_natCast, Int.cast_zero]
        refine ⟨⟨⟨by positivity, ?_⟩, by norm_num, by norm_num⟩, fun h => lt_irrefl _ h.2.1⟩
        rw [hM]
        exact_mod_cast ha.le
      have hfin : (OMA.S_mo_187065.lattice ⁻¹'
          (R \ (Set.Ioo (0 : ℝ) M ×ˢ Set.Ioo (0 : ℝ) 1))).Finite := by
        refine Set.Finite.subset ((Set.finite_Icc (0 : ℤ) M).prod (Set.finite_Icc (0 : ℤ) 1)) ?_
        rintro ⟨a, b⟩ hab
        simp only [Set.mem_preimage, OMA.S_mo_187065.lattice, Set.mem_diff, Set.mem_prod,
          Set.mem_Icc, R] at hab
        obtain ⟨⟨⟨ha0, ha1⟩, hb0, hb1⟩, -⟩ := hab
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · exact_mod_cast ha0
        · exact_mod_cast ha1
        · exact_mod_cast hb0
        · exact_mod_cast hb1
      have hcard := Set.ncard_le_ncard hT hfin
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _
        (fun a b h => by simpa using h), Finset.card_range] at hcard
      omega
    · simp only [R]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
        sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_natCast]
      rw [hM]
      exact_mod_cast Nat.le_succ N
