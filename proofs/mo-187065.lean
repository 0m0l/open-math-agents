import OMAStatements.S_mo_187065
import Mathlib

/-!
Part 1 is algebra: invariant + 1 = i (i + 3 + 2v), and i + 3 + 2v > 0.
Part 2: the rectangle P = [0, N+1] × [0, 1] is the convex hull of its four lattice corners, its
interior (0, N+1) × (0, 1) contains no lattice point (so i P = 0 and invariant P = -1), the
lattice points (j, 0) for j < N lie on its frontier, and its area is N + 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by
  refine ⟨fun P _ => ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩, fun N => ?_⟩
  · rcases Nat.eq_zero_or_pos (OMA.S_mo_187065.i P) with h0 | hpos
    · exact h0
    · exfalso
      have h1 : (1 : ℤ) ≤ OMA.S_mo_187065.i P := by exact_mod_cast hpos
      have h2 : (0 : ℤ) ≤ OMA.S_mo_187065.v P := Int.natCast_nonneg _
      unfold OMA.S_mo_187065.invariant at h
      nlinarith [mul_nonneg h2 (le_trans zero_le_one h1)]
  · simp [OMA.S_mo_187065.invariant, h]
  · have h1 : (0 : ℤ) ≤ OMA.S_mo_187065.i P := Int.natCast_nonneg _
    have h2 : (0 : ℤ) ≤ OMA.S_mo_187065.v P := Int.natCast_nonneg _
    unfold OMA.S_mo_187065.invariant
    nlinarith [mul_nonneg h1 h2]
  obtain ⟨P, hPdef⟩ : ∃ P : Set OMA.S_mo_187065.Plane,
      P = Set.Icc (0 : ℝ) ((N : ℝ) + 1) ×ˢ Set.Icc (0 : ℝ) 1 := ⟨_, rfl⟩
  have hint : interior P = Set.Ioo (0 : ℝ) ((N : ℝ) + 1) ×ˢ Set.Ioo (0 : ℝ) 1 := by
    rw [hPdef, interior_prod_eq, interior_Icc, interior_Icc]
  have hclosed : IsClosed P := by
    rw [hPdef]
    exact isClosed_Icc.prod isClosed_Icc
  have hempty : OMA.S_mo_187065.lattice ⁻¹' interior P = ∅ := by
    rw [hint]
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, OMA.S_mo_187065.lattice, Set.mem_prod, Set.mem_Ioo,
      Set.mem_empty_iff_false, iff_false]
    intro h
    have h1 : (0 : ℤ) < b := by exact_mod_cast h.2.1
    have h2 : b < 1 := by exact_mod_cast h.2.2
    omega
  have hi0 : OMA.S_mo_187065.i P = 0 := by
    unfold OMA.S_mo_187065.i
    rw [hempty, Set.ncard_empty]
  have hne : (interior P).Nonempty := by
    refine ⟨(1 / 2, 1 / 2), ?_⟩
    rw [hint]
    simp only [Set.mem_prod, Set.mem_Ioo]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  let A : Finset (ℤ × ℤ) := ({0, (N : ℤ) + 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)
  have hP : P = convexHull ℝ (OMA.S_mo_187065.lattice '' (A : Set (ℤ × ℤ))) := by
    have himg : OMA.S_mo_187065.lattice '' (A : Set (ℤ × ℤ)) =
        (((↑) : ℤ → ℝ) '' ({0, (N : ℤ) + 1} : Set ℤ)) ×ˢ (((↑) : ℤ → ℝ) '' ({0, 1} : Set ℤ)) := by
      rw [Set.prod_image_image_eq]
      show (fun z : ℤ × ℤ => ((z.1 : ℝ), (z.2 : ℝ))) '' (A : Set (ℤ × ℤ)) = _
      simp only [A, Finset.coe_product, Finset.coe_insert, Finset.coe_singleton]
    rw [himg, Set.image_insert_eq, Set.image_singleton, Set.image_insert_eq, Set.image_singleton,
      convexHull_prod, convexHull_pair, convexHull_pair,
      segment_eq_Icc (show ((0 : ℤ) : ℝ) ≤ (((N : ℤ) + 1 : ℤ) : ℝ) by
        exact_mod_cast (by positivity : (0 : ℤ) ≤ (N : ℤ) + 1)),
      segment_eq_Icc (show ((0 : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) by
        exact_mod_cast (zero_le_one : (0 : ℤ) ≤ 1)), hPdef]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_add, Int.cast_natCast]
  have hpoly : OMA.S_mo_187065.IsLatticePolygon P := by
    unfold OMA.S_mo_187065.IsLatticePolygon
    exact ⟨hne, A, hP⟩
  have hinv : OMA.S_mo_187065.invariant P = -1 := by
    simp [OMA.S_mo_187065.invariant, hi0]
  have hfin : (OMA.S_mo_187065.lattice ⁻¹' frontier P).Finite := by
    refine ((Set.finite_Icc (0 : ℤ) ((N : ℤ) + 1)).prod (Set.finite_Icc (0 : ℤ) 1)).subset ?_
    rintro ⟨a, b⟩ hz
    rw [Set.mem_preimage, hclosed.frontier_eq] at hz
    simp only [hPdef, Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, OMA.S_mo_187065.lattice] at hz
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact_mod_cast hz.1.1.1
    · exact_mod_cast hz.1.1.2
    · exact_mod_cast hz.1.2.1
    · exact_mod_cast hz.1.2.2
  have hv : N ≤ OMA.S_mo_187065.v P := by
    unfold OMA.S_mo_187065.v
    let S : Finset (ℤ × ℤ) := (Finset.range N).image (fun j : ℕ => ((j : ℤ), (0 : ℤ)))
    have hS : S.card = N := by
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]
    calc N = (S : Set (ℤ × ℤ)).ncard := by rw [Set.ncard_coe_finset, hS]
      _ ≤ _ := Set.ncard_le_ncard ?_ hfin
    intro z hz
    rw [Finset.mem_coe] at hz
    simp only [S, Finset.mem_image, Finset.mem_range] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    rw [Set.mem_preimage, hclosed.frontier_eq, Set.mem_sdiff, hint]
    refine ⟨?_, ?_⟩
    · rw [hPdef]
      show ((j : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) ((N : ℝ) + 1) ∧ ((0 : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
      have hj' : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast j
      have hjN : (j : ℝ) < N := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [hj', Int.cast_zero]
      exact ⟨⟨hj0, by linarith⟩, le_refl 0, zero_le_one⟩
    · intro h
      have h0 : (0 : ℝ) < ((0 : ℤ) : ℝ) := h.2.1
      norm_num at h0
  have hvol : (N : ENNReal) ≤ MeasureTheory.volume P := by
    rw [hPdef, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨P, hpoly, hinv, hv, hvol⟩
