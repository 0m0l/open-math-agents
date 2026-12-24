import OMAStatements.S_mo_187065
open OMA.S_mo_187065
namespace OMAAux_S_mo_187065

theorem main_aux :
    (∀ P, IsLatticePolygon P →
      (invariant P = -1 ↔ i P = 0) ∧
      (i P : ℤ)^2 + 3 * (i P : ℤ) ≤ invariant P + 1) ∧
    (∀ N : ℕ, ∃ P, IsLatticePolygon P ∧ invariant P = -1 ∧
      N ≤ v P ∧ (N : ENNReal) ≤ MeasureTheory.volume P)  := by
  refine ⟨fun P _ => ?_, fun N => ?_⟩
  · have hv : (0:ℤ) ≤ (v P : ℤ) := Int.natCast_nonneg _
    have hi : (0:ℤ) ≤ (i P : ℤ) := Int.natCast_nonneg _
    unfold invariant
    constructor
    · constructor
      · intro h
        have : (i P : ℤ) * ((i P : ℤ) + 3 + 2 * (v P : ℤ)) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h | h
        · exact_mod_cast h
        · omega
      · intro h
        rw [h]
        simp
    · nlinarith
  · set n : ℕ := N + 1 with hn
    let A : Finset (ℤ × ℤ) := {(0,0), ((n:ℤ),0), (0,1), ((n:ℤ),1)}
    let P : Set Plane := convexHull ℝ (lattice '' (A : Set (ℤ × ℤ)))
    have hn0 : (0:ℝ) < n := by positivity
    have hP : P = Set.Icc (0:ℝ) n ×ˢ Set.Icc (0:ℝ) 1 := by
      have e : lattice '' (A : Set (ℤ × ℤ)) = ({0, (n:ℝ)} : Set ℝ) ×ˢ ({0, 1} : Set ℝ) := by
        ext ⟨x, y⟩
        simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
          lattice, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq, Int.cast_zero,
          Int.cast_one, Int.cast_natCast]
        tauto
      show convexHull ℝ _ = _
      rw [e, convexHull_prod, convexHull_pair, convexHull_pair, segment_eq_Icc hn0.le,
        segment_eq_Icc zero_le_one]
    have hint : interior P = Set.Ioo (0:ℝ) n ×ˢ Set.Ioo (0:ℝ) 1 := by
      rw [hP, interior_prod_eq, interior_Icc, interior_Icc]
    have hi0 : i P = 0 := by
      unfold i
      have : lattice ⁻¹' interior P = ∅ := by
        ext ⟨a, b⟩
        rw [hint]
        simp only [Set.mem_preimage, lattice, Set.mem_prod, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ h1 h2
        have a1 : (0:ℤ) < b := by exact_mod_cast h1
        have a2 : b < (1:ℤ) := by exact_mod_cast h2
        omega
      rw [this, Set.ncard_empty]
    refine ⟨P, ⟨?_, A, rfl⟩, ?_, ?_, ?_⟩
    · rw [hint]
      exact (Set.nonempty_Ioo.mpr hn0).prod (Set.nonempty_Ioo.mpr zero_lt_one)
    · unfold invariant
      rw [hi0]
      simp
    · unfold v
      have hfr : frontier P = P \ interior P := by
        have : IsClosed P := by rw [hP]; exact isClosed_Icc.prod isClosed_Icc
        exact this.frontier_eq
      have hfin : (lattice ⁻¹' frontier P).Finite := by
        refine ((Set.finite_Icc (0:ℤ) n).prod (Set.finite_Icc (0:ℤ) 1)).subset ?_
        rintro ⟨a, b⟩ h
        rw [Set.mem_preimage, hfr, hP] at h
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := h
        simp only [lattice] at h1 h2 h3 h4
        exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩
      have hsub : (fun k : ℕ => ((k:ℤ), (0:ℤ))) '' (Set.Iio N) ⊆ lattice ⁻¹' frontier P := by
        rintro _ ⟨k, hk, rfl⟩
        have hk' : k < N := hk
        rw [Set.mem_preimage, hfr, hint, hP]
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩
        · simp [lattice]
        · show (((k:ℤ)) : ℝ) ≤ n
          push_cast
          exact_mod_cast (by omega : k ≤ n)
        · simp [lattice]
        · simp [lattice]
        · have := h.2.1
          simp [lattice] at this
      have := Set.ncard_le_ncard hsub hfin
      rwa [Set.ncard_image_of_injective _ (fun a b h => by simpa using h), Set.ncard_Iio_nat] at this
    · rw [hP, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
        Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_natCast]
      exact_mod_cast (by omega : N ≤ n)
end OMAAux_S_mo_187065

theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by exact @OMAAux_S_mo_187065.main_aux
