import OMAStatements.S_mo_501402
import Mathlib
open AlgebraicGeometry Set Polynomial Topology PrimeSpectrum Ideal
private theorem j {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X,Y)) (h : ∀ x, g x ⤳ f x) : f.Homotopic g := by
  classical
  refine ⟨{ toFun := fun p => if p.1 = 0 then f p.2 else g p.2
            continuous_toFun := ?_
            map_zero_left := by simp
            map_one_left := by simp }⟩
  rw [continuous_def]
  intro U t
  have e : (fun p : unitInterval × X => if p.1 = 0 then f p.2 else g p.2) ⁻¹' U =
      Prod.snd ⁻¹' (f ⁻¹' U) ∪ (Prod.fst ⁻¹' ({0}ᶜ : Set unitInterval) ∩ Prod.snd ⁻¹' (g ⁻¹' U)) := by
    ext p
    by_cases p : p.1 = 0
    · simp [p]
    · simp only [mem_preimage, p, if_false, mem_union, mem_inter_iff, mem_compl_iff, mem_singleton_iff, not_false_eq_true, true_and]
      exact ⟨Or.inr, fun q => q.elim (fun hf => (h _).mem_open t hf) id⟩
  rw [e]
  exact ((t.preimage f.continuous).preimage continuous_snd).union (((isClosed_singleton.isOpen_compl).preimage continuous_fst).inter ((t.preimage g.continuous).preimage continuous_snd))
theorem OMA.solution : type_of% @OMA.S_mo_501402.main := by
  constructor
  · intro X _
    apply (contractible_iff_id_nullhomotopic X).2
    exact ⟨genericPoint X, j _ _ (genericPoint_specializes (α := X))⟩
  · intro R _
    let f : C(PrimeSpectrum (Polynomial R), PrimeSpectrum R) := ⟨comap C, continuous_comap _⟩
    let g : PrimeSpectrum R → PrimeSpectrum (Polynomial R) := fun p => ⟨p.asIdeal.map C, inferInstance⟩
    have h : Continuous g := by
      apply isTopologicalBasis_basic_opens.continuous_iff.mpr
      rintro _ ⟨s, rfl⟩
      change IsOpen {p : PrimeSpectrum R | s ∉ p.asIdeal.map C}
      convert isOpen_iUnion fun n => (basicOpen (s.coeff n)).isOpen using 1
      ext p
      simp [mem_map_C_iff]
    let G : C(PrimeSpectrum R, PrimeSpectrum (Polynomial R)) := ⟨g,h⟩
    refine ⟨{ toFun := f
              invFun := G
              left_inv := ?_
              right_inv := ?_ }, fun _ => rfl⟩
    · apply ContinuousMap.Homotopic.symm
      apply j
      intro p
      apply (le_iff_specializes _ _).mp
      exact map_comap_le
    · have e : f.comp G = ContinuousMap.id _ := by
        ext p a
        change C a ∈ p.asIdeal.map C ↔ a ∈ p.asIdeal
        rw [mem_map_C_iff]
        constructor
        · intro h
          simpa using h 0
        · intro h n
          cases n <;> simp [h]
      rw [e]

