import OMAReductions.R_mo_430497_R1
import Mathlib.FieldTheory.KummerExtension

-- Credit: @chaselario
open Polynomial

/-- A function on three points with two distinct values has a unique maximum,
possibly after negating it. Here the function is evaluation at a field element. -/
private theorem mo430497_unique_max {K : Type} [Field K]
    (e : Fin 3 ≃ (K →+* ℝ)) :
    ∃ i : Fin 3, ∃ z : K, ∀ j : Fin 3, j ≠ i → e j z < e i z := by
  classical
  have h01 : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  obtain ⟨x, hx⟩ : ∃ x : K, e 0 x ≠ e 1 x := by
    by_contra! hn
    exact h01 (RingHom.ext hn)
  obtain ⟨z, hz⟩ : ∃ z : K, e 0 z < e 1 z := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨x, h⟩
    · exact ⟨-x, by simpa only [map_neg] using neg_lt_neg h⟩
  rcases lt_trichotomy (e 2 z) (e 1 z) with hc | hc | hc
  · refine ⟨1, z, ?_⟩
    intro j hj
    fin_cases j <;> first | exact hz | exact hc | exact (hj rfl).elim
  · refine ⟨0, -z, ?_⟩
    have h02 : e 0 z < e 2 z := by rw [hc]; exact hz
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp only [map_neg]; exact neg_lt_neg hz
    · simp only [map_neg]; exact neg_lt_neg h02
  · refine ⟨2, z, ?_⟩
    intro j hj
    fin_cases j <;> first | exact hz.trans hc | exact hc | exact (hj rfl).elim

theorem OMA.solution : OMA.R_mo_430497_R1.H1 := by
  classical
  intro K _ _ _ h3
  obtain ⟨eRC⟩ := OMA.R_mo_430497_R1.real_embeddings_equiv_complex_exists K
  let : Fintype (K →+* ℝ) := Fintype.ofEquiv (K →+* ℂ) eRC.symm
  have hcard : Fintype.card (K →+* ℝ) = 3 := by
    rw [Fintype.card_congr eRC, NumberField.Embeddings.card K ℂ, h3]
  let e : Fin 3 ≃ (K →+* ℝ) := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨i, z, hz⟩ := mo430497_unique_max e
  have hj : ∃ j : Fin 3, j ≠ i := by
    by_cases hi : i = 0
    · exact ⟨1, by rw [hi]; decide⟩
    · exact ⟨0, Ne.symm hi⟩
  obtain ⟨j, hji⟩ := hj
  let S := Finset.univ.erase i
  have hmem : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hS : S.Nonempty := ⟨j, hmem⟩
  have hb : S.sup' hS (fun k => e k z) < e i z := by
    rw [Finset.sup'_lt_iff]
    intro k hk
    exact hz k (Finset.mem_erase.mp hk).1
  obtain ⟨q, hq, hqi⟩ := exists_rat_btwn hb
  let d : K := z - (q : K)
  have hpos : 0 < e i d := by
    simpa only [d, map_sub, map_ratCast] using sub_pos.mpr hqi
  have hneg (k : Fin 3) (hk : k ≠ i) : e k d < 0 := by
    have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
    have hl : e k z ≤ S.sup' hS (fun l => e l z) := Finset.le_sup' (fun l => e l z) hkS
    simpa only [d, map_sub, map_ratCast] using sub_neg.mpr (hl.trans_lt hq)
  let f : K[X] := X ^ 2 - C d
  have hpow (b : K) : b ^ 2 ≠ d := by
    intro hb
    have hs : (e j b) ^ 2 = e j d := by
      simpa only [map_pow] using congrArg (e j) hb
    have hn := sq_nonneg (e j b)
    rw [hs] at hn
    exact (not_lt_of_ge hn) (hneg j hji)
  have hf : Irreducible f := by
    change Irreducible (X ^ 2 - C d)
    first
      | exact irreducible_X_pow_sub_C_of_prime Nat.prime_two hpow
      | exact X_pow_sub_C_irreducible_of_prime Nat.prime_two hpow
  let : Fact (Irreducible f) := ⟨hf⟩
  let M := AdjoinRoot f
  let : Field M := inferInstanceAs (Field (AdjoinRoot f))
  let : Algebra K M := inferInstanceAs (Algebra K (AdjoinRoot f))
  have hζ : (primitiveRoots 2 K).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).mpr
      (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  have hf' : Irreducible (X ^ 2 - C d) := hf
  let : IsSplittingField K M (X ^ 2 - C d) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C hζ hf'
  let : Module.Finite K M := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let : NumberField M := NumberField.of_module_finite K M
  refine ⟨M, inferInstance, inferInstance, inferInstance,
    isGalois_of_isSplittingField_X_pow_sub_C hζ hf' M,
    finrank_of_isSplittingField_X_pow_sub_C hζ hf' M, e i, ?_, ?_⟩
  · have hroot : eval₂ (e i) (Real.sqrt (e i d)) f = 0 := by
      simp [f, Real.sq_sqrt (le_of_lt hpos)]
    refine ⟨AdjoinRoot.lift (e i) _ hroot, ?_⟩
    intro x
    change (AdjoinRoot.lift (e i) _ hroot) (algebraMap K (AdjoinRoot f) x) = e i x
    rw [AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.lift_of hroot
  · rintro σ hσ ⟨w, hw⟩
    let k := e.symm σ
    have hke : e k = σ := e.apply_symm_apply σ
    have hki : k ≠ i := by
      intro h
      apply hσ
      rw [← hke, h]
    have hroot : (AdjoinRoot.root f) ^ 2 = algebraMap K M d :=
      root_X_pow_sub_C_pow 2 d
    have hs : (w (AdjoinRoot.root f)) ^ 2 = σ d := by
      simpa only [map_pow, hw d] using congrArg w hroot
    have hn := sq_nonneg (w (AdjoinRoot.root f))
    rw [hs, ← hke] at hn
    exact (not_lt_of_ge hn) (hneg k hki)
