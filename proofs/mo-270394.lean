import OMAStatements.S_mo_270394
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open MvPowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_270394.main := by
  classical
  intro K _ n k _ f a ha
  let I := Ideal.span (Set.range f)
  change Module.Finite K (MvPowerSeries (Fin n) K ⧸ I)
  have hX (i : Fin n) : (X i : MvPowerSeries (Fin n) K) ^ k ∈ I := by
    rw [← ha i]
    exact I.sum_mem fun j _ => I.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
  let E := {m : Fin n →₀ ℕ // ∀ i, m i < k}
  let enc : E → (Fin n → Fin k) := fun m i => ⟨m.val i, m.property i⟩
  letI : Finite E := Finite.of_injective enc (by
    intro u v h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i))
  letI : Fintype E := Fintype.ofFinite E
  let Q := (Ideal.Quotient.mkₐ K I).toLinearMap
  let L := Fintype.linearCombination K (fun m : E => monomial m.val (1 : K))
  apply Module.Finite.of_surjective (Q.comp L)
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  let trunc (s : Finset (Fin n)) : MvPowerSeries (Fin n) K :=
    fun m => if ∀ i ∈ s, m i < k then coeff m p else 0
  have hcoeff (s : Finset (Fin n)) (m : Fin n →₀ ℕ) :
      coeff m (trunc s) = if ∀ i ∈ s, m i < k then coeff m p else 0 := rfl
  have htrunc (s : Finset (Fin n)) : p - trunc s ∈ I := by
    induction s using Finset.induction_on with
    | empty =>
        have he : trunc ∅ = p := by
          apply MvPowerSeries.ext
          intro m
          simp [hcoeff]
        rw [he, sub_self]
        exact I.zero_mem
    | @insert i s hi ih =>
        have hd : (X i : MvPowerSeries (Fin n) K) ^ k ∣
            trunc s - trunc (insert i s) := by
          apply X_pow_dvd_iff.mpr
          intro m hm
          simp [map_sub, hcoeff, Finset.forall_mem_insert, hm]
        obtain ⟨q, hq⟩ := hd
        have hmem : trunc s - trunc (insert i s) ∈ I := by
          rw [hq, mul_comm]
          exact I.mul_mem_left q (hX i)
        simpa only [sub_add_sub_cancel] using I.add_mem ih hmem
  have hL : L (fun m => coeff m.val p) = trunc Finset.univ := by
    apply MvPowerSeries.ext
    intro m
    simp only [L, Fintype.linearCombination_apply, map_sum, coeff_smul, coeff_monomial,
      hcoeff, Finset.mem_univ, true_implies]
    by_cases hm : ∀ i, m i < k
    · let u : E := ⟨m, hm⟩
      rw [if_pos hm, Finset.sum_eq_single u]
      · simp [u]
      · intro v _ hv
        have hne : m ≠ v.val := fun h => hv (Subtype.ext h.symm)
        simp [hne]
      · simp
    · rw [if_neg hm, Finset.sum_eq_zero]
      intro u _
      have hne : m ≠ u.val := fun h => hm (h.symm ▸ u.property)
      simp [hne]
  refine ⟨fun m => coeff m.val p, ?_⟩
  change Ideal.Quotient.mk I (L (fun m => coeff m.val p)) = Ideal.Quotient.mk I p
  rw [hL, eq_comm, Ideal.Quotient.eq]
  exact htrunc Finset.univ
