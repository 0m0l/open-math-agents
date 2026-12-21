import OMAStatements.S_mo_53075
import Mathlib

open scoped NumberField

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53075.main) := by
  intro h
  haveI : NeZero (((3 : ℕ)) : ℚ) := ⟨by norm_num⟩
  letI alg : Algebra ℚ (CyclotomicField 3 ℚ) := CyclotomicField.algebra 3 ℚ
  have hcyc : @IsCyclotomicExtension {2} ℚ ℚ _ _ DivisionRing.toRatAlgebra := by
    rw [IsCyclotomicExtension.iff_adjoin_eq_top]
    refine ⟨?_, ?_⟩
    · intro n hn _
      rw [Set.mem_singleton_iff] at hn
      subst hn
      exact ⟨-1, IsPrimitiveRoot.neg_one 0 (by norm_num)⟩
    · rw [Algebra.eq_top_iff]
      intro x
      exact Subalgebra.algebraMap_mem _ x
  have hc3 : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  obtain ⟨ζ, hζ⟩ := hc3.exists_isPrimitiveRoot (Set.mem_singleton 3) (by norm_num)
  have hst : @IsScalarTower ℚ ℚ (CyclotomicField 3 ℚ) _ alg.toSMul DivisionRing.toRatAlgebra.toSMul := by
    refine ⟨fun q k m => ?_⟩
    rw [Rat.smul_def q (k • m), Algebra.smul_def, Algebra.smul_def, eq_ratCast, eq_ratCast]
    rw [Algebra.smul_def, eq_ratCast]; push_cast; ring
  let reduce : 𝓞 ℚ →+* ZMod 3 := (Int.castRingHom (ZMod 3)).comp Rat.ringOfIntegersEquiv.toRingHom
  have hsurj : Function.Surjective reduce := by
    intro y
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective y
    exact ⟨Rat.ringOfIntegersEquiv.symm n, by simp [reduce, hn]⟩
  have hP : (RingHom.ker reduce).IsPrime := RingHom.ker_isPrime reduce
  have hpP : (((3 : ℕ) : 𝓞 ℚ)) ∈ RingHom.ker reduce := by
    rw [RingHom.mem_ker, map_natCast]; rfl
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker reduce)
    (⊥ : Ideal (𝓞 (CyclotomicField 3 ℚ))) (by simp)
  have hord : orderOf (((3 : ℕ) : ZMod 2)) = 1 := by
    rw [orderOf_eq_one_iff]; decide
  have h' := h 2 3 (by norm_num) Nat.prime_three (by norm_num) ℚ (CyclotomicField 3 ℚ) ζ hζ
    (RingHom.ker reduce) hP hpP Q hQ hQP (ZMod 3) reduce hsurj rfl
    (fun x => if x = 1 then 1 else -1)
    (by
      intro x hx
      rw [hord]
      have e : (3 ^ 1 - 1) / 2 = 1 := by norm_num
      rw [e, pow_one]
      by_cases h1 : x = 1
      · subst h1; simp
      · have h2 : x = -1 := by revert hx h1; revert x; decide
        subst h2
        refine ⟨by simp [h1], ?_⟩
        rw [if_neg h1, map_neg, map_one]) 0
  simp only [hord, OMA.S_mo_53075.digit] at h'
  have hz : IsPrimitiveRoot hζ.toInteger 3 := hζ.toInteger_isPrimitiveRoot
  have hsum := hz.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hsum
  have hs : ∀ f : ZMod 3 → 𝓞 (CyclotomicField 3 ℚ), ∑ x, f x = f 0 + f 1 + f 2 :=
    fun f => Fin.sum_univ_three f
  rw [hs] at h'
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  have n1 : (1 : ZMod 3) ≠ 0 := by decide
  have n2 : (2 : ZMod 3) ≠ 0 := by decide
  simp only [Algebra.trace_self_apply, v1, v2, if_neg n1, if_neg n2, if_true] at h'
  simp at h'
  have h3 : (3 : 𝓞 (CyclotomicField 3 ℚ)) ∈ Q := by
    have : ((3 : ℕ) : 𝓞 ℚ) ∈ Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField 3 ℚ))) Q := by
      rw [hQP]; exact hpP
    rw [Ideal.mem_comap, map_natCast] at this
    exact_mod_cast this
  have h2 : hζ.toInteger + hζ.toInteger ^ 2 - 1 = -2 := by linear_combination hsum
  rw [h2] at h'
  apply hQ.ne_top
  rw [Ideal.eq_top_iff_one]
  have : (1 : 𝓞 (CyclotomicField 3 ℚ)) = 3 + -2 := by ring
  rw [this]
  exact Q.add_mem h3 h'
