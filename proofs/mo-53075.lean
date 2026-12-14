import OMAStatements.S_mo_53075
import Mathlib



/-! Specialize at zero for the cubic cyclotomic field. -/
open scoped NumberField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53075.main) := by
  have cyc2' : IsCyclotomicExtension {2} ℚ ℚ := by
    rw [IsCyclotomicExtension.iff_singleton]
    refine ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by norm_num)⟩, fun x => ?_⟩
    have := Subalgebra.algebraMap_mem (Algebra.adjoin ℚ {b : ℚ | b ^ 2 = 1}) x
    rwa [Algebra.algebraMap_self, RingHom.id_apply] at this
  have cyc3 (inst : Algebra ℚ (CyclotomicField 3 ℚ)) :
      @IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) _ _ inst := by
    have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
    rw [Subsingleton.elim inst (CyclotomicField.algebra 3 ℚ)]
    exact CyclotomicField.isCyclotomicExtension 3 ℚ
  intro h
  let red : 𝓞 ℚ →+* ZMod 3 :=
    (Int.castRingHom (ZMod 3)).comp (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
  have hred : Function.Surjective red := ZMod.ringHom_surjective red
  have hP : (RingHom.ker red).IsPrime := RingHom.ker_isPrime red
  have h3P : ((3 : ℕ) : 𝓞 ℚ) ∈ RingHom.ker red := by
    rw [RingHom.mem_ker, map_natCast]
    decide
  have hker : RingHom.ker (algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField 3 ℚ))) ≤ RingHom.ker red := by
    rw [NumberField.RingOfIntegers.ker_algebraMap_eq_bot]
    exact bot_le
  obtain ⟨Q, hQ, hQP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 (CyclotomicField 3 ℚ))
      (RingHom.ker red) hker
  let χ (x : ZMod 3) : 𝓞 ℚ := if x = 1 then 1 else -1
  have c1 : χ 1 = 1 := if_pos rfl
  have c2 : χ 2 = -1 := if_neg (by decide)
  have hord : orderOf ((3 : ℕ) : ZMod 2) = 1 := by
    rw [orderOf_eq_one_iff]; decide
  have hχ : ∀ x : ZMod 3, x ≠ 0 → χ x ^ 2 = 1 ∧
      red (χ x) = x ^ ((3 ^ orderOf ((3 : ℕ) : ZMod 2) - 1) / 2) := by
    intro x hx
    rw [hord]
    fin_cases x
    · exact absurd rfl hx
    · show χ 1 ^ 2 = 1 ∧ red (χ 1) = 1 ^ ((3 ^ 1 - 1) / 2)
      rw [c1]; simp
    · show χ 2 ^ 2 = 1 ∧ red (χ 2) = 2 ^ ((3 ^ 1 - 1) / 2)
      rw [c2, map_neg, map_one]
      exact ⟨by ring, by decide⟩
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := cyc3 _
  have : @IsCyclotomicExtension {2} ℚ ℚ Rat.commRing (@Field.toCommRing ℚ Rat.instField)
      (@DivisionRing.toRatAlgebra ℚ (@Field.toDivisionRing ℚ Rat.instField) inferInstance) := cyc2'
  have := h 2 3 (by norm_num) Nat.prime_three (by norm_num) ℚ (CyclotomicField 3 ℚ)
    (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ))
    (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ))
    (RingHom.ker red) hP h3P Q hQ hQP (ZMod 3) red hred rfl χ hχ 0
  simp only [OMA.S_mo_53075.digit, hord] at this
  simp only [Finset.range_one, Finset.sum_singleton, Finset.prod_singleton, neg_zero, EuclideanDomain.zero_mod, Int.toNat_zero, pow_zero, map_one, one_mul, Nat.zero_div, Nat.zero_mod, Nat.factorial_zero, Nat.cast_one, Algebra.trace_self, LinearMap.id_apply, zero_add, pow_one] at this
  have sum3 (f : ZMod 3 → 𝓞 (CyclotomicField 3 ℚ)) : ∑ x, f x = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  rw [sum3] at this
  rw [if_pos rfl, if_neg (show (1 : ZMod 3) ≠ 0 by decide),
    if_neg (show (2 : ZMod 3) ≠ 0 by decide)] at this
  have hz := (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger_isPrimitiveRoot
  have hgeom := hz.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hgeom
  have hv1 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have hv2 : ZMod.val (2 : ZMod 3) = 2 := rfl
  rw [hv1, hv2] at this
  have h3Q : ((3 : ℕ) : 𝓞 (CyclotomicField 3 ℚ)) ∈ Q := by
    have h3 : ((3 : ℕ) : 𝓞 ℚ) ∈ Q.comap (algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField 3 ℚ))) :=
      hQP ▸ h3P
    rw [Ideal.mem_comap, map_natCast] at h3
    exact h3
  apply hQ.ne_top
  rw [Ideal.eq_top_iff_one]
  have hsum := Q.add_mem this h3Q
  convert hsum using 1
  push_cast
  linear_combination -hgeom
