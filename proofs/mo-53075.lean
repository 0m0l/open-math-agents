import OMAStatements.S_mo_53075

open NumberField

instance cyc2 : @IsCyclotomicExtension {2} ℚ ℚ _ _ DivisionRing.toRatAlgebra := by
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨?_, ?_⟩
  · rintro n hn -
    rw [Set.mem_singleton_iff] at hn
    subst hn
    exact ⟨-1, IsPrimitiveRoot.neg_one 0 (by norm_num)⟩
  · rw [Algebra.eq_top_iff]
    intro x
    exact Subalgebra.algebraMap_mem _ x

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53075.main) := by
  intro h
  have h21 : (2:ZMod 3) ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero ((3:ℕ):ℚ) := ⟨by norm_num⟩
  let reduce : 𝓞 ℚ →+* ZMod 3 := (Int.castRingHom (ZMod 3)).comp Rat.ringOfIntegersEquiv.toRingHom
  have hred : Function.Surjective reduce := by
    intro y
    refine ⟨Rat.ringOfIntegersEquiv.symm y.val, ?_⟩
    simp [reduce]
  have hPprime : (RingHom.ker reduce).IsPrime := RingHom.ker_isPrime reduce
  have h3 : ((3 : ℕ) : 𝓞 ℚ) ∈ RingHom.ker reduce := by
    rw [RingHom.mem_ker, map_natCast]; rfl
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 (CyclotomicField 3 ℚ)) (RingHom.ker reduce) (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have : x = 0 := FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 (CyclotomicField 3 ℚ)) (by simpa using hx)
      simp [this])
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have := h 2 3 (by norm_num) Nat.prime_three (by norm_num) ℚ (CyclotomicField 3 ℚ)
    (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) hζ (RingHom.ker reduce) hPprime h3 Q hQ hQP
    (ZMod 3) reduce hred rfl (fun x => if x = 1 then 1 else -1) ?_ 0
  · have o : orderOf ((3 : ℕ) : ZMod 2) = 1 := by
      rw [orderOf_eq_one_iff]; rfl
    simp only [o] at this
    simp [OMA.S_mo_53075.digit] at this
    have hz := (hζ.toInteger_isPrimitiveRoot).geom_sum_eq_zero (by norm_num : 1 < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hz
    have e : (∑ x : ZMod 3, if x = 0 then (0 : 𝓞 (CyclotomicField 3 ℚ)) else hζ.toInteger ^ x.val) - 1 =
      -2 + (hζ.toInteger ^ 0 + hζ.toInteger ^ 1 + hζ.toInteger ^ 2) := by
      change (∑ x : Fin 3, _) - 1 = _
      rw [Fin.sum_univ_three]
      show (0 + hζ.toInteger ^ 1 + hζ.toInteger ^ 2) - 1 = _
      ring
    rw [e, hz, add_zero] at this
    have h3' : algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField 3 ℚ)) ((3 : ℕ) : 𝓞 ℚ) ∈ Q := by
      rw [← Ideal.mem_comap, hQP]; exact h3
    rw [map_natCast] at h3'
    have h1 : (1 : 𝓞 (CyclotomicField 3 ℚ)) ∈ Q := by
      have := Q.add_mem h3' this
      norm_num at this
      exact this
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)
  · intro x hx
    have o : orderOf ((3 : ℕ) : ZMod 2) = 1 := by
      rw [orderOf_eq_one_iff]; rfl
    rw [o]
    fin_cases x
    · exact absurd rfl hx
    · show (if (1:ZMod 3) = 1 then (1 : 𝓞 ℚ) else -1) ^ 2 = 1 ∧
        reduce (if (1:ZMod 3) = 1 then 1 else -1) = (1:ZMod 3) ^ ((3^1-1)/2)
      simp
    · show (if (2:ZMod 3) = 1 then (1 : 𝓞 ℚ) else -1) ^ 2 = 1 ∧
        reduce (if (2:ZMod 3) = 1 then 1 else -1) = (2:ZMod 3) ^ ((3^1-1)/2)
      rw [if_neg h21]
      refine ⟨by norm_num, ?_⟩
      rw [map_neg, map_one]
      rfl
