import OMAStatements.S_mo_393769

namespace OMA.S_mo_393769

open scoped BigOperators

variable {ι K : Type*} [Fintype ι] [Field K]

private theorem coeffAt_monomial (k : ℤ) (n : ℕ) (c : K) :
    coeffAt (Polynomial.monomial n c) k = if k = (n : ℤ) then c else 0 := by
  by_cases heq : k = (n : ℤ)
  · subst k
    simp [coeffAt]
  · by_cases hk : 0 ≤ k
    · have hne : n ≠ k.toNat := by omega
      simp [coeffAt, hk, heq, Polynomial.coeff_monomial, hne]
    · simp [coeffAt, hk, heq]

theorem chart_coefficients_iff (d : ι → ℤ) (m : ℕ) (x : K)
    (c : FiberExponent ι m → K) :
    c ∈ chartCoefficients d m x ↔ ∀ a, weight d a.val < 0 → c a = 0 := by
  constructor
  · rintro ⟨left, right, hglue, heval⟩ a ha
    have hzero : left a = 0 := by
      ext n
      have hnegative : ¬ 0 ≤ weight d a.val - (n : ℤ) := by omega
      have hright : coeffAt (right a) (weight d a.val - (n : ℤ)) = 0 := if_neg hnegative
      have hcoeff := hglue a (n : ℤ)
      rw [hright] at hcoeff
      simpa [coeffAt] using hcoeff
    rw [← heval a, hzero, Polynomial.eval_zero]
  · intro hc
    refine ⟨fun a => Polynomial.monomial 0 (c a),
      fun a => Polynomial.monomial (weight d a.val).toNat (c a), ?_, ?_⟩
    · intro a n
      rw [coeffAt_monomial, coeffAt_monomial]
      by_cases hw : 0 ≤ weight d a.val
      · have hcast := Int.toNat_of_nonneg hw
        have hiff : weight d a.val - n = ((weight d a.val).toNat : ℤ) ↔
            n = ((0 : ℕ) : ℤ) := by
          rw [hcast]
          omega
        simp only [hiff]
      · simp [hc a (lt_of_not_ge hw)]
    · intro a
      simp

theorem chart_base_ideal (d : ι → ℤ) (m : ℕ) (x : K) :
    Ideal.span (chartSectionGenerators d m x) =
      Ideal.span (weightGenerators d m : Set (MvPolynomial ι K)) := by
  classical
  apply le_antisymm <;> rw [Ideal.span_le]
  · rintro f ⟨c, hc, rfl⟩
    have hzero := (chart_coefficients_iff d m x c).mp hc
    unfold Finsupp.sum
    apply Ideal.sum_mem
    intro a ha
    have hw : 0 ≤ weight d a.val :=
      le_of_not_gt fun h => (Finsupp.mem_support_iff.mp ha) (hzero a h)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a.val, a.property, hw, rfl⟩)
  · rintro f ⟨a, ha, hw, rfl⟩
    let b : FiberExponent ι m := ⟨a, ha⟩
    apply Ideal.subset_span
    refine ⟨Finsupp.single b 1, ?_, ?_⟩
    · apply (chart_coefficients_iff d m x _).mpr
      intro e he
      have hne : b ≠ e := by
        rintro rfl
        exact (not_lt_of_ge hw) he
      simp [Ne.symm hne]
    · simp [Finsupp.sum_single_index, b]

private theorem specialize_at_nonzero (d : ι → ℤ) (m : ℕ) (p q : K)
    (hbase : p ≠ 0 ∨ q ≠ 0) (a : ι → ℕ) (ha : (∑ i, a i) = m)
    (hw : 0 ≤ weight d a) :
    ∃ s t, sectionIndex d m a s t ∧ p ^ s * q ^ t ≠ 0 := by
  have hcast : ((weight d a).toNat : ℤ) = weight d a := Int.toNat_of_nonneg hw
  rcases hbase with hp | hq
  · refine ⟨(weight d a).toNat, 0, ⟨ha, ?_⟩, ?_⟩
    · simpa using hcast
    · simpa using pow_ne_zero (weight d a).toNat hp
  · refine ⟨0, (weight d a).toNat, ⟨ha, ?_⟩, ?_⟩
    · simpa using hcast
    · simpa using pow_ne_zero (weight d a).toNat hq

theorem fiber_base_ideal (d : ι → ℤ) (m : ℕ) (p q : K) (hbase : p ≠ 0 ∨ q ≠ 0) :
    Ideal.span (fiberSectionGenerators d m p q) =
      Ideal.span (weightGenerators d m : Set (MvPolynomial ι K)) := by
  apply le_antisymm <;> rw [Ideal.span_le]
  · rintro f ⟨a, s, t, ⟨ha, hst⟩, rfl⟩
    have hw : 0 ≤ weight d a := by rw [← hst]; positivity
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, ha, hw, rfl⟩)
  · rintro f ⟨a, ha, hw, rfl⟩
    obtain ⟨s, t, hst, hscalar⟩ := specialize_at_nonzero d m p q hbase a ha hw
    have hgen : sectionAt p q a s t ∈ Ideal.span (fiberSectionGenerators d m p q) :=
      Ideal.subset_span ⟨a, s, t, hst, rfl⟩
    have hmul := Ideal.mul_mem_left _ (MvPolynomial.C ((p ^ s * q ^ t)⁻¹)) hgen
    rwa [sectionAt, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hscalar, map_one, one_mul] at hmul

theorem base_locus_iff (d : ι → ℤ) {m : ℕ} (hm : 0 < m) (p q : K)
    (hbase : p ≠ 0 ∨ q ≠ 0) (z : ι → K) :
    inBaseLocus d m p q z ↔ ∀ i, 0 ≤ d i → z i = 0 := by
  classical
  constructor
  · intro h i hi
    let a : ι → ℕ := fun j => if j = i then m else 0
    have ha : (∑ j, a j) = m := by simp [a]
    have hw : 0 ≤ weight d a := by
      have heq : weight d a = d i * (m : ℤ) := by
        simp [weight, a, mul_ite]
      rw [heq]
      positivity
    obtain ⟨s, t, hst, hscalar⟩ := specialize_at_nonzero d m p q hbase a ha hw
    have heval := h (sectionAt p q a s t) ⟨a, s, t, hst, rfl⟩
    have hz : (p ^ s * q ^ t) * z i ^ m = 0 := by
      simpa [sectionAt, fiberMonomial, a, pow_ite] using heval
    by_contra hzi
    exact (mul_ne_zero hscalar (pow_ne_zero m hzi)) hz
  · intro hz f hf
    rcases hf with ⟨a, s, t, ⟨ha, hweight⟩, rfl⟩
    have hex : ∃ i, a i ≠ 0 ∧ 0 ≤ d i := by
      by_contra h
      push Not at h
      have hterm : ∀ i, d i * (a i : ℤ) ≤ 0 := by
        intro i
        by_cases hi : a i = 0
        · simp [hi]
        · have hdi := le_of_lt (h i hi)
          exact mul_nonpos_of_nonpos_of_nonneg hdi (by positivity)
      have hpos : ∃ i, a i ≠ 0 := by
        by_contra hn
        push Not at hn
        apply hm.ne
        simpa [hn] using ha
      obtain ⟨j, hj⟩ := hpos
      have hjneg : d j * (a j : ℤ) < 0 :=
        mul_neg_of_neg_of_pos (h j hj) (by exact_mod_cast Nat.pos_of_ne_zero hj)
      have hsum : (∑ i, d i * (a i : ℤ)) < 0 := by
        calc
          ∑ i, d i * (a i : ℤ) < ∑ _i : ι, (0 : ℤ) :=
            Finset.sum_lt_sum (fun i _ => hterm i) ⟨j, Finset.mem_univ j, hjneg⟩
          _ = 0 := by simp
      have hnonneg : 0 ≤ weight d a := by rw [← hweight]; positivity
      exact (not_lt_of_ge hnonneg) hsum
    obtain ⟨i, hi, hdi⟩ := hex
    have hprod : (∏ j, z j ^ a j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz i hdi, hi])
    simp [sectionAt, fiberMonomial, hprod]

theorem example_base_locus (p q : K) (hbase : p ≠ 0 ∨ q ≠ 0) (z : Fin 4 → K) :
    inBaseLocus exampleDegree 4 p q z ↔ z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 := by
  rw [base_locus_iff exampleDegree (by decide) p q hbase z]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide)⟩
  · rintro ⟨h0, h1, h3⟩ i hi
    fin_cases i
    · exact h0
    · exact h1
    · exact False.elim ((by decide : ¬ 0 ≤ exampleDegree 2) hi)
    · exact h3

end OMA.S_mo_393769

open OMA.S_mo_393769

theorem OMA.solution : type_of% @OMA.S_mo_393769.main :=
  ⟨chart_coefficients_iff, chart_base_ideal, fiber_base_ideal,
    fun d _ hm => base_locus_iff d hm, example_base_locus⟩
