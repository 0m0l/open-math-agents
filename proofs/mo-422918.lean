import OMAStatements.S_mo_422918
import Mathlib.Tactic

open OMA.S_mo_422918 MvPolynomial

lemma W42_422918_val_pencil {K : Type} [Field K] (A B : Binary K) (u v Y Z : K) :
    (A.pencil B u v).val Y Z = u * A.val Y Z + v * B.val Y Z := by
  simp only [Binary.pencil, Binary.val]
  ring

lemma W42_422918_root {K : Type} [Field K] [IsAlgClosed K] (a b c : K) (ha : a ≠ 0) :
    ∃ r : K, a * r ^ 2 + b * r + c = 0 := by
  have hdeg : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).degree ≠ 0 := by
    rw [Polynomial.degree_quadratic ha]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨r, ?_⟩
  simpa [Polynomial.IsRoot] using hr

lemma W42_422918_hasZero {K : Type} [Field K] [IsAlgClosed K] (q : Binary K) :
    ∃ Y Z : K, (Y ≠ 0 ∨ Z ≠ 0) ∧ q.val Y Z = 0 := by
  by_cases ha : q.a = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp [Binary.val, ha]
  · obtain ⟨r, hr⟩ := W42_422918_root q.a q.b q.c ha
    refine ⟨r, 1, Or.inr one_ne_zero, ?_⟩
    simp only [Binary.val]
    linear_combination hr

lemma W42_422918_factor {K : Type} [Field K] [IsAlgClosed K] (q : Binary K)
    (hq : q.a ≠ 0 ∨ q.b ≠ 0 ∨ q.c ≠ 0) :
    ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) ∧
      ∀ Y Z, q.val Y Z = (a * Y + b * Z) * (c * Y + d * Z) := by
  by_cases ha : q.a = 0
  · have hbc : q.b ≠ 0 ∨ q.c ≠ 0 := by
      rcases hq with h | h
      · exact absurd ha h
      · exact h
    refine ⟨0, 1, q.b, q.c, Or.inr one_ne_zero, hbc, fun Y Z => ?_⟩
    simp only [Binary.val, ha]
    ring
  · obtain ⟨r, hr⟩ := W42_422918_root q.a q.b q.c ha
    refine ⟨1, -r, q.a, q.b + q.a * r, Or.inl one_ne_zero, Or.inl ha, fun Y Z => ?_⟩
    simp only [Binary.val]
    linear_combination Z ^ 2 * hr

lemma W42_422918_disc {K : Type} [Field K] (q : Binary K) (h : Repeated q) :
    q.b ^ 2 - 4 * q.a * q.c = 0 := by
  obtain ⟨a, b, c, d, -, -, hval, had⟩ := h
  have h1 := hval 1 0
  have h2 := hval 0 1
  have h3 := hval 1 1
  simp only [Binary.val] at h1 h2 h3
  have ea : q.a = a * c := by linear_combination h1
  have ec : q.c = b * d := by linear_combination h2
  have eb : q.b = a * d + b * c := by linear_combination h3 - h1 - h2
  rw [ea, eb, ec]
  linear_combination (a * d - b * c) * had

theorem OMA.solution : type_of% @OMA.S_mo_422918.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ A B swapLine swapDir H J z d Y Z s t
    simp only [singular, Fin.forall_fin_succ, Fin.forall_fin_one]
    cases swapLine <;> cases swapDir <;>
      simp [Y, Z, s, t, conicChart, binaryChart, Binary.val, Binary.pencil,
        MvPolynomial.pderiv_X, Pi.single_apply] <;>
      constructor <;> intro h <;> linear_combination h
  · intro K _ _ A B hAB
    refine ⟨?_, ?_, ?_⟩
    · intro Y Z hYZ
      refine ⟨B.val Y Z, -A.val Y Z, ?_, ?_⟩
      · rcases hAB Y Z hYZ with h | h
        · exact Or.inr (neg_ne_zero.mpr h)
        · exact Or.inl h
      · intro u v
        rw [W42_422918_val_pencil]
        constructor <;> intro h <;> linear_combination -h
    · intro s t hst
      apply W42_422918_factor
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      have hzero : ∀ Y Z, s * A.val Y Z + t * B.val Y Z = 0 := by
        intro Y Z
        rw [← W42_422918_val_pencil]
        simp only [Binary.val, h1, h2, h3]
        ring
      rcases hst with hs | ht
      · obtain ⟨Y, Z, hYZ, hB⟩ := W42_422918_hasZero B
        have hA : A.val Y Z = 0 := by
          have := hzero Y Z
          rw [hB, mul_zero, add_zero] at this
          exact (mul_eq_zero.mp this).resolve_left hs
        rcases hAB Y Z hYZ with h | h
        · exact h hA
        · exact h hB
      · obtain ⟨Y, Z, hYZ, hA⟩ := W42_422918_hasZero A
        have hB : B.val Y Z = 0 := by
          have := hzero Y Z
          rw [hA, mul_zero, zero_add] at this
          exact (mul_eq_zero.mp this).resolve_left ht
        rcases hAB Y Z hYZ with h | h
        · exact h hA
        · exact h hB
    · intro h2
      set c0 := A.b ^ 2 - 4 * A.a * A.c with hc0
      set c1 := 2 * A.b * B.b - 4 * A.a * B.c - 4 * A.c * B.a with hc1
      set c2 := B.b ^ 2 - 4 * B.a * B.c with hc2
      have hnot : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
        rintro ⟨e0, e1, e2⟩
        by_cases haa : A.a = 0
        · have hb : A.b = 0 := by
            have : A.b ^ 2 = 0 := by rw [hc0, haa] at e0; linear_combination e0
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
          have h4 : (4 : K) ≠ 0 := by
            have : (4 : K) = 2 * 2 := by norm_num
            rw [this]
            exact mul_ne_zero h2 h2
          have hcb : A.c * B.a = 0 := by
            rw [hc1, haa, hb] at e1
            have : (4 : K) * (A.c * B.a) = 0 := by linear_combination -e1
            exact (mul_eq_zero.mp this).resolve_left h4
          rcases mul_eq_zero.mp hcb with hc | hba
          · obtain ⟨Y, Z, hYZ, hB⟩ := W42_422918_hasZero B
            rcases hAB Y Z hYZ with h | h
            · exact h (by simp [Binary.val, haa, hb, hc])
            · exact h hB
          · rcases hAB 1 0 (Or.inl one_ne_zero) with h | h
            · exact h (by simp [Binary.val, haa])
            · exact h (by simp [Binary.val, hba])
        · have hZ : (2 * A.a) ≠ 0 := mul_ne_zero h2 haa
          rcases hAB (-A.b) (2 * A.a) (Or.inr hZ) with h | h
          · apply h
            simp only [Binary.val]
            linear_combination (-A.a) * e0
          · apply h
            simp only [Binary.val]
            linear_combination B.a * e0 - A.a * e1
      have hpoly : (Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X +
          Polynomial.C c0) ≠ 0 := by
        intro hp
        apply hnot
        have k0 := congrArg (fun p => Polynomial.coeff p 0) hp
        have k1 := congrArg (fun p => Polynomial.coeff p 1) hp
        have k2 := congrArg (fun p => Polynomial.coeff p 2) hp
        simp at k0 k1 k2
        exact ⟨k0, k1, k2⟩
      have hfin := Polynomial.finite_setOf_isRoot hpoly
      apply ((hfin.image some).insert none).subset
      intro p hp
      rcases p with _ | e
      · exact Set.mem_insert _ _
      · right
        refine ⟨e, ?_, rfl⟩
        have hd := W42_422918_disc _ hp
        simp only [Binary.pencil] at hd
        simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hc0, hc1, hc2]
        linear_combination hd
  · intro K _ p
    refine ⟨?_, ?_⟩
    · rintro ⟨-, h⟩
      have := h 2
      simp [affineChart, MvPolynomial.pderiv_X, Pi.single_apply] at this
    · simp only [singular, Fin.forall_fin_succ]
      simp [affineChart, MvPolynomial.pderiv_X]
      constructor
      · rintro ⟨h0, -, h3, h2⟩
        refine ⟨?_, h2, h3⟩
        rw [h2, h3, mul_zero, sub_zero] at h0
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      · rintro ⟨h0, h2, h3⟩
        simp [h0, h2, h3]
  · intro R _ x u v A B h
    refine ⟨fun hB => ?_, fun hA => ?_⟩
    · obtain ⟨w, hw⟩ := hB.exists_left_inv
      apply le_antisymm
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
        rw [SetLike.mem_coe, Ideal.mem_span_pair]
        exact ⟨-w * A, -w, by linear_combination (-w) * h + v * hw⟩
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
        rw [SetLike.mem_coe, Ideal.mem_span_pair]
        exact ⟨-A, -B, by linear_combination -h⟩
    · obtain ⟨w, hw⟩ := hA.exists_left_inv
      apply le_antisymm
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨?_, Ideal.subset_span (Set.mem_insert _ _)⟩
        rw [SetLike.mem_coe, Ideal.mem_span_pair]
        exact ⟨-w * B, -w, by linear_combination (-w) * h + u * hw⟩
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨Ideal.subset_span (Set.mem_insert_of_mem _ rfl), ?_⟩
        rw [SetLike.mem_coe, Ideal.mem_span_pair]
        exact ⟨-A, -B, by linear_combination -h⟩
