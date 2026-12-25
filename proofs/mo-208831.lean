import OMAStatements.S_mo_208831
import Mathlib

open OMA.S_mo_208831 TensorProduct MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_208831.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g n i k hig hkn h1 h2
    unfold isStable moduliDim at *
    have hgi : ((g - i : ℕ) : ℤ) = g - i := by omega
    have hnk : ((n - k : ℕ) : ℤ) = n - k := by omega
    simp only [Nat.cast_add, Nat.cast_one, hgi, hnk] at h1 h2 ⊢
    exact ⟨by omega, by omega⟩
  · intro g n hg
    unfold isStable moduliDim
    have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
    simp only [Nat.cast_add, Nat.cast_ofNat, hg1]
    exact ⟨by omega, by omega⟩
  · decide
  · intro K _ H1 H2 E T1 T2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dη sm hinj hsurj hex hT1 hT2
    have hten : Module.finrank K (T1 ⊗[K] T2) = 1 := by
      rw [Module.finrank_tensorProduct, hT1, hT2, mul_one]
    have hrn := LinearMap.finrank_range_add_finrank_ker sm
    have hker : Module.finrank K (LinearMap.ker sm) = Module.finrank K H1 + Module.finrank K H2 := by
      rw [← hex, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod]
    have hrange : Module.finrank K (LinearMap.range sm) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hten]
    refine ⟨hten, by omega, fun v => ?_⟩
    change v ∈ LinearMap.range dη ↔ v ∈ LinearMap.ker sm
    rw [hex]
  · intro K _
    have hmem : ∀ p : MvPolynomial (Fin 2) K,
        p ∈ nodeJacIdeal K ↔ MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) p = 0 := by
      intro p
      constructor
      · intro hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · rintro _ (rfl | rfl) <;> simp
        · simp
        · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
        · intro r a _ ha
          change MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) (r * a) = 0
          rw [map_mul, ha, mul_zero]
      · intro h0
        have hp : p = ∑ d ∈ p.support, MvPolynomial.monomial d (MvPolynomial.coeff d p) :=
          MvPolynomial.as_sum p
        rw [hp]
        refine Ideal.sum_mem _ fun d hd => ?_
        have hd_ne : d ≠ 0 := by
          intro h; subst h
          have hev : MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) p = MvPolynomial.coeff 0 p := by
            rw [MvPolynomial.eval_eq']
            rw [Finset.sum_eq_single 0]
            · simp
            · intro e he he0
              have hex : ∃ i : Fin 2, 0 < e i := by
                by_contra hall; push Not at hall
                exact he0 (by ext i; rw [Finsupp.zero_apply]; exact Nat.eq_zero_of_le_zero (hall i))
              obtain ⟨i, hi⟩ := hex
              have hprod : (∏ j : Fin 2, (0 : K) ^ e j) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (by omega))
              rw [hprod, mul_zero]
            · intro habs; rw [MvPolynomial.notMem_support_iff.mp habs]; simp
          rw [hev] at h0
          exact (MvPolynomial.mem_support_iff.mp hd) h0
        have hex : ∃ i : Fin 2, 0 < d i := by
          by_contra hall; push Not at hall
          exact hd_ne (by ext i; rw [Finsupp.zero_apply]; exact Nat.eq_zero_of_le_zero (hall i))
        obtain ⟨i, hi⟩ := hex
        have hsplit : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
          ext j; by_cases hji : j = i
          · subst j; simp; omega
          · simp [hji]
        rw [show MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            X i * MvPolynomial.monomial (d - Finsupp.single i 1) (MvPolynomial.coeff d p) by
          nth_rw 1 [hsplit]; rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]]
        fin_cases i
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    refine ⟨?_, ?_, hmem⟩
    · intro h1
      have := (hmem 1).mp h1
      simp at this
    · let ev : MvPolynomial (Fin 2) K →ₗ[K] K :=
        (MvPolynomial.aeval (fun _ : Fin 2 => (0 : K))).toLinearMap
      have hsurj : Function.Surjective ev := fun c => ⟨C c, by simp [ev]⟩
      have hker : LinearMap.ker ev = Submodule.restrictScalars K (nodeJacIdeal K) := by
        ext p
        change MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) p = 0 ↔ p ∈ nodeJacIdeal K
        exact (hmem p).symm
      let e : (MvPolynomial (Fin 2) K ⧸ nodeJacIdeal K) ≃ₗ[K] K :=
        (Submodule.quotEquivOfEq (Submodule.restrictScalars K (nodeJacIdeal K)) (LinearMap.ker ev) hker.symm).trans
          (ev.quotKerEquivOfSurjective hsurj)
      rw [e.finrank_eq, Module.finrank_self]
  · intro K _; exact ⟨by rw [Module.finrank_tensorProduct, Module.finrank_self, mul_one], by decide⟩
