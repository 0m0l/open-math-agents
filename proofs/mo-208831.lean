import OMAStatements.S_mo_208831
import Mathlib

open TensorProduct MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_208831.main := by
  unfold OMA.S_mo_208831.isStable OMA.S_mo_208831.moduliDim OMA.S_mo_208831.nodeJacIdeal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g n i k hi hk h1 h2
    push_cast [Nat.cast_sub hi, Nat.cast_sub hk] at h1 h2 ⊢
    omega
  · intro g n hg
    push_cast [Nat.cast_sub hg]
    omega
  · norm_num
  · intro K _ H1 H2 E T1 T2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dη sm hinj hsur hex h1 h2
    have ht : Module.finrank K (T1 ⊗[K] T2) = 1 := by
      rw [Module.finrank_tensorProduct, h1, h2]
    refine ⟨ht, ?_, ?_⟩
    · have a := LinearMap.finrank_range_add_finrank_ker sm
      rw [LinearMap.range_eq_top.2 hsur, finrank_top, ht, ← hex,
        LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at a
      omega
    · intro v
      rw [← LinearMap.mem_ker, ← hex, LinearMap.mem_range]
  · intro K _
    have key : ∀ p : MvPolynomial (Fin 2) K, p ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) ↔ MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) p = 0 := by
      intro p
      have hs : ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) = X '' Set.univ := by
        rw [Set.image_univ]
        ext q
        simp [Fin.exists_fin_two, eq_comm]
      rw [hs, MvPolynomial.mem_ideal_span_X_image]
      have : MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) p = coeff 0 p := by
        rw [show (fun _ : Fin 2 => (0 : K)) = 0 from rfl, MvPolynomial.eval_zero, constantCoeff_eq]
      rw [this]
      constructor
      · intro h
        by_contra hc
        obtain ⟨i, _, hi⟩ := h 0 (mem_support_iff.2 hc)
        exact hi rfl
      · intro h m hm
        have : m ≠ 0 := by
          rintro rfl
          exact (mem_support_iff.1 hm) h
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 this
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
    refine ⟨?_, ?_, key⟩
    · rw [key]; simp
    · let f : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval (fun _ => (0 : K))
      have hf : Function.Surjective f := fun a => ⟨C a, by simp [f]⟩
      have hI : Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) = RingHom.ker f := by
        ext p
        rw [key, RingHom.mem_ker]
        simp [f, MvPolynomial.aeval_def, MvPolynomial.eval]
      rw [hI]
      have e := Ideal.quotientKerAlgEquivOfSurjective hf
      rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]
  · intro K _
    refine ⟨?_, by simp [Fintype.card_perm]⟩
    rw [(TensorProduct.lid K K).finrank_eq, Module.finrank_self]
