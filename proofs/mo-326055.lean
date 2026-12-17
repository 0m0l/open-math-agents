import OMAStatements.S_mo_326055
import Mathlib

namespace OMA_Proof_326055

open MvPolynomial

noncomputable def φ : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] MvPolynomial (Fin 0) ℤ :=
  aeval (fun _ : Fin 3 => (0 : MvPolynomial (Fin 0) ℤ))

noncomputable def f : Fin 3 → MvPolynomial (Fin 3) ℤ :=
  ![X 0 * (1 - X 2), X 1 * (1 - X 2), X 2]

lemma φ_eq_C (g : MvPolynomial (Fin 3) ℤ) : φ g = C (constantCoeff g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [φ]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [φ, map_mul]

lemma φ_surjective : Function.Surjective φ := by
  intro q
  refine ⟨C (constantCoeff q), ?_⟩
  rw [φ_eq_C, constantCoeff_C]
  ext d
  have hd : d = 0 := Subsingleton.elim d 0
  subst hd
  rw [coeff_zero_C, constantCoeff_eq]

lemma f_mem_span (i : Fin 3) :
    f i ∈ Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ)) := by
  fin_cases i
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)
  · exact Ideal.subset_span ⟨2, rfl⟩

lemma X_mem_span_f (i : Fin 3) : X i ∈ Ideal.span (Set.range f) := by
  have h0 : f 0 ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨0, rfl⟩
  have h1 : f 1 ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨1, rfl⟩
  have h2 : f 2 ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨2, rfl⟩
  fin_cases i
  · dsimp
    have heq : (X 0 : MvPolynomial (Fin 3) ℤ) = f 0 + X 0 * f 2 := by
      simp [f]; ring
    rw [heq]
    exact Ideal.add_mem _ h0 (Ideal.mul_mem_left _ _ h2)
  · dsimp
    have heq : (X 1 : MvPolynomial (Fin 3) ℤ) = f 1 + X 1 * f 2 := by
      simp [f]; ring
    rw [heq]
    exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ h2)
  · exact h2

lemma sub_C_mem_span_f (g : MvPolynomial (Fin 3) ℤ) :
    g - C (constantCoeff g) ∈ Ideal.span (Set.range f) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have heq : p + q - C (constantCoeff (p + q)) =
        (p - C (constantCoeff p)) + (q - C (constantCoeff q)) := by
      simp [map_add]; ring
    rw [heq]
    exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    simp only [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ p (X_mem_span_f i)

lemma span_f_eq_ker : Ideal.span (Set.range f) = RingHom.ker φ := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change φ (f i) = 0
    fin_cases i <;> simp [φ, f, map_mul, map_sub]
  · intro g hg
    change φ g = 0 at hg
    rw [φ_eq_C] at hg
    have hc : constantCoeff g = 0 := C_injective (Fin 0) ℤ (by simpa using hg)
    have hmem := sub_C_mem_span_f g
    simpa [hc] using hmem

open scoped Pointwise in
lemma not_isRegular : ¬ RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℤ) (List.ofFn f) := by
  intro hreg
  have hw : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 3) ℤ) [f 0, f 1, f 2] := by
    simpa [List.ofFn_succ] using hreg.1
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hw
  have hw2 := hw.2
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hw2
  have hsmul : IsSMulRegular (QuotSMulTop (f 0) (MvPolynomial (Fin 3) ℤ)) (f 1) := hw2.1
  let q0 : QuotSMulTop (f 0) (MvPolynomial (Fin 3) ℤ) := Submodule.Quotient.mk (X 0)
  have hmul : f 1 • q0 = f 1 • (0 : QuotSMulTop (f 0) (MvPolynomial (Fin 3) ℤ)) := by
    rw [smul_zero]
    change Submodule.Quotient.mk (f 1 • (X 0 : MvPolynomial (Fin 3) ℤ)) =
      (0 : QuotSMulTop (f 0) (MvPolynomial (Fin 3) ℤ))
    rw [Submodule.Quotient.mk_eq_zero]
    have heq : f 1 • (X 0 : MvPolynomial (Fin 3) ℤ) = f 0 • (X 1 : MvPolynomial (Fin 3) ℤ) := by
      simp [f, smul_eq_mul]; ring
    rw [heq]
    exact Submodule.smul_mem_pointwise_smul (X 1) (f 0) ⊤ Submodule.mem_top
  have hzero : q0 = 0 := hsmul hmul
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hzero
  obtain ⟨q, -, hq⟩ := hzero
  have hev := congrArg (MvPolynomial.eval (![1, 0, 1] : Fin 3 → ℤ)) hq
  simp [f, smul_eq_mul, map_mul, map_sub] at hev

end OMA_Proof_326055

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326055.main) := by
  intro H
  exact OMA_Proof_326055.not_isRegular
    (H ℤ 3 0 OMA_Proof_326055.φ OMA_Proof_326055.φ_surjective OMA_Proof_326055.f
      OMA_Proof_326055.f_mem_span OMA_Proof_326055.span_f_eq_ker)
