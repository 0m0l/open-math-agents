import OMAStatements.S_mo_326055
import Mathlib

namespace OMA.P_mo_326055

open MvPolynomial

/-- the polynomial ring in three variables over the integers -/
abbrev A := MvPolynomial (Fin 3) ℤ

/-- evaluation at the origin, with values in the polynomial ring in no variables -/
noncomputable def ev : A →ₐ[ℤ] MvPolynomial (Fin 0) ℤ :=
  aeval (fun _ : Fin 3 => (0 : MvPolynomial (Fin 0) ℤ))

/-- the generators `x0 (1 + x2), x1 (1 + x2), x2` of the kernel `(x0, x1, x2)` -/
noncomputable def g : Fin 3 → A :=
  ![X 0 * (1 + X 2), X 1 * (1 + X 2), X 2]

lemma ev_apply (q : A) : ev q = C (constantCoeff q) := by
  unfold ev
  rw [aeval_zero']
  rfl

lemma ev_surj : Function.Surjective ev := by
  intro q
  refine ⟨C (constantCoeff q), ?_⟩
  rw [ev_apply, constantCoeff_C]
  exact (eq_C_of_isEmpty q).symm

lemma g_mem (i : Fin 3) : g i ∈ Ideal.span (Set.range (X : Fin 3 → A)) := by
  fin_cases i
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)
  · exact Ideal.subset_span ⟨2, rfl⟩

lemma ker_le : RingHom.ker ev ≤ Ideal.span (Set.range (X : Fin 3 → A)) := by
  intro q hq
  rw [RingHom.mem_ker, ev_apply] at hq
  have h0 : constantCoeff q = 0 := by
    have := congrArg constantCoeff hq
    simpa using this
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  by_contra hcon
  push_neg at hcon
  have hm0 : m = 0 := by
    ext i
    simpa using hcon i (Set.mem_univ i)
  rw [mem_support_iff, hm0] at hm
  exact hm h0

lemma X_mem (i : Fin 3) : (X i : A) ∈ Ideal.span (Set.range g) := by
  have h0 : g 0 ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨0, rfl⟩
  have h1 : g 1 ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨1, rfl⟩
  have h2 : g 2 ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨2, rfl⟩
  fin_cases i
  · have e : (X 0 : A) = g 0 - X 0 * g 2 := by
      simp [g]
      ring
    show (X 0 : A) ∈ _
    rw [e]
    exact Ideal.sub_mem _ h0 (Ideal.mul_mem_left _ _ h2)
  · have e : (X 1 : A) = g 1 - X 1 * g 2 := by
      simp [g]
      ring
    show (X 1 : A) ∈ _
    rw [e]
    exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ h2)
  · exact h2

lemma span_eq : Ideal.span (Set.range g) = RingHom.ker ev := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ev_apply]
    fin_cases i <;> simp [g]
  · refine ker_le.trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact X_mem i

lemma list_eq : List.ofFn g = [X 0 * (1 + X 2), X 1 * (1 + X 2), X 2] := by
  simp [g, List.ofFn_succ]

lemma not_reg : ¬ RingTheory.Sequence.IsRegular A (List.ofFn g) := by
  rw [list_eq, RingTheory.Sequence.isRegular_cons_iff, RingTheory.Sequence.isRegular_cons_iff]
  rintro ⟨-, h, -⟩
  have h1 : (X 1 * (1 + X 2) : A) • (Submodule.Quotient.mk (X 0) :
      QuotSMulTop (X 0 * (1 + X 2) : A) A) = (X 1 * (1 + X 2) : A) • 0 := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨X 1, Submodule.mem_top, ?_⟩
    simp only [smul_eq_mul]
    ring
  have h2 := h h1
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h2
  obtain ⟨b, -, hb⟩ := h2
  have h3 := congrArg (eval (fun _ : Fin 3 => (-1 : ℤ))) hb
  simp at h3

end OMA.P_mo_326055

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326055.main) := by
  intro h
  exact OMA.P_mo_326055.not_reg
    (h ℤ 3 0 OMA.P_mo_326055.ev OMA.P_mo_326055.ev_surj OMA.P_mo_326055.g
      OMA.P_mo_326055.g_mem OMA.P_mo_326055.span_eq)
