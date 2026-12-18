import OMAStatements.S_mo_90518
import Mathlib

namespace X90518
open OMA.S_mo_90518 MvPolynomial

variable (k : Type*) [Field k]

noncomputable def gv : Fin 5 → MvPolynomial (Fin 2) k := fun i =>
  if h : i = 2 then 0 else quarticParam k (X ⟨i, h⟩)

noncomputable def phi' : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 2) k := aeval (gv k)

noncomputable def sig : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial QuarticVariable k :=
  aeval fun i => if h : i = 2 then 0 else X ⟨i, h⟩

theorem phi'_rename (x : MvPolynomial QuarticVariable k) :
    phi' k (rename (Subtype.val : QuarticVariable → Fin 5) x) = quarticParam k x := by
  have : (phi' k).comp (rename (Subtype.val : QuarticVariable → Fin 5)) = quarticParam k := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X, phi', aeval_X, gv, dif_neg i.2]
  exact DFunLike.congr_fun this x

theorem phi_sig (p : MvPolynomial (Fin 5) k) : quarticParam k (sig k p) = phi' k p := by
  have : (quarticParam k).comp (sig k) = phi' k := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, sig, phi', aeval_X, gv]
    split_ifs <;> simp
  exact DFunLike.congr_fun this p

theorem sub_mem (p : MvPolynomial (Fin 5) k) :
    p - rename (Subtype.val : QuarticVariable → Fin 5) (sig k p) ∈ hyperplaneIdeal k := by
  set τ := (rename (Subtype.val : QuarticVariable → Fin 5)).comp (sig k) with hτ
  have hτX : ∀ i, X i - τ (X i) ∈ hyperplaneIdeal k := by
    intro i
    simp only [τ, AlgHom.comp_apply, sig, aeval_X]
    by_cases h : i = 2
    · subst h
      rw [dif_pos rfl, map_zero, sub_zero]
      exact Ideal.subset_span (Set.mem_singleton _)
    · simp only [dif_neg h, rename_X, sub_self]
      exact Ideal.zero_mem _
  change p - τ p ∈ hyperplaneIdeal k
  induction p using MvPolynomial.induction_on with
  | C a => simp [τ]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, show p * X i - τ p * τ (X i) = (p - τ p) * X i + τ p * (X i - τ (X i)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hτX i))

theorem ker_eq (p : MvPolynomial (Fin 5) k) :
    p ∈ quarticRelations k ⊔ hyperplaneIdeal k ↔ phi' k p = 0 := by
  constructor
  · intro hp
    have hle : quarticRelations k ⊔ hyperplaneIdeal k ≤ RingHom.ker (phi' k).toRingHom := by
      apply sup_le
      · unfold quarticRelations
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [RingHom.mem_ker] at hx
        simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        rw [phi'_rename]
        exact hx
      · unfold hyperplaneIdeal
        rw [Ideal.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simp [phi', gv]
    exact hle hp
  · intro hp
    have h1 : rename (Subtype.val : QuarticVariable → Fin 5) (sig k p) ∈ quarticRelations k := by
      unfold quarticRelations
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      change quarticParam k (sig k p) = 0
      rw [phi_sig, hp]
    have : p = rename (Subtype.val : QuarticVariable → Fin 5) (sig k p) +
        (p - rename (Subtype.val : QuarticVariable → Fin 5) (sig k p)) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right (sub_mem k p))

end X90518

open OMA.S_mo_90518 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_90518.main := by
  intro k _ p
  constructor
  · rintro ⟨n, hn⟩
    have hq : (X 0 : MvPolynomial (Fin 5) k) ^ n ∈ irrelevantIdeal k ^ n :=
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) n
    have h1 := hn _ hq
    have hle : definingIdeal k ≤ quarticRelations k ⊔ hyperplaneIdeal k :=
      sup_le_sup_left (Ideal.mul_le.mpr (fun a ha b _ => Ideal.mul_mem_right _ _ ha)) _
    have h2 := (X90518.ker_eq k _).mp (hle h1)
    rw [map_mul, map_pow] at h2
    rw [X90518.ker_eq]
    have hX : X90518.phi' k (X 0) ≠ 0 := by
      simp only [X90518.phi', aeval_X, X90518.gv]
      rw [dif_neg (by decide)]
      simp [quarticParam]
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hX)
  · intro hp
    refine ⟨1, fun q hq => ?_⟩
    rw [pow_one] at hq
    obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
    rw [mul_add]
    apply Ideal.add_mem
    · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hj)
    · apply Ideal.mem_sup_right
      rw [mul_comm q y]
      exact Ideal.mul_mem_mul hy hq
