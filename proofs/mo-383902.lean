import OMAStatements.S_mo_383902
import Mathlib

namespace OMA_H_S

lemma sup_pow {R : Type} [CommRing R] (I J : Ideal R) (h : I ⊔ J = ⊤) (n : ℕ) : I ^ n ⊔ J = ⊤ :=
  Ideal.pow_sup_eq_top h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_383902.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ I f h n
    exact OMA_H_S.sup_pow I _ h n
  · intro R _ I f h n
    have h' := OMA_H_S.sup_pow I _ h n
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at h'
    obtain ⟨y, hy, z, hz, hyz⟩ := h'
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz
    apply IsUnit.of_mul_eq_one_right (Ideal.Quotient.mk (I ^ n) c)
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (I ^ n)), Ideal.Quotient.eq]
    have : c * f - 1 = -y := by rw [hc, ← hyz]; ring
    rw [this]
    exact neg_mem hy
  · intro R _ I J h n
    have h' := OMA_H_S.sup_pow I J h n
    have hc : IsCoprime (I ^ n) J := Ideal.isCoprime_iff_sup_eq.mpr h'
    refine ⟨h', Ideal.inf_eq_mul_of_isCoprime hc, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [Ideal.Quotient.factor_mk, Prod.mk.injEq, Ideal.Quotient.eq] at hxy
      rw [Ideal.Quotient.eq]
      exact ⟨hxy.1, hxy.2⟩
    · rintro ⟨a, b⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at h'
      obtain ⟨u, hu, v, hv, huv⟩ := h'
      refine ⟨Ideal.Quotient.mk _ (a * v + b * u), ?_⟩
      simp only [Ideal.Quotient.factor_mk, Prod.mk.injEq, Ideal.Quotient.eq]
      constructor
      · have : a * v + b * u - a = (b - a) * u := by
          have : v = 1 - u := by rw [← huv]; ring
          rw [this]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hu
      · have : a * v + b * u - b = (a - b) * v := by
          have : u = 1 - v := by rw [← huv]; ring
          rw [this]; ring
        rw [this]; exact Ideal.mul_mem_left _ _ hv
  · intro R _ a n
    refine ⟨Ideal.quotientEquiv _ _ (Polynomial.algEquivAevalXAddC (-a)).toRingEquiv ?_⟩
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    simp [sub_eq_add_neg]
