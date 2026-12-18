import OMAReductions.R_Green75_green_75_variants_pinchasi_R1
import Mathlib

open Green75 Finset

theorem OMA.solution : OMA.R_Green75_green_75_variants_pinchasi_R1.H1 := fun X => by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((X ×ˢ X).image fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2))
  have hx : ∀ p q x : ℝ × ℝ, cross (p.1 + c * p.2, p.2) (q.1 + c * q.2, q.2) (x.1 + c * x.2, x.2) = cross p q x := fun _ _ _ => by simp only [cross]; ring
  have I : Function.Injective fun x : ℝ × ℝ => (x.1 + c * x.2, x.2) := fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by rw [h.2] at h; linarith [h.1]) h.2
  refine ⟨⟨_, I⟩, ?_, fun p q => ?_⟩
  · simp only [coe_map, Set.InjOn, Set.mem_image, mem_coe]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    change p.1 + c * p.2 = q.1 + c * q.2 at h
    by_cases h2 : p.2 = q.2
    · exact congrArg _ (Prod.ext (by rw [h2] at h; linarith) h2)
    · exact (hc (mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, by rw [div_eq_iff (sub_ne_zero.2 h2)]; linarith⟩)).elim
  · simp only [imbalance, leftCount, rightCount, filter_map, card_map, Function.comp_def, Function.Embedding.coeFn_mk, hx]
