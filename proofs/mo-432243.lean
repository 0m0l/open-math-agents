import OMAStatements.S_mo_432243
import Mathlib

open OMA.S_mo_432243 CategoryTheory Limits

/-! Proof (following the comments of P. Scholze and R. van Dobben de Bruyn in the thread): the
projections of a limit cone separate points; for the finitely many pairs of distinct points in the
supports pick separating indices, and by cofilteredness one index `k` below all of them; then `p_k`
is injective on the supports and `ℤ[p_k]` is injective on finsupps supported there. -/

theorem OMA.solution : type_of% @OMA.S_mo_432243.main := by
  intro I _ _ F c hc v w h
  classical
  have sep : ∀ s t : c.pt, s ≠ t → ∃ j, c.π.app j s ≠ c.π.app j t := by
    intro s t hst
    by_contra hall
    push Not at hall
    exact hst (Concrete.isLimit_ext _ hc s t hall)
  let S : Finset c.pt := v.support ∪ w.support
  let P := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let k0 : I := Classical.choice IsCofiltered.nonempty
  let ch : c.pt × c.pt → I := fun q => if hq : q.1 ≠ q.2 then Classical.choose (sep q.1 q.2 hq) else k0
  let O : Finset I := P.image ch
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists O
  have hinj : Set.InjOn (c.π.app k) (S : Set c.pt) := by
    intro s hs t ht hst
    by_contra hne
    have hp : (s, t) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, ht⟩, hne⟩
    have hj := Classical.choose_spec (sep s t hne)
    have hO : Classical.choose (sep s t hne) ∈ O :=
      Finset.mem_image.2 ⟨(s, t), hp, by simp only [ch]; rw [dif_pos hne]⟩
    obtain ⟨f⟩ := hk hO
    have hw := c.w f
    apply hj
    rw [← hw]
    simp only [ConcreteCategory.comp_apply]
    rw [hst]
  have hk' : (iota F c v).1 k = (iota F c w).1 k := by rw [h]
  simp only [iota] at hk'
  exact Finsupp.mapDomain_injOn _ hinj (by simp [S]) (by simp [S]) hk'
