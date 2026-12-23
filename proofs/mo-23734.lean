import OMAStatements.S_mo_23734

namespace OMA.S_mo_23734.Aux
open Set

variable {X : Type} [TopologicalSpace X]

lemma memE (h : X ≃ₜ X) (E : Set (X × X)) (a b : X) :
    (h a, h b) ∈ (h.prodCongr h) '' E ↔ (a, b) ∈ E :=
  (h.prodCongr h).injective.mem_set_image (a := (a, b))

lemma memI (h : X ≃ₜ X) (S : Set X) (a : X) : h a ∈ h '' S ↔ a ∈ S :=
  h.injective.mem_set_image

lemma iter (h S S' : X ≃ₜ X) (hs : Function.Semiconj h S S') (n : ℕ) (x : X) :
    (S' : X → X)^[n] (h x) = h ((S : X → X)^[n] x) :=
  ((Function.Semiconj.iterate_right hs n) x).symm

lemma semi_symm (h T T' : X ≃ₜ X) (hs : Function.Semiconj h T T') :
    Function.Semiconj h T.symm T'.symm := by
  intro x
  apply T'.injective
  simp only [Homeomorph.apply_symm_apply]
  rw [← hs (T.symm x)]
  simp

lemma mem_plaque (h S S' : X ≃ₜ X) (hs : Function.Semiconj h S S') (E : Set (X × X))
    (R : Set X) (x y : X) :
    h y ∈ plaque S' ((h.prodCongr h) '' E) (h '' R) (h x) ↔ y ∈ plaque S E R x := by
  simp only [plaque, Set.mem_setOf_eq, memI, iter h S S' hs, memE]

end OMA.S_mo_23734.Aux

open OMA.S_mo_23734 OMA.S_mo_23734.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_23734.main := by
  intro X _ T T' h hs k E R hL hM
  have hs' := semi_symm h T T' hs
  have huniv : h '' Set.univ = Set.univ := Set.image_univ_of_surjective h.surjective
  obtain ⟨hO, hD, hSy, hP⟩ := hL
  obtain ⟨m1, m2, m3, m4, m5⟩ := hM
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (h.prodCongr h).isOpenMap E hO
  · intro x'
    obtain ⟨x, rfl⟩ := h.surjective x'
    exact (memE h E x x).2 (hD x)
  · intro x' y'
    obtain ⟨x, rfl⟩ := h.surjective x'
    obtain ⟨y, rfl⟩ := h.surjective y'
    rw [memE, memE]; exact hSy x y
  · intro x' y'
    obtain ⟨x, rfl⟩ := h.surjective x'
    obtain ⟨y, rfl⟩ := h.surjective y'
    rw [← huniv, mem_plaque h T T' hs, mem_plaque h T.symm T'.symm hs']
    intro a b
    rw [hP x y a b]
  · intro x'
    obtain ⟨x, rfl⟩ := h.surjective x'
    obtain ⟨i, hi⟩ := m1 x
    exact ⟨i, Set.mem_image_of_mem h hi⟩
  · intro i
    refine ⟨(m2 i).1.image h, ?_⟩
    rw [← h.image_interior, ← h.image_closure, (m2 i).2]
  · intro i j hij
    rw [← h.image_interior, ← h.image_interior, Set.disjoint_image_iff h.injective]
    exact m3 i j hij
  · intro i x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨y, hy, rfl⟩ := hy'
    obtain ⟨hxy, z, hz, hzu⟩ := m4 i x hx y hy
    refine ⟨(memE h E x y).2 hxy, h z, ?_, ?_⟩
    · exact ⟨(mem_plaque h T T' hs E (R i) x z).2 hz.1,
        (mem_plaque h T.symm T'.symm hs' E (R i) y z).2 hz.2⟩
    · intro w' hw'
      obtain ⟨w, rfl⟩ := h.surjective w'
      rw [hzu w ⟨(mem_plaque h T T' hs E (R i) x w).1 hw'.1,
        (mem_plaque h T.symm T'.symm hs' E (R i) y w).1 hw'.2⟩]
  · intro i j x' hx hTx
    obtain ⟨x, rfl⟩ := h.surjective x'
    rw [← h.image_interior, memI] at hx
    rw [← hs x, ← h.image_interior, memI] at hTx
    obtain ⟨a1, a2⟩ := m5 i j x hx hTx
    constructor
    · intro y' hy'
      obtain ⟨y, rfl⟩ := h.surjective y'
      rw [mem_plaque h T T' hs] at hy'
      rw [← hs x, ← hs y, mem_plaque h T T' hs]
      exact a1 y hy'
    · intro y' hy'
      obtain ⟨y, rfl⟩ := h.surjective y'
      rw [← hs x, mem_plaque h T.symm T'.symm hs'] at hy'
      rw [← hs' y, mem_plaque h T.symm T'.symm hs']
      exact a2 y hy'
  · intro δ hδ hd i
    apply Metric.hausdorffDist_le_of_mem_dist hδ
    · intro x hx
      exact ⟨h x, Set.mem_image_of_mem h hx, hd x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [dist_comm]; exact hd x⟩
