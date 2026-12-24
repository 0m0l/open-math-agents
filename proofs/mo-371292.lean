import OMAStatements.S_mo_371292
import Mathlib

open Classical in
noncomputable def OMA.chiEq (X : Type) : Set X ≃ (X → Bool) where
  toFun s x := decide (x ∈ s)
  invFun f := {x | f x = true}
  left_inv s := by ext x; simp
  right_inv f := by funext x; simp

theorem OMA.solution : type_of% @OMA.S_mo_371292.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A X _ _ m
    constructor
    · intro h x y hxy
      have := h Unit (fun _ => x) (fun _ => y) (by funext t; simpa using hxy)
      exact congrFun this ()
    · intro h T _ f g hfg
      funext t
      exact h (congrFun hfg t)
  · intro X _ s
    exact ⟨↥s, inferInstance, Subtype.val, Subtype.val_injective, Subtype.range_coe⟩
  · intro A B X _ _ _ m n hm hn
    constructor
    · intro h
      refine ⟨(Equiv.ofInjective m hm).trans ((Equiv.setCongr h).trans (Equiv.ofInjective n hn).symm), ?_⟩
      funext a
      simp only [Function.comp_apply, Equiv.trans_apply]
      rw [Equiv.apply_ofInjective_symm hn]
      simp
    · rintro ⟨e, rfl⟩
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  · refine ⟨fun X _ => OMA.chiEq X, ?_, ?_⟩
    · intro X _ s; ext x; simp [OMA.chiEq]
    · intro X Y _ _ f s; funext x; simp [OMA.chiEq]
  · intro X _ a b c
    refine ⟨Set.inter_assoc a b c, Set.inter_comm a b, Set.inter_univ a, ?_⟩
    intro S
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨hx, t, ht, hxt⟩
      exact ⟨a ∩ t, ⟨t, ht, rfl⟩, hx, hxt⟩
    · rintro ⟨u, ⟨t, ht, rfl⟩, hx, hxt⟩
      exact ⟨hx, t, ht, hxt⟩
  · intro X Y _ _ f a b S
    refine ⟨Set.preimage_inter, Set.preimage_univ, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨t, ht, hxt⟩
      exact ⟨f ⁻¹' t, ⟨t, ht, rfl⟩, hxt⟩
    · rintro ⟨u, ⟨t, ht, rfl⟩, hxt⟩
      exact ⟨t, ht, hxt⟩
  · intro E _ ev hs
    rcases isEmpty_or_nonempty E with hE | hE
    · obtain ⟨e, _⟩ := hs (fun _ => true)
      exact hE.elim e
    · obtain ⟨s, hsurj⟩ := exists_surjective_nat E
      obtain ⟨e, he⟩ := hs (fun n => !(ev (s n) n))
      obtain ⟨n, hn⟩ := hsurj e
      have := congrFun he n
      rw [← hn] at this
      cases h : ev (s n) n <;> simp [h] at this
