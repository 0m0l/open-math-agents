import OMAStatements.S_mo_484835
import Mathlib

open OMA.S_mo_484835 in
theorem OMA.solution : type_of% @OMA.S_mo_484835.main := by
  have lem : ∀ (X : Type _) (r : Setoid X) (S : Set X), (∀ x, ∃ y, r.r x y ∧ y ∈ S) →
      ∃ T, IsTransversal r T ∧ T ⊆ S := by
    intro X r S hS
    choose g hg using hS
    let pick : Quotient r → X := fun q => g q.out
    have hq : ∀ x : X, r.r x (Quotient.mk r x).out := fun x => Setoid.symm (Quotient.mk_out x)
    refine ⟨Set.range pick, fun x => ⟨pick (Quotient.mk r x), ⟨⟨_, rfl⟩, Setoid.trans (hq x) (hg _).1⟩, ?_⟩, ?_⟩
    · rintro y ⟨⟨q, rfl⟩, hxy⟩
      have : q = Quotient.mk r x := by
        rw [← Quotient.out_eq q]
        apply Quotient.sound
        exact Setoid.trans (hg q.out).1 (Setoid.symm hxy)
      rw [this]
    · rintro _ ⟨q, rfl⟩
      exact (hg _).2
  refine ⟨fun X _ r => ⟨⟨fun h U hU hne => ?_, fun h T hT => ?_⟩, fun h => ?_⟩, ?_⟩
  · by_contra hc
    push Not at hc
    have : ∀ x, ∃ y, r.r x y ∧ y ∈ Uᶜ := by
      intro x
      obtain ⟨y, hy⟩ := Set.not_subset.1 (hc x)
      exact ⟨y, hy.1, hy.2⟩
    obtain ⟨T, hT, hTU⟩ := lem X r Uᶜ this
    obtain ⟨z, hzU, hzT⟩ := (dense_iff_inter_open.1 (h T hT)) U hU hne
    exact hTU hzT hzU
  · rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx⟩ := h U hU hne
    obtain ⟨y, ⟨hyT, hxy⟩, -⟩ := hT x
    exact ⟨y, hx hxy, hyT⟩
  · obtain ⟨T, hT, -⟩ := lem X r Set.univ (fun x => ⟨x, Setoid.refl x, trivial⟩)
    exact ⟨T, hT, h T hT⟩
  · let τ : TopologicalSpace Bool :=
      { IsOpen := fun s => false ∈ s → true ∈ s
        isOpen_univ := fun _ => trivial
        isOpen_inter := fun s t hs ht h => ⟨hs h.1, ht h.2⟩
        isOpen_sUnion := fun S hS h => by
          obtain ⟨s, hsS, hfs⟩ := h
          exact ⟨s, hsS, hS s hsS hfs⟩ }
    refine ⟨τ, ⟨{true}, fun x => ⟨true, ⟨rfl, trivial⟩, fun y hy => hy.1⟩, ?_⟩, ?_⟩
    · rw [@dense_iff_inter_open]
      intro U hU ⟨u, hu⟩
      have ht : true ∈ U := by
        cases u
        · exact hU hu
        · exact hu
      exact ⟨true, ht, rfl⟩
    · intro h
      have hT : IsTransversal (⊤ : Setoid Bool) {false} := fun x => ⟨false, ⟨rfl, trivial⟩, fun y hy => hy.1⟩
      have hd := h {false} hT
      rw [@dense_iff_inter_open] at hd
      obtain ⟨z, hz1, hz2⟩ := hd {true} (fun hf => absurd hf (by simp)) ⟨true, rfl⟩
      simp at hz1 hz2
      rw [hz1] at hz2
      exact absurd hz2 (by decide)
