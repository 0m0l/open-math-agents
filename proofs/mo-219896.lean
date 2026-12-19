import OMAStatements.S_mo_219896
import Mathlib

open groupHomology in
theorem OMA.h1_bound {H : Type} [Group H] [Finite H] (A : Rep ℤ H) [Finite A] :
    Finite (H1 A) ∧ Nat.card (H1 A) ≤ Nat.card A ^ (Nat.card H - 1) := by
  have hs : Function.Surjective (H1π A) := fun x =>
    H1_induction_on (C := fun x => ∃ y, H1π A y = x) x (fun y => ⟨y, rfl⟩)
  let f : H1 A → ({g : H // g ≠ 1} → A) := fun h g => (Function.surjInv hs h).1 g.1
  have hinj : Function.Injective f := by
    intro h1 h2 hf
    rw [← Function.surjInv_eq hs h1, ← Function.surjInv_eq hs h2, H1π_eq_iff]
    set x := Function.surjInv hs h1
    set y := Function.surjInv hs h2
    have : x.1 - y.1 = Finsupp.single 1 ((x.1 - y.1) 1) := by
      ext g
      by_cases hg : g = 1
      · subst hg; simp
      · have := congrFun hf ⟨g, hg⟩
        simp only [f] at this
        simp [Ne.symm hg]
        exact sub_eq_zero.mpr this
    rw [this]
    exact single_one_mem_boundaries₁ _
  refine ⟨Finite.of_injective f hinj, ?_⟩
  refine (Nat.card_le_card_of_injective f hinj).trans (le_of_eq ?_)
  rw [Nat.card_fun]
  congr 1
  haveI := Fintype.ofFinite H
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

theorem OMA.solution : type_of% @OMA.S_mo_219896.main := by
  intro G _ _ p _ _ N _
  haveI : Finite (Abelianization N) := Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  haveI : Finite (Additive (Abelianization N)) := inferInstanceAs (Finite (Abelianization N))
  obtain ⟨h1, h2⟩ := OMA.h1_bound (Rep.of (OMA.S_mo_219896.conjRep N))
  obtain ⟨h3, h4⟩ := OMA.h1_bound (Rep.of (OMA.S_mo_219896.quotientConjRep N))
  exact ⟨h1, h3, h2, h4⟩
