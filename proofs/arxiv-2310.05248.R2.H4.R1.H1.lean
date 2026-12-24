import OMAReductions.R_arxiv_2310_05248_R2_H4_R1
import Mathlib
open Finset OMA.S_arxiv_2310_05248

private lemma pair_count {m : ℕ} (U : Finset (Fin m)) (P : Fin m → Fin m)
    (h : ∀ x ∈ U, P x ∈ U ∧ P (P x) = x ∧ P x ≠ x) :
    ∃ r : ℕ, U.card = r + r := by
  let f := fun x => if x < P x then 1 else (0 : ℕ)
  have he : (∑ x ∈ U, f (P x)) = ∑ x ∈ U, f x := by
    refine sum_bij' (fun x _ => P x) (fun x _ => P x) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun x hx => (h x hx).1
    · exact fun x hx => (h x hx).1
    · exact fun x hx => (h x hx).2.1
    · exact fun x hx => (h x hx).2.1
  refine ⟨∑ x ∈ U, f x,?_⟩
  calc
    U.card = ∑ _ ∈ U, (1 : ℕ) := by simp
    _ = ∑ x ∈ U, (f x + f (P x)) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨_,heq,hne⟩ := h x hx
      rcases lt_or_gt_of_ne hne with hl | hl
      · simp [f, heq, hl, not_lt_of_ge hl.le]
      · simp [f, heq, hl, not_lt_of_ge hl.le]
    _ = _ := by rw [sum_add_distrib,he]

theorem OMA.solution : OMA.R_arxiv_2310_05248_R2_H4_R1.H1 := by
  classical
  intro m T I J P M
  let R := fun x y => x ∈ T ∧ (P x = y ∨ M x = y)
  let E := Relation.EqvGen R
  rintro ⟨hp,hm,_,jt,_,fixed,sep⟩
  have other : ∀ x ∈ J, ∃ y ∈ I, E x y := by
    intro x hx
    by_contra! no
    let U := T.filter (E x)
    have hxu : x ∈ U := mem_filter.mpr ⟨jt hx,Relation.EqvGen.refl x⟩
    obtain ⟨r,hr⟩ := pair_count U P (by
      intro y hy
      obtain ⟨ht,he⟩ := mem_filter.mp hy
      exact ⟨mem_filter.mpr ⟨(hp y ht).1,Relation.EqvGen.trans _ _ _ he
        (Relation.EqvGen.rel _ _ ⟨ht,Or.inl rfl⟩)⟩,(hp y ht).2⟩)
    have mx := (fixed x (jt hx)).2 (Or.inr hx)
    obtain ⟨s,hs⟩ := pair_count (U.erase x) M (by
      intro y hy
      obtain ⟨hne,hu⟩ := mem_erase.mp hy
      obtain ⟨ht,he⟩ := mem_filter.mp hu
      obtain ⟨mt,mm⟩ := hm y ht
      refine ⟨mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mt,Relation.EqvGen.trans _ _ _ he
        (Relation.EqvGen.rel _ _ ⟨ht,Or.inr rfl⟩)⟩⟩,mm,?_⟩
      · intro e
        rw [e,mx] at mm
        exact hne mm.symm
      · intro e
        rcases (fixed y ht).1 e with hi | hj
        · exact no y hi he
        · exact hne (sep x hx y hj he).symm)
    have := card_erase_add_one hxu
    omega
  by_cases ne : J.Nonempty
  · haveI : Nonempty (Fin m) := ⟨ne.choose⟩
    choose! g hg conn using other
    apply card_le_card_of_injOn g (fun _ hx => hg _ hx)
    intro x hx y hy eq
    have ec : E x (g x) := conn x hx
    rw [eq] at ec
    exact sep x hx y hy (Relation.EqvGen.trans _ _ _ ec
      (Relation.EqvGen.symm _ _ (conn y hy)))
  · simp [not_nonempty_iff_eq_empty.mp ne]
