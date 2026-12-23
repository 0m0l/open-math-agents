import OMAStatements.S_mo_92966
import Mathlib.Data.Fintype.Card

open OMA.S_mo_92966
open Finset

private theorem revStep {n} {d : Point n} (h : d ∈ steps n) : -d ∈ steps n := by
  simp only [steps, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton] at h ⊢
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inr (congrArg Neg.neg hi)⟩
  · exact ⟨i, Or.inl (by rw [hi, neg_neg])⟩

private theorem extend {n} {A : Finset (Point n)} {x d : Point n}
    (hc : connected A) (hx : x ∈ A) (hd : d ∈ steps n) :
    connected (insert (x+d) A) := by
  intro B hb hsub
  have hle := hsub.le
  by_cases hab : A ⊆ B
  · have hnew : x+d ∉ B := fun h => hsub.ne (Subset.antisymm hle (insert_subset h hab))
    exact ⟨x, hab hx, d, hd, mem_insert_self .., hnew⟩
  · have hi : B ∩ A ⊂ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_right, fun h => hab (h ▸ inter_subset_left)⟩
    by_cases hne : (B ∩ A).Nonempty
    · obtain ⟨y, hy, e, he, hmem, hout⟩ := hc _ hne hi
      exact ⟨y, (mem_inter.mp hy).1, e, he, mem_insert_of_mem hmem,
        fun h => hout (mem_inter.mpr ⟨h,hmem⟩)⟩
    · obtain ⟨y,hy⟩ := hb
      have only_new : ∀ z ∈ B, z = x+d := by
        intro z hz
        exact (mem_insert.mp (hle hz)).resolve_right
          (fun h => hne ⟨z,mem_inter.mpr ⟨hz,h⟩⟩)
      have hxb : x ∉ B := fun h => hne ⟨x,mem_inter.mpr ⟨h,hx⟩⟩
      refine ⟨x+d, only_new y hy ▸ hy, -d, revStep hd, ?_, ?_⟩
      · simpa using (mem_insert_of_mem hx : x ∈ insert (x+d) A)
      · simpa using hxb

private theorem sound {n} {Q : Type} [DecidableEq Q] (q : Point n → Q)
    (k : ℕ) {S} (hs : S ∈ grow q k) :
    0 ∈ S ∧ connected S ∧ Set.InjOn q (S : Set (Point n)) ∧ S.card = k+1 := by
  induction k generalizing S with
  | zero =>
    simp only [grow, mem_singleton] at hs
    subst S
    refine ⟨by simp, ?_, by simp, by simp⟩
    intro B hB hlt
    obtain ⟨x,hx⟩ := hB
    have he := mem_singleton.mp (hlt.le hx)
    exact False.elim (hlt.ne (Subset.antisymm hlt.le (singleton_subset_iff.mpr (he ▸ hx))))
  | succ k ih =>
    simp only [grow, mem_biUnion, mem_image, mem_filter] at hs
    obtain ⟨A,hA,x,hx,d,⟨hd,hfresh⟩,rfl⟩ := hs
    obtain ⟨h0,hc,hinj,hcard⟩ := ih hA
    have hmiss : x+d ∉ A := fun h => hfresh ⟨_, h, rfl⟩
    refine ⟨mem_insert_of_mem h0, extend hc hx hd, ?_, by simp [hmiss,hcard]⟩
    intro a ha b hb he
    change a ∈ insert (x+d) A at ha
    change b ∈ insert (x+d) A at hb
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · rfl
    · exact False.elim (hfresh ⟨_, hb, he.symm⟩)
    · exact False.elim (hfresh ⟨_, ha, he⟩)
    · exact hinj ha hb he

private theorem fill {n} {Q : Type} [DecidableEq Q] (q : Point n → Q)
    {S : Finset (Point n)} (hc : connected S) (hinj : Set.InjOn q (S : Set (Point n)))
    {A k} (hA : A ∈ grow q k) (hsub : A ⊆ S) :
    S ∈ grow q (S.card - 1) := by
  obtain ⟨h0,_,_,hcard⟩ := sound q k hA
  by_cases eq : A = S
  · subst A
    simpa [hcard] using hA
  · obtain ⟨x,hx,d,hd,hs,hm⟩ := hc A ⟨0,h0⟩ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,eq⟩)
    have fresh : q (x+d) ∉ A.image q := by
      intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact hm (hinj (hsub hy) hs he ▸ hy)
    have hnext : insert (x+d) A ∈ grow q (k+1) := by
      simp only [grow,mem_biUnion,mem_image,mem_filter]
      exact ⟨A,hA,x,hx,d,⟨hd,fun h => fresh (mem_image.mpr h)⟩,rfl⟩
    exact fill q hc hinj hnext (insert_subset hs hsub)
termination_by S.card - A.card
decreasing_by
  have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,eq⟩)
  rw [card_insert_of_notMem hm]
  omega

private theorem shiftKey {n} (S : Finset (Point n)) (a : Point n) :
    key (S.image fun x => x+a) = key S := by
  simp only [key, Finset.image_image, Function.comp_def, add_sub_add_right_eq_sub]

theorem OMA.solution : type_of% @OMA.S_mo_92966.main := by
  constructor
  · intro n Q _ _ q S
    have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q 0⟩
    constructor
    · intro h
      obtain ⟨h0,hc,hi,hcard⟩ := sound q _ h
      refine ⟨h0,hc,hi,eq_of_subset_of_card_le (subset_univ _) ?_⟩
      rw [card_univ,card_image_of_injOn hi,hcard]
      omega
    · rintro ⟨h0,hc,hi,hu⟩
      have he : S.card = Fintype.card Q := by
        rw [← card_image_of_injOn hi,hu,card_univ]
      rw [← he]
      exact fill q hc hi (k := 0) (A := {0}) (by simp [grow]) (singleton_subset_iff.mpr h0)
  · intro n S T hS hT
    constructor
    · intro he
      obtain ⟨a,ha⟩ := hS
      have hh : (S.image fun x => x-a) ∈ key T := he ▸ mem_image_of_mem _ ha
      obtain ⟨b,hb,heq⟩ := mem_image.mp hh
      refine ⟨b-a, ?_⟩
      have hh' := congrArg (fun U : Finset (Point n) => U.image fun x => x+b) heq
      simpa only [image_image,Function.comp_def,sub_add_cancel,image_id',sub_add_eq_add_sub,
        add_sub_assoc] using hh'
    · rintro ⟨a,rfl⟩
      exact (shiftKey S a).symm


