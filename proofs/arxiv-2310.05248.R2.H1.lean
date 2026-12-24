import OMAReductions.R_arxiv_2310_05248_R2
import Mathlib
open Finset

private lemma escape {m n : ℕ} (N : Fin n → Finset (Fin m)) (U : Finset (Fin m)) :
    let f := fun S : Finset (Fin m) => (univ.filter fun y => 2 ≤ (N y ∩ S).card).card
    let bad := fun U : Finset (Fin m) => ∀ S ⊆ U, 2*S.card+1 < U.card+2*f S
    bad U → (∀ V ⊂ U, ¬ bad V) →
    ∀ X Y : Finset (Fin m), ∀ A : Finset (Fin n),
    X ⊆ Y → Y ⊆ U → Y.card ≤ 2 → A.card < X.card →
    ∃ y ∉ A, ∃ x ∈ X, x ∈ N y ∧
      2 ≤ (N y ∩ ((U \ Y) ∪ X)).card := by
  intro f bad fail minimal X Y A xy yu small few
  have pos : 0 < Y.card := lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt few) (card_le_card xy)
  have cut : (U \ Y).card + Y.card = U.card := by
    rw [card_sdiff_of_subset yu, Nat.sub_add_cancel (card_le_card yu)]
  have strict : U \ Y ⊂ U := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact (mem_sdiff.mp (h (yu hx))).2 hx
  have h := minimal _ strict
  unfold bad at h
  push Not at h
  obtain ⟨S,hs,profit⟩ := h
  have dis : Disjoint S X := disjoint_left.mpr fun _ hsx hx => (mem_sdiff.mp (hs hsx)).2 (xy hx)
  have cost := fail (S ∪ X) (union_subset (hs.trans sdiff_subset) (xy.trans yu))
  rw [card_union_of_disjoint dis] at cost
  by_contra! hno
  have extra : f (S ∪ X) ≤ A.card + f S := by
    apply le_trans _ (card_union_le A (univ.filter fun y => 2 ≤ (N y ∩ S).card))
    apply card_le_card
    intro y hy
    obtain ⟨_,hy⟩ := mem_filter.mp hy
    by_cases ha : y ∈ A
    · exact mem_union_left _ ha
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,le_trans hy (card_le_card ?_)⟩
    intro x hx
    obtain ⟨hn,hx⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨hn,?_⟩
    rcases mem_union.mp hx with hx | hx
    · exact hx
    · have hlt := hno y ha x hx hn
      have hub : N y ∩ (S ∪ X) ⊆ N y ∩ ((U \ Y) ∪ X) :=
        inter_subset_inter (Subset.refl _) (union_subset_union hs (Subset.refl _))
      exact False.elim (not_lt_of_ge (hy.trans (card_le_card hub)) hlt)
  omega

theorem OMA.solution : OMA.R_arxiv_2310_05248_R2.H1 := by
  intro m n N U C f bad B D L fail minimal sparse
  obtain ⟨sizes,rep,_⟩ := sparse
  have move := escape N U fail minimal
  have lift (y : Fin n) (hy : 2 ≤ (B y).card) :
      ∃ z ∈ C, B y = B z ∧ (y = z ∨ (B y).card = 2) := by
    rcases rep y hy with h | ⟨e,z,hz,eq⟩
    · exact ⟨y,h,rfl,Or.inl rfl⟩
    · exact ⟨z,hz,eq,Or.inr e⟩
  have sub (y : Fin n) : B y ⊆ U := inter_subset_right
  constructor
  · intro x hx
    obtain ⟨y,_,b,hb,hby,h⟩ := move {x} {x} ∅ (Subset.refl _) (by simpa) (by simp) (by simp)
    have bx := mem_singleton.mp hb
    subst b
    have le : 2 ≤ (B y).card := h.trans (card_le_card
      (inter_subset_inter (Subset.refl _) (union_subset sdiff_subset (by simpa))))
    obtain ⟨z,hz,eq,_⟩ := lift y le
    apply card_pos.mpr
    exact ⟨z,mem_filter.mpr ⟨hz,eq ▸ (show x ∈ B y from mem_inter.mpr ⟨hby,hx⟩)⟩⟩
  intro y hy
  have unique (x : Fin m) (hx : x ∈ B y) (dx : D x = 1)
      (j : Fin n) (hj : x ∈ B j) (big : 2 ≤ (B j).card) :
      B j = B y ∧ (j = y ∨ (B j).card = 2) := by
    obtain ⟨z,hz,eq,w⟩ := lift j big
    have hz' : z = y := by
      obtain ⟨k,hk⟩ := card_eq_one.mp dx
      have a : z ∈ C.filter (fun t => x ∈ B t) := mem_filter.mpr ⟨hz,eq ▸ hj⟩
      have b : y ∈ C.filter (fun t => x ∈ B t) := mem_filter.mpr ⟨hy,hx⟩
      rw [hk] at a b
      exact (mem_singleton.mp a).trans (mem_singleton.mp b).symm
    subst z
    exact ⟨eq,w⟩
  obtain ⟨lower,upper⟩ := sizes y hy
  by_contra! contra
  by_cases two : (B y).card = 2
  · have lpos : 0 < L y := by omega
    obtain ⟨x,hx⟩ := card_pos.mp lpos
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    obtain ⟨j,_,b,hb,hbj,h⟩ := move {x} (B y) ∅ (by simpa) (sub y) (by omega) (by simp)
    have bx : b = x := mem_singleton.mp hb
    subst b
    have le : 2 ≤ (B j).card := h.trans (card_le_card
      (inter_subset_inter (Subset.refl _) (union_subset sdiff_subset
        (singleton_subset_iff.mpr (sub y hx)))))
    obtain ⟨eq,_⟩ := unique x hx dx j (mem_inter.mpr ⟨hbj,sub y hx⟩) le
    have small : N j ∩ ((U \ B y) ∪ {x}) ⊆ {x} := by
      intro t ht
      obtain ⟨ha,hb⟩ := mem_inter.mp ht
      rcases mem_union.mp hb with hs | hs
      · obtain ⟨hu,hn⟩ := mem_sdiff.mp hs
        exact False.elim (hn (eq ▸ (show t ∈ B j from mem_inter.mpr ⟨ha,hu⟩)))
      · exact hs
    have absurd := h.trans (card_le_card small)
    simp at absurd
  · have lbig : 1 < L y := by omega
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp lbig
    obtain ⟨ha,da⟩ := mem_filter.mp ha
    obtain ⟨hb,db⟩ := mem_filter.mp hb
    have yu : ({a,b} : Finset (Fin m)) ⊆ U := by
      exact insert_subset (sub y ha) (singleton_subset_iff.mpr (sub y hb))
    obtain ⟨j,hj,t,ht,hjt,h⟩ := move {a,b} {a,b} {y} (Subset.refl _) yu
      (by simp [ab]) (by simp [ab])
    have big : 2 ≤ (B j).card := h.trans (card_le_card
      (inter_subset_inter (Subset.refl _) (union_subset sdiff_subset yu)))
    have hd : t ∈ B y ∧ D t = 1 := by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨ha,da⟩
      · exact ⟨hb,db⟩
    obtain ⟨eq,alt⟩ := unique t hd.1 hd.2 j (mem_inter.mpr ⟨hjt,yu ht⟩) big
    rcases alt with a | b
    · exact hj (mem_singleton.mpr a)
    · exact two (eq ▸ b)
