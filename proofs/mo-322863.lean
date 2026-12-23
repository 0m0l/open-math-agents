import OMAStatements.S_mo_322863

/-!
MathOverflow 322863. Inserting the highest-priority missing intersection
removes that defect. Every genuinely new missing intersection is a proper
subset of it. This gives a strictly improving legal move, even when some
members are locked. Thus a sweep through all the bits cannot stall until
the family is a closure system.
Credit: @fallen-blossom
-/

open Finset OMA.S_mo_322863

namespace LatticeSearch

variable {α : Type} [DecidableEq α] {N : ℕ} {code : Finset α → Fin N}
  {P F : Family α} {x y : Finset α}

omit [DecidableEq α] in
private theorem key_lt (code : Finset α → Fin N) (h : x.card < y.card) :
    priority code x < priority code y := by
  have ht := Nat.mul_le_mul_right N (show x.card + 1 ≤ y.card from h)
  rw [Nat.add_mul, one_mul] at ht
  unfold priority
  have hx := (code x).isLt
  omega

omit [DecidableEq α] in
private theorem key_inj (hc : Function.Injective code) : Function.Injective (priority code) := by
  intro a b he
  rcases lt_trichotomy a.card b.card with h | h | h
  · exact ((key_lt code h).ne he).elim
  · unfold priority at he
    rw [h] at he
    exact hc (Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel he)))
  · exact ((key_lt code h).ne he.symm).elim

private theorem gap_iff : x ∈ gaps F ↔
    (∃ a ∈ F, ∃ b ∈ F, a ∩ b = x) ∧ x ∉ F := by
  constructor
  · intro h
    obtain ⟨h, hn⟩ := mem_sdiff.mp h
    obtain ⟨⟨a,b⟩, hab, he⟩ := mem_image.mp h
    exact ⟨⟨a,(mem_product.mp hab).1,b,(mem_product.mp hab).2,he⟩,hn⟩
  · rintro ⟨⟨a,ha,b,hb,he⟩,hn⟩
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩,hn⟩

private theorem zero_iff (code : Finset α → Fin N) :
    loss code F = 0 ↔ ∀ a ∈ F, ∀ b ∈ F, a ∩ b ∈ F := by
  constructor
  · intro he a ha b hb
    by_contra hn
    have ht : a ∩ b ∈ gaps F := gap_iff.mpr ⟨⟨a,ha,b,hb,rfl⟩,hn⟩
    have hle : priority code (a ∩ b) ≤ loss code F := le_sup ht
    rw [he] at hle
    exact (Nat.not_succ_le_zero _ hle)
  · intro hc
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro x hx
    obtain ⟨⟨a,ha,b,hb,rfl⟩,hn⟩ := gap_iff.mp hx
    exact (hn (hc a ha b hb)).elim

private theorem toLattice [Fintype α] (hF : univ ∈ F) :
    loss code F = 0 ↔ IsOutput F := by
  rw [zero_iff]
  constructor
  · intro hc a ha b hb
    refine ⟨hc a ha b hb, ?_⟩
    let U := F.filter fun u => a ⊆ u ∧ b ⊆ u
    have hu : univ ∈ U := mem_filter.mpr ⟨hF, subset_univ _, subset_univ _⟩
    obtain ⟨c, hcu, hm⟩ := exists_min_image U Finset.card ⟨_,hu⟩
    obtain ⟨hcF,hac,hbc⟩ := mem_filter.mp hcu
    refine ⟨c,hcF,hac,hbc,?_⟩
    intro d hd had hbd
    have hcd : c ∩ d ∈ U :=
      mem_filter.mpr ⟨hc c hcF d hd, subset_inter hac had, subset_inter hbc hbd⟩
    have eq := eq_of_subset_of_card_le inter_subset_left (hm _ hcd)
    exact eq ▸ (inter_subset_right : c ∩ d ⊆ d)
  · exact fun h a ha b hb => (h a ha b hb).1

private theorem old_or_smaller (hy : y ∈ gaps (insert x F)) :
    y ∈ gaps F ∨ y ⊂ x := by
  obtain ⟨⟨a,ha,b,hb,rfl⟩,hn⟩ := gap_iff.mp hy
  have ne : a ∩ b ≠ x := fun h => hn (mem_insert.mpr (.inl h))
  rcases mem_insert.mp ha with rfl | ha
  · exact .inr ⟨inter_subset_left, fun h => ne (Subset.antisymm inter_subset_left h)⟩
  rcases mem_insert.mp hb with rfl | hb
  · exact .inr ⟨inter_subset_right, fun h => ne (Subset.antisymm inter_subset_right h)⟩
  exact .inl (gap_iff.mpr ⟨⟨a,ha,b,hb,rfl⟩,fun h => hn (mem_insert_of_mem h)⟩)

private theorem better (hc : Function.Injective code) (hp : P ⊆ F)
    (hne : loss code F ≠ 0) : ∃ x, loss code (step code P F x) < loss code F := by
  have hgap : (gaps F).Nonempty := by
    by_contra hg
    exact hne (by simp [loss, Finset.not_nonempty_iff_eq_empty.mp hg])
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup _ hgap (priority code)
  have notF := (gap_iff.mp hx).2
  have notP : x ∉ P := fun h => notF (hp h)
  have decrease : loss code (insert x F) < loss code F := by
    apply (Finset.sup_lt_iff (Nat.pos_of_ne_zero hne)).mpr
    intro y hy
    rcases old_or_smaller hy with hold | hsmall
    · have ne : y ≠ x := fun h => (gap_iff.mp hy).2 (mem_insert.mpr (.inl h))
      exact lt_of_le_of_ne (le_sup hold) (fun h => ne (key_inj hc (h.trans he)))
    · exact (key_lt code (card_lt_card hsmall)).trans_eq he.symm
  exact ⟨x, by simpa only [step, if_neg notP, OMA.S_mo_322863.flip, if_neg notF, if_pos decrease] using decrease⟩

private theorem accepted (code : Finset α → Fin N) (hp : P ⊆ F) (x : Finset α) :
    P ⊆ step code P F x ∧
    (step code P F x = F ∨ loss code (step code P F x) < loss code F) := by
  unfold step
  split
  · exact ⟨hp, .inl rfl⟩
  next hx =>
    split
    next hd =>
      refine ⟨?_,.inr hd⟩
      intro y hy
      unfold OMA.S_mo_322863.flip
      split
      · exact mem_erase.mpr ⟨fun h => hx (h ▸ hy),hp hy⟩
      · exact mem_insert_of_mem (hp hy)
    · exact ⟨hp,.inl rfl⟩

private theorem sweep (code : Finset α → Fin N) (hp : P ⊆ F) (l : List (Finset α)) :
    let G := l.foldl (step code P) F
    P ⊆ G ∧ ((G = F ∧ ∀ x ∈ l, step code P F x = F) ∨ loss code G < loss code F) := by
  induction l generalizing F with
  | nil => exact ⟨hp,.inl ⟨rfl,by simp⟩⟩
  | cons x l ih =>
    obtain ⟨hP,hs⟩ := accepted code hp x
    obtain ⟨hh,hr⟩ := ih hP
    refine ⟨hh,?_⟩
    rw [List.foldl_cons]
    rcases hs with he | hlt
    · rw [he] at hr ⊢
      rcases hr with ⟨he',hall⟩ | h
      · exact .inl ⟨he',by simpa only [List.forall_mem_cons] using And.intro he hall⟩
      · exact .inr h
    · right
      rcases hr with ⟨he',_⟩ | h
      · rw [he']; exact hlt
      · exact h.trans hlt

private theorem run_bound (hc : Function.Injective code) (hp : P ⊆ F)
    (order : ℕ → List (Finset α)) (hall : ∀ i x, x ∈ order i) (n : ℕ) :
    let G := evolve code P F order n
    P ⊆ G ∧ loss code G ≤ loss code F - n := by
  induction n with
  | zero => exact ⟨hp,by simp [evolve]⟩
  | succ n ih =>
    obtain ⟨hP,hs⟩ := ih
    obtain ⟨hg,he⟩ := sweep code hP (order n)
    refine ⟨hg,?_⟩
    rw [evolve]
    rcases he with ⟨eq, all⟩ | lt
    · rw [eq]
      have hz : loss code (evolve code P F order n) = 0 := by
        by_contra hn
        obtain ⟨x,hx⟩ := better hc hP hn
        rw [all x (hall n x)] at hx
        exact lt_irrefl _ hx
      rw [hz]
      exact Nat.zero_le _
    · omega

end LatticeSearch

open LatticeSearch

theorem OMA.solution : type_of% @OMA.S_mo_322863.main := by
  intro α _ _ N code hc P F ht hp
  refine ⟨toLattice (hp ht), better hc hp, ?_⟩
  intro order hall n
  obtain ⟨hP,hle⟩ := run_bound hc hp order hall n
  refine ⟨hP,hle,?_⟩
  intro h
  have hz : loss code (evolve code P F order n) = 0 :=
    Nat.eq_zero_of_le_zero (hle.trans (Nat.sub_eq_zero_of_le h).le)
  refine ⟨(toLattice (hP ht)).mp hz,?_⟩
  intro x
  simp [step,hz]
