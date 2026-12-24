import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R2

-- Step VizingConjecture.vizing_conjecture.R3.H2.R2.H1: hypothesis H1 of reduction VizingConjecture.vizing_conjecture.R3.H2.R2
-- Credit: @minimumnz

/-!
Barcalkin–German's clique idea for domination number two (compare @mht77,
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/VizingConjecture.vizing_conjecture.R1.H2.R1.H1.lean).
Here we label the rows directly. All double or larger rows receive both labels,
even when all their points have the same colour. No edges need be added to G.
-/

open SimpleGraph Finset

private lemma double_lower_bound {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β)
    (hg : 2 ≤ G.dominationNumber) :
    2 * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨A,hA⟩ := maximumClique_exists (G:=G)
  obtain ⟨cl,mx⟩ := isMaximalClique_iff.mp (hA.isMaximalClique A)
  let c (x : α) := decide (x ∈ A)
  have opp (x : α) : ∃ u, c u ≠ c x ∧ ¬ G.Adj u x := by
    by_cases hx : x ∈ A
    · by_contra! h
      have dom : G.IsDominating (({x} : Finset α) : Set α) := by
        intro u
        by_cases he : u = x
        · exact Or.inl (by simp [he])
        refine Or.inr ⟨x,by simp,?_⟩
        by_cases hu : u ∈ A
        · exact cl hu hx he
        · exact h u (by simp [c,hu,hx])
      have := dominationNumber_le_of_isDominating G _ dom
      simp only [card_singleton] at this
      omega
    · have no : ¬ G.IsClique (insert x (A : Set α)) :=
        fun h => hx (mx _ h (Set.subset_insert _ _) (Set.mem_insert x _))
      rw [isClique_insert] at no
      push Not at no
      obtain ⟨u,hu,_,hn⟩ := no cl
      exact ⟨u,by simpa [c,hx] using (show u ∈ A from hu),fun h => hn h.symm⟩
  have both (b : Bool) : ∃ u, c u = b := by
    have ne : Nonempty α := by
      by_contra! he
      have := dominationNumber_le_of_isDominating G ∅ (fun x => isEmptyElim x)
      simp at this
      omega
    obtain ⟨x⟩ := ne
    obtain ⟨u,hu,_⟩ := opp x
    by_cases hx : c x = b
    · exact ⟨x,hx⟩
    · exact ⟨u,by revert hu hx; cases c u <;> cases c x <;> cases b <;> decide⟩
  obtain ⟨D,hD,cardD⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let row (y : β) := D.filter (fun p => p.2 = y)
  let L (b : Bool) (y : β) := 2 ≤ (row y).card ∨ ∃ x, (x,y) ∈ D ∧ c x = b
  have dom (b : Bool) : H.IsDominating ((univ.filter (L b) : Finset β) : Set β) := by
    intro y
    by_cases hy : L b y
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hy⟩)
    right
    have uniq := (card_le_one (s:=row y)).mp (by unfold L at hy; omega)
    have avoid : ∃ u, c u = b ∧ ∀ x, (x,y) ∈ D → ¬ G.Adj u x := by
      by_cases h : ∃ x, (x,y) ∈ D
      · obtain ⟨x,hx⟩ := h
        obtain ⟨u,hu,hn⟩ := opp x
        have hx' : c x ≠ b := fun e => hy (.inr ⟨x,hx,e⟩)
        refine ⟨u,by revert hu hx'; cases c u <;> cases c x <;> cases b <;> decide,?_⟩
        intro w hw
        have e : (w,y) = (x,y) :=
          uniq _ (mem_filter.mpr ⟨hw,rfl⟩) _ (mem_filter.mpr ⟨hx,rfl⟩)
        exact (Prod.mk.inj e).1.symm ▸ hn
      · obtain ⟨u,hu⟩ := both b
        exact ⟨u,hu,fun x hx => False.elim (h ⟨x,hx⟩)⟩
    obtain ⟨u,hu,avoid⟩ := avoid
    rcases hD (u,y) with h|⟨⟨x,z⟩,hx,adj⟩
    · exact False.elim (hy (.inr ⟨u,h,hu⟩))
    rw [boxProd_adj] at adj
    rcases adj with ⟨a,e⟩|⟨a,e⟩
    · change y = z at e
      subst z
      exact False.elim (avoid x hx a)
    · change u = x at e
      subst x
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,.inr ⟨u,hx,hu⟩⟩,a⟩
  have cost (y : β) : (if L true y then 1 else 0) + (if L false y then 1 else 0) ≤
      (row y).card := by
    by_cases big : 2 ≤ (row y).card
    · split_ifs <;> omega
    have one := (card_le_one (s:=row y)).mp (by omega)
    have pos (b) (h : L b y) : 0 < (row y).card := by
      obtain ⟨x,hx,_⟩ := h.resolve_left big
      exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨hx,rfl⟩⟩
    split_ifs with t f f
    · obtain ⟨x,hx,ex⟩ := t.resolve_left big
      obtain ⟨w,hw,ew⟩ := f.resolve_left big
      have e : (w,y) = (x,y) :=
        one _ (mem_filter.mpr ⟨hw,rfl⟩) _ (mem_filter.mpr ⟨hx,rfl⟩)
      rw [(Prod.mk.inj e).1,ex] at ew
      contradiction
    · simpa using pos true t
    · simpa using pos false f
    · simp
  have h := sum_le_sum (s:=univ) (fun y _ => cost y)
  rw [sum_add_distrib,sum_boole,sum_boole] at h
  have tot : D.card = ∑ y, (row y).card :=
    card_eq_sum_card_fiberwise (f:=Prod.snd) (fun _ _ => mem_univ _)
  rw [two_mul,← cardD,tot]
  exact le_trans (Nat.add_le_add (dominationNumber_le_of_isDominating H _ (dom true))
    (dominationNumber_le_of_isDominating H _ (dom false))) h

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R2.H1 := by
  intro α β _ _ _ _ G H hg _ _ _ _ _
  rw [hg]
  exact double_lower_bound G H hg.ge
