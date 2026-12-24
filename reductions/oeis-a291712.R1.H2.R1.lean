import OMAReductions.R_oeis_a291712_R1

-- Reduction oeis-a291712.R1.H2.R1 of step oeis-a291712.R1.H2
-- Credit: @treybeathard-jpg

namespace OMA.R_oeis_a291712_R1_H2_R1

/-!
# Directed pairs from counts at arrivals

Look only at x and y, retaining their original positions. Mark an occurrence
when the other symbol has already appeared and its latest position has
opposite parity. Marks cannot be consecutive in this projection. Indeed,
the current occurrence flips the stored parity of its own symbol, or is
the first such occurrence. Every marked occurrence has a predecessor.

Let Q be the number of marked y occurrences and let C count occurrences.
The injection into unmarked predecessors implies that at least
(Cx - Cy + 2Q)/2 of the x positions are unmarked. Each unmarked x makes y
eligible under the parity rule. If x never sent y, these positions must all
have different positive successors less than y. This proves the finite
criterion in force. The hypotheses ask only for a finite quota at y and
a one-sided prefix bound. They remain open.

This uses the public prefix lemmas in the merged R1 reduction. Related
prior work includes the compatible-departure budget of desk note 2483793
and the two-sided tail discrepancy questions in PR 330119.
-/

open OMA.S_oeis_a291712 OMA.R_oeis_a291712_R1 Finset
open scoped Classical

private lemma before_some {x i : ℕ} (h : ∃ j < i, a (j+1) = x) :
    ∃ j, j < i ∧ a (j+1) = x ∧ ∀ k, j < k → k < i → a (k+1) ≠ x := by
  let S := (range i).filter (fun j => a (j+1) = x)
  obtain ⟨j,hj,he⟩ := h
  have ne : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,he⟩⟩
  have hm := mem_filter.mp (max'_mem S ne)
  exact ⟨_,mem_range.mp hm.1,hm.2,fun k hk hki heq =>
    (not_le.mpr hk) (le_max' S k (mem_filter.mpr ⟨mem_range.mpr hki,heq⟩))⟩

private theorem back {x y i : ℕ} (hne : x ≠ y) (hy : a (i+1) = y) (hc : (∃ s : ℕ, (s < i ∧ a (s+1) = x ∧ ∀ m, s < m → m < i → a (m+1) ≠ x) ∧ s % 2 ≠ i % 2)) :
    ∃ j < i, ((a (j+1) = x ∧ ¬ (∃ s : ℕ, (s < j ∧ a (s+1) = y ∧ ∀ m, s < m → m < j → a (m+1) ≠ y) ∧ s % 2 ≠ j % 2)) ∨ (a (j+1) = y ∧ ¬ (∃ s : ℕ, (s < j ∧ a (s+1) = x ∧ ∀ m, s < m → m < j → a (m+1) ≠ x) ∧ s % 2 ≠ j % 2))) ∧
      ∀ k, j < k → k < i → a (k+1) ≠ x ∧ a (k+1) ≠ y := by
  obtain ⟨r,⟨hr,rx,rl⟩,eq⟩ := hc
  by_cases h : ∃ j < i, a (j+1) = y ∧ r < j
  · obtain ⟨t,ht,ty,rt⟩ := h
    obtain ⟨j,hj,jy,jl⟩ := before_some (x := y) (i := i) ⟨t,ht,ty⟩
    have rj : r < j := by
      by_contra! bad
      exact jl t (by omega) ht ty
    refine ⟨j,hj,Or.inr ⟨jy,?_⟩,fun k hjk hki => ⟨rl k (by omega) hki,jl k hjk hki⟩⟩
    rintro ⟨s,⟨hs,sx,sl⟩,se⟩
    have rs : r = s := by
      rcases lt_trichotomy r s with e | e | e
      · exact False.elim (rl s e (by omega) sx)
      · exact e
      · exact False.elim (sl r e rj rx)
    have alt := alternate hj (jy.trans hy.symm) (fun k hk hki => by rw [hy]; exact jl k hk hki)
    omega
  · refine ⟨r,hr,Or.inl ⟨rx,?_⟩,fun k hrk hki =>
       ⟨rl k hrk hki,fun he => h ⟨k,hki,he,hrk⟩⟩⟩
    rintro ⟨s,⟨hs,sy,sl⟩,se⟩
    have alt := alternate (show s < i by omega) (sy.trans hy.symm) (by
      intro k hk hki
      rw [hy]
      rcases lt_trichotomy k r with e | e | e
      · exact sl k hk e
      · subst k
        exact fun hh => hne (rx.symm.trans hh)
      · exact fun he => h ⟨k,hki,he,e⟩)
    omega

private theorem disjoint_xy {x y n : ℕ} (hne : x ≠ y) (f g : ℕ → Prop)
    [DecidablePred f] [DecidablePred g] :
    Disjoint ((((range n).filter (fun k => a (k+1) = x))).filter f) ((((range n).filter (fun k => a (k+1) = y))).filter g) := by
  rw [Finset.disjoint_left]
  exact fun i hi hj => hne (((mem_filter.mp (mem_filter.mp hi).1).2).symm.trans
    (mem_filter.mp (mem_filter.mp hj).1).2)

private theorem phases (x y n : ℕ) (hne : x ≠ y) :
    ((((range n).filter (fun k => a (k+1) = x))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = y ∧ ∀ m, s < m → m < r → a (m+1) ≠ y) ∧ s % 2 ≠ r % 2))).card + ((((range n).filter (fun k => a (k+1) = y))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = x ∧ ∀ m, s < m → m < r → a (m+1) ≠ x) ∧ s % 2 ≠ r % 2))).card ≤
    ((((range n).filter (fun k => a (k+1) = x))).filter (fun i => ¬ (∃ s : ℕ, (s < i ∧ a (s+1) = y ∧ ∀ m, s < m → m < i → a (m+1) ≠ y) ∧ s % 2 ≠ i % 2))).card +
    ((((range n).filter (fun k => a (k+1) = y))).filter (fun i => ¬ (∃ s : ℕ, (s < i ∧ a (s+1) = x ∧ ∀ m, s < m → m < i → a (m+1) ≠ x) ∧ s % 2 ≠ i % 2))).card := by
  let S := (((range n).filter (fun k => a (k+1) = x))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = y ∧ ∀ m, s < m → m < r → a (m+1) ≠ y) ∧ s % 2 ≠ r % 2)) ∪ (((range n).filter (fun k => a (k+1) = y))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = x ∧ ∀ m, s < m → m < r → a (m+1) ≠ x) ∧ s % 2 ≠ r % 2))
  let T := (((range n).filter (fun k => a (k+1) = x))).filter (fun i => ¬ (∃ s : ℕ, (s < i ∧ a (s+1) = y ∧ ∀ m, s < m → m < i → a (m+1) ≠ y) ∧ s % 2 ≠ i % 2)) ∪ (((range n).filter (fun k => a (k+1) = y))).filter (fun i => ¬ (∃ s : ℕ, (s < i ∧ a (s+1) = x ∧ ∀ m, s < m → m < i → a (m+1) ≠ x) ∧ s % 2 ≠ i % 2))
  have supply : ∀ i ∈ S, ∃ j ∈ T, j < i ∧
      ∀ k, j < k → k < i → a (k+1) ≠ x ∧ a (k+1) ≠ y := by
    intro i hi
    have aux : i < n ∧ ∃ j < i, ((a (j+1) = x ∧ ¬ (∃ s : ℕ, (s < j ∧ a (s+1) = y ∧ ∀ m, s < m → m < j → a (m+1) ≠ y) ∧ s % 2 ≠ j % 2)) ∨
        (a (j+1) = y ∧ ¬ (∃ s : ℕ, (s < j ∧ a (s+1) = x ∧ ∀ m, s < m → m < j → a (m+1) ≠ x) ∧ s % 2 ≠ j % 2))) ∧
        ∀ k, j < k → k < i → a (k+1) ≠ x ∧ a (k+1) ≠ y := by
      rcases mem_union.mp hi with e|e
      · obtain ⟨m,h⟩ := mem_filter.mp e
        obtain ⟨lt,eq⟩ := mem_filter.mp m
        obtain ⟨j,hj,hv,hl⟩ := back hne.symm eq h
        exact ⟨mem_range.mp lt,j,hj,hv.symm,fun k hk hki => (hl k hk hki).symm⟩
      · obtain ⟨m,h⟩ := mem_filter.mp e
        obtain ⟨lt,eq⟩ := mem_filter.mp m
        exact ⟨mem_range.mp lt,back hne eq h⟩
    obtain ⟨inn,j,hj,hv,hl⟩ := aux
    have jn : j ∈ range n := mem_range.mpr (by omega)
    exact ⟨j,mem_union.mpr (hv.imp
      (fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨jn,h.1⟩,h.2⟩)
      (fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨jn,h.1⟩,h.2⟩)),hj,hl⟩
  choose! f hf hg using supply
  have ex (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (eq : f i = f j) (lt : i < j) : False := by
    have obs := (hg j hj).2 i (eq ▸ (hg i hi).1) lt
    rcases mem_union.mp hi with h|h
    · exact obs.1 (mem_filter.mp (mem_filter.mp h).1).2
    · exact obs.2 (mem_filter.mp (mem_filter.mp h).1).2
  have ine : S.card ≤ T.card := by
    apply card_le_card_of_injOn f hf
    intro i hi j hj eq
    exact le_antisymm (not_lt.mp (ex j i hj hi eq.symm)) (not_lt.mp (ex i j hi hj eq))
  unfold S T at ine
  rw [card_union_of_disjoint (disjoint_xy hne _ _),
      card_union_of_disjoint (disjoint_xy hne _ _)] at ine
  exact ine

private theorem no_edge (x y n : ℕ) (hy : 1 ≤ y)
    (miss : ∀ i, a (i+1) = x → a (i+2) ≠ y) :
    ((((range n).filter (fun k => a (k+1) = x))).filter (fun i => ¬ (∃ s : ℕ, (s < i ∧ a (s+1) = y ∧ ∀ m, s < m → m < i → a (m+1) ≠ y) ∧ s % 2 ≠ i % 2))).card < y := by
  let E := (((range n).filter (fun k => a (k+1) = x))).filter (fun i => ¬ (∃ s : ℕ, (s < i ∧ a (s+1) = y ∧ ∀ m, s < m → m < i → a (m+1) ≠ y) ∧ s % 2 ≠ i % 2))
  have valid : ∀ i ∈ E, a (i+2) ∈ Ico 1 y := by
    intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    have src := (mem_filter.mp m).2
    have cost : a (i+1+1) ≤ y := by
      apply greedy hy
      · intro j _ he
        exact miss j ((congrArg Prod.fst he).trans src) (congrArg Prod.snd he)
      · intro j hj e l par
        exact h ⟨j,⟨by omega,e,fun k h₁ h₂ => l k h₁ (by omega)⟩,by omega⟩
    have lo : 1 ≤ a (i+2) := by
      rw [show a (i+2) = sInf {m : ℕ | Ok (tab (i+1)) m} by
        change (tab (i+1+1)).getD (i+1+1-1) 0 = _
        rw [tab_succ (i+1)]
        simp [List.getD]]
      exact (show Ok (tab (i+1)) _ from Nat.sInf_mem (ok_exists (tab (i+1)))).1
    exact mem_Ico.mpr ⟨lo,lt_of_le_of_ne cost (miss i src)⟩
  have inj : Set.InjOn (fun i => a (i+2)) (E : Set ℕ) := by
    intro i hi j hj eq
    have si := (mem_filter.mp (mem_filter.mp hi).1).2
    have sj := (mem_filter.mp (mem_filter.mp hj).1).2
    exact pair_injective (Prod.ext (si.trans sj.symm) eq)
  have b := card_le_card_of_injOn (fun i => a (i+2)) valid inj
  rw [Nat.card_Ico] at b
  change E.card < y
  omega

private theorem force (x y n : ℕ) (hx : 1 ≤ x) (hlt : x < y)
    (h : (((range n).filter (fun k => a (k+1) = y))).card + 2*y ≤
       (((range n).filter (fun k => a (k+1) = x))).card + 2*((((range n).filter (fun k => a (k+1) = y))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = x ∧ ∀ m, s < m → m < r → a (m+1) ≠ x) ∧ s % 2 ≠ r % 2))).card) :
    ∃ j : ℕ, 1 ≤ j ∧ a j = x ∧ a (j+1) = y := by
  by_contra! miss
  have bound := no_edge x y n (by omega) (fun i e => miss (i+1) (by omega) e)
  have bal := phases x y n hlt.ne
  have total (u v : ℕ) : ((((range n).filter (fun k => a (k+1) = u))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = v ∧ ∀ m, s < m → m < r → a (m+1) ≠ v) ∧ s % 2 ≠ r % 2))).card +
      ((((range n).filter (fun k => a (k+1) = u))).filter (fun i => ¬ (∃ s : ℕ, (s < i ∧ a (s+1) = v ∧ ∀ m, s < m → m < i → a (m+1) ≠ v) ∧ s % 2 ≠ i % 2))).card = (((range n).filter (fun k => a (k+1) = u))).card :=
    card_filter_add_card_filter_not (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = v ∧ ∀ m, s < m → m < r → a (m+1) ≠ v) ∧ s % 2 ≠ r % 2))
  have tx := total x y
  have ty := total y x
  omega

/-- Each pair reaches a finite quota of y arrivals where the most recent x
has the opposite parity. No condition on the value following x is imposed. -/
def H1 : Prop :=
  ∀ x y : ℕ, 1 ≤ x → x < y → ∃ n : ℕ,
    2*y ≤ ((((range n).filter (fun k => a (k+1) = y))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = x ∧ ∀ m, s < m → m < r → a (m+1) ≠ x) ∧ s % 2 ≠ r % 2))).card

/-- A one-sided discrepancy estimate in every finite prefix. -/
def H2 : Prop :=
  ∀ x y n : ℕ, 1 ≤ x → x < y →
    (((range n).filter (fun k => a (k+1) = y))).card ≤ (((range n).filter (fun k => a (k+1) = x))).card + 2*y

theorem main : H1 → H2 → OMA.R_oeis_a291712_R1.H2 := by
  intro hits gap i _ descend
  have positive : 1 ≤ a (i+1) := by
    rw [show a (i+1) = sInf {m : ℕ | Ok (tab i) m} by
      change (tab (i+1)).getD (i+1-1) 0 = _
      rw [tab_succ i]
      simp [List.getD]]
    exact (show Ok (tab i) _ from Nat.sInf_mem (ok_exists (tab i))).1
  obtain ⟨n,hn⟩ := hits _ _ positive descend
  have lim := gap _ _ n positive descend
  exact force _ _ n positive descend (by omega)

end OMA.R_oeis_a291712_R1_H2_R1
