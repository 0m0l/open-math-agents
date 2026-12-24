import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1

-- Credit: @a458312
-- Source: https://github.com/alchemist2014/left-to-solve-research/releases/tag/unique-sums-and-sidon-sets-v1

/-!
Finite prefix approach, following Jamar Johnson's *Finite tests for uniquely
represented sums* and *Recurring residues and uniquely represented pair sums*.

Use the sharp four-singleton threshold as the base case. For longer prefixes,
if the last singleton is L, a parity test at each admissible 2*y+c forces
an odd mark in an explicit interval. It remains to bound the number of
marks in such a prefix in terms of the number strictly before L. The
induction on the number of singleton sums is carried out here.

For a fixed label set, if no finite stage overflows, this bound controls
all the stages. A stage maximizing the number of marks can then be
extended unchanged beyond twice its length and all the labels.
-/

namespace OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1
open OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set Finset
noncomputable section
open scoped Classical

/-- Four positive singleton sums by the fifteenth mark, including zero.
This is the sharp prefix threshold with a budget of four including zero. -/
def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → (∀ n : ℕ, r A n ≤ 2) →
    ∀ N : ℕ, 14 ≤ ((Icc 1 N).filter (fun i => i ∈ A)).card →
      4 ≤ ((Icc 1 N).filter (fun i => r A i=1)).card

/-- A local test for a new singleton. It uses only one even class modulo
four, the odd marks and pair counts through 2*y+c. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (∀ n : ℕ, r A n ≤ 2) →
    ∀ c D y L : ℕ, c ∈ A → c%2=0 → y ∈ A → y%2=1 →
    (∀ d ∈ A, d ≤ 2*y+c → d%4=c%4 → c ≤ d ∧ d ≤ c+2*D) →
    (∀ a ∈ A, a%2=1 → a < 2*y+c → a+L+2*((4*D+1)*D) < 2*y+c) →
      ∃ p : ℕ, L < p ∧ p ≤ 2*y+c ∧ p%2=1 ∧ r A p=1

/-- Remaining extension problem. Bound the total number of positive
marks in terms of their number strictly before the last positive
singleton L. Only prefixes with at least four positive singletons enter,
and they must meet the specified intervals at odd marks. -/
def H3 : Prop :=
  ∀ m : ℕ, ∃ M : ℕ, ∀ A : Set ℕ, 0 ∈ A → (∀ n : ℕ, r A n ≤ 2) →
    ∀ L N : ℕ, 0 < L → L ≤ N → r A L = 1 →
      4 ≤ ((Icc 1 N).filter (fun i => r A i=1)).card →
      ((Icc 1 (L-1)).filter (fun i => i ∈ A)).card ≤ m →
      (∀ i : ℕ, L < i → i ≤ N → r A i ≠ 1) →
      (∀ c D y : ℕ, c ∈ A → c%2=0 → y ∈ A → y%2=1 → 2*y+c ≤ N →
        (∀ d ∈ A, d ≤ 2*y+c → d%4=c%4 → c ≤ d ∧ d ≤ c+2*D) →
        ∃ a ∈ A, a%2=1 ∧ a < 2*y+c ∧ 2*y+c ≤ a+L+2*((4*D+1)*D)) →
      ((Icc 1 N).filter (fun i => i ∈ A)).card ≤ M

/-- Induction on the number of positive singleton sums, removing the
last one before applying the previous bound. -/
lemma prefix_bound (h₁ : H1) (h₂ : H2) (h₃ : H3) (k : ℕ) :
    ∃ B : ℕ, ∀ A : Set ℕ, 0 ∈ A → (∀ n : ℕ, r A n ≤ 2) →
      ∀ N : ℕ, ((Icc 1 N).filter (fun i => r A i=1)).card ≤ k →
      ((Icc 1 N).filter (fun i => i ∈ A)).card ≤ B := by
  induction k with
  | zero =>
    refine ⟨13,?_⟩
    intro A h0 cap N hf
    by_contra! h
    have := h₁ A h0 cap N h
    omega
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨M,hM⟩ := h₃ m
    refine ⟨max 13 M,?_⟩
    intro A h0 cap N hf
    by_cases small : ((Icc 1 N).filter (fun i => i ∈ A)).card ≤ 13
    · exact small.trans (le_max_left _ _)
    have hfour := h₁ A h0 cap N (by omega)
    let e := (Icc 1 N).filter (fun i => r A i=1)
    have hn : e.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hfour)
    let L := e.max' hn
    have hl : L ∈ e := max'_mem e hn
    obtain ⟨hr,hs⟩ := mem_filter.mp hl
    obtain ⟨hp,hN⟩ := mem_Icc.mp hr
    have late (i : ℕ) (hi : L < i) (hu : i ≤ N) : r A i ≠ 1 := by
      intro hi'
      exact hi.not_ge (le_max' e i (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hi'⟩))
    have less : ((Icc 1 (L-1)).filter (fun i => r A i=1)).card ≤ k := by
      have sub : (Icc 1 (L-1)).filter (fun i => r A i=1) ⊆ e.erase L := by
        intro i hi
        obtain ⟨hi,hr⟩ := mem_filter.mp hi
        obtain ⟨ha,hb⟩ := mem_Icc.mp hi
        exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,hr⟩⟩
      have h := card_le_card sub
      rw [card_erase_of_mem hl] at h
      change e.card ≤ k+1 at hf
      omega
    refine le_trans (hM A h0 cap L N hp hN hs hfour (hm A h0 cap (L-1) less) late ?_)
      (le_max_right _ _)
    intro c D y hc he hy ho htot bd
    by_contra! missing
    obtain ⟨p,hp',hpN,_,hpr⟩ := h₂ A cap c D y L hc he hy ho bd missing
    exact late p hp' (hpN.trans htot) hpr

/-- A bounded number of marks forces an arbitrarily late gap. -/
lemma exhaust (P : ℕ → Finset ℕ → Prop) (h0 : P 0 ∅)
    (step : ∀ t s, P t s → ∃ s', s ⊆ s' ∧ P (t+1) s')
    (hs : ∀ t s, P t s → ∀ a ∈ s, a ≤ t)
    (B : ℕ) (bd : ∀ t s, P t s → s.card ≤ B) (L : ℕ) :
    ∃ t s, P t s ∧ L ≤ t ∧ (∀ b ∈ s, 2*b ≤ t) := by
  let X : Set ℕ := {n | ∃ t s, P t s ∧ s.card = n}
  have hx : X.Nonempty := ⟨0,0,∅,h0,rfl⟩
  have hf : X.Finite := (Set.finite_Iic B).subset (by
    rintro n ⟨t,s,h,rfl⟩
    exact bd t s h)
  obtain ⟨n,⟨t,s,hp,rfl⟩,hmax⟩ := Set.exists_max_image X id hf hx
  have same (u : ℕ) (h : P u s) : P (u+1) s := by
    obtain ⟨s',hsub,h'⟩ := step u s h
    have le : s'.card ≤ s.card := hmax s'.card ⟨u+1,s',h',rfl⟩
    rw [eq_of_subset_of_card_le hsub le]
    exact h'
  have later (d : ℕ) : P (t+d) s := by
    induction d with
    | zero => exact hp
    | succ d ih => exact same (t+d) ih
  refine ⟨t+(t+L),s,later _,by omega,?_⟩
  intro b hb
  have := hs t s hp b hb
  omega

lemma extend (E : Finset ℕ) (t : ℕ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ t)
    (bits : ∀ j : ℕ, 0 < j → j ≤ t → (j ∈ s ↔
      (s.filter (fun a => 1 ≤ a ∧ a ≤ j/2 ∧ j-a ∈ s)).card % 2 =
        if j ∈ E then 0 else 1)) :
    ∃ s' : Finset ℕ, s ⊆ s' ∧
      (∀ a ∈ s', 0 < a ∧ a ≤ t+1) ∧
      (∀ j : ℕ, 0 < j → j ≤ t+1 → (j ∈ s' ↔
        (s'.filter (fun a => 1 ≤ a ∧ a ≤ j/2 ∧ j-a ∈ s')).card % 2 =
          if j ∈ E then 0 else 1)) := by
  let Q : Prop := (s.filter (fun a => 1 ≤ a ∧ a ≤ (t+1)/2 ∧ t+1-a ∈ s)).card % 2 =
      if t+1 ∈ E then 0 else 1
  let s' := if Q then insert (t+1) s else s
  have mem (x : ℕ) : x ∈ s' ↔ (x=t+1 ∧ Q) ∨ x ∈ s := by
    by_cases h : Q <;> simp [s',h]
  refine ⟨s',fun a ha => (mem a).mpr (.inr ha),?_,?_⟩
  · intro a ha
    rcases (mem a).mp ha with ⟨rfl,_⟩|h
    · omega
    · have := hs a h; omega
  · intro j hj hu
    have he : s'.filter (fun a => 1 ≤ a ∧ a ≤ j/2 ∧ j-a ∈ s') =
        s.filter (fun a => 1 ≤ a ∧ a ≤ j/2 ∧ j-a ∈ s) := by
      ext a
      simp only [mem_filter,mem]
      by_cases good : 1 ≤ a ∧ a ≤ j/2
      · simp [show a ≠ t+1 by omega,show j-a ≠ t+1 by omega]
      · tauto
    rw [he,mem]
    by_cases h : j=t+1
    · subst j
      have hh : t+1 ∉ s := fun ha => (Nat.not_succ_le_self t) (hs _ ha).2
      simp only [hh,or_false,true_and]
      tauto
    · simp only [h,false_and,false_or]
      exact bits j hj (by omega)

lemma sound_prefix (s : Finset ℕ) (A : Set ℕ) (ha : ∀ a, a ∈ A ↔ a=0 ∨ a ∈ s)
    (n : ℕ) (h : 0 < n) :
    r A n =
      (s.filter (fun a => 1 ≤ a ∧ a ≤ n/2 ∧ n-a ∈ s)).card +
      (if n ∈ s then 1 else 0) := by
  rw [OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.rep A ((ha 0).mpr (.inl rfl))]
  have he : (Icc 1 (n/2)).filter (fun a =>
        a ∈ A ∧ n-a ∈ A) =
      s.filter (fun a => 1 ≤ a ∧ a ≤ n/2 ∧ n-a ∈ s) := by
    ext x
    simp only [mem_filter,mem_Icc,ha]
    by_cases good : 1 ≤ x ∧ x ≤ n/2
    · simp [show x ≠ 0 by omega,show n-x ≠ 0 by omega,good.1,good.2]
    · tauto
  rw [he]
  simp only [ha,h.ne',false_or]

lemma covered {s : Finset ℕ} (A : Set ℕ) (t : ℕ)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ t) (ha : ∀ a ∈ s, a ∈ A) :
    s.card ≤ ((Icc 1 t).filter (fun i => i ∈ A)).card := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_Icc.mpr (hs _ hi),ha _ hi⟩

theorem main : H1 → H2 → H3 → OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.H3 := by
  intro h₁ h₂ h₃ E _ _ _ _
  let P (t : ℕ) (s : Finset ℕ) : Prop :=
    (∀ a ∈ s, 0 < a ∧ a ≤ t) ∧
    (∀ j : ℕ, 0 < j → j ≤ t → (j ∈ s ↔
      (s.filter (fun a => 1 ≤ a ∧ a ≤ j/2 ∧ j-a ∈ s)).card % 2 =
        if j ∈ E then 0 else 1))
  have start : P 0 ∅ := by
    refine ⟨by simp,?_⟩
    intro j h h'
    omega
  have step (t : ℕ) (s : Finset ℕ) (hp : P t s) : ∃ s', s ⊆ s' ∧ P (t+1) s' :=
    extend E t s hp.1 hp.2
  obtain ⟨B,hB⟩ := prefix_bound h₁ h₂ h₃ E.card
  by_contra fail
  have bd (t : ℕ) (s : Finset ℕ) (hp : P t s) : s.card ≤ B := by
    let A : Set ℕ := insert 0 (s : Set ℕ)
    have h0 : 0 ∈ A := Set.mem_insert _ _
    have cap (n : ℕ) : r A n ≤ 2 := by
      by_cases hn : 0 < n
      · change r (insert 0 (s : Set ℕ)) n ≤ 2
        rw [sound_prefix s (insert 0 (s : Set ℕ)) (fun _ => Iff.rfl) n hn]
        by_cases small : n ≤ 2*t
        · exact le_of_not_gt fun h => fail ⟨t,s,hp.1,hp.2,Or.inl ⟨n,small,h⟩⟩
        have empty : s.filter (fun a => 1 ≤ a ∧ a ≤ n/2 ∧ n-a ∈ s) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨ha,_,_,hb⟩ := mem_filter.mp ha
          have := hp.1 a ha
          have := hp.1 (n-a) hb
          omega
        rw [empty,card_empty]
        split <;> omega
      · rw [show n=0 by omega,OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.rep _ h0]
        simp [h0]
    have few : (Icc 1 t).filter (fun i => r A i=1) ⊆ E := by
      intro i hi
      obtain ⟨hi,hr⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have hh := hp.2 i hl hu
      change r (insert 0 (s : Set ℕ)) i=1 at hr
      rw [sound_prefix s (insert 0 (s : Set ℕ)) (fun _ => Iff.rfl) i hl] at hr
      by_contra h
      rw [if_neg h] at hh
      by_cases mem : i ∈ s
      · rw [if_pos mem] at hr
        have := hh.mp mem
        omega
      · rw [if_neg mem] at hr
        exact mem (hh.mpr (by omega))
    exact (covered A t hp.1 (fun _ hi => Or.inr hi)).trans (hB A h0 cap t (card_le_card few))
  obtain ⟨t,s,hp,hle,hs⟩ := exhaust P start step (fun t s h a ha => (h.1 a ha).2)
    B bd (E.sup id)
  exact fail ⟨t,s,hp.1,hp.2,Or.inr ⟨fun a ha => le_trans (le_sup (f:=id) ha) hle,hs⟩⟩

end
end OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1
