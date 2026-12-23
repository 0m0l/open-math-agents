import OMAStatements.S_oeis_a347943

/-!
# Locating exceptional sums of two strict partition numbers

An ordered pair whose smaller summand lies below the next gap determines its
larger index, and then its smaller index if both indices are at least five.
We also bound the gap itself using odd partitions without ones.
-/
-- Credit: @accorneroluca

namespace OMA.R_oeis_a347943_R1

open OMA.S_oeis_a347943 (a q)
open Nat.Partition
open scoped BigOperators

private theorem memOdds {n : ℕ} (p : Nat.Partition n) :
    p ∈ odds n ↔ ∀ x ∈ p.parts, ¬ Even x := by
  simp [odds, restricted]

private def noOnes (n : ℕ) := (odds n).filter (fun p ↦ 1 ∉ p.parts)

private def appendParts {n t : ℕ} (extra : Multiset ℕ)
    (pos : ∀ x ∈ extra, 0 < x) (total : n + extra.sum = t)
    (p : Nat.Partition n) : Nat.Partition t where
  parts := p.parts + extra
  parts_pos hx := by
    rcases Multiset.mem_add.mp hx with h | h
    · exact p.parts_pos h
    · exact pos _ h
  parts_sum := by rw [Multiset.sum_add, p.parts_sum, total]

private theorem append_injective {n t : ℕ} (s : Multiset ℕ) (pos total) :
    Function.Injective (appendParts (n := n) (t := t) s pos total) := by
  intro p p' h
  exact Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts h))

private theorem appendOdd {n t : ℕ} (s : Multiset ℕ) (pos total)
    (odd : ∀ x ∈ s, ¬ Even x) {p : Nat.Partition n} (hp : p ∈ odds n) :
    appendParts (t := t) s pos total p ∈ odds t := by
  apply (memOdds _).2
  intro x hx
  rcases Multiset.mem_add.mp hx with h | h
  · exact (memOdds _).1 hp _ h
  · exact odd _ h

private theorem q_eq_odds (n : ℕ) : q n = (odds n).card :=
  (card_odds_eq_card_distincts n).symm

private theorem q_add_gap (n : ℕ) : q n + (noOnes (n + 1)).card = q (n + 1) := by
  rw [q_eq_odds, q_eq_odds]
  let pos : ∀ x ∈ ({1} : Multiset ℕ), 0 < x := by simp
  let total : n + ({1} : Multiset ℕ).sum = n + 1 := by simp
  have ho : ∀ x ∈ ({1} : Multiset ℕ), ¬ Even x := by simp
  have h : (odds n).card = ((odds (n+1)).filter (fun p ↦ 1 ∈ p.parts)).card := by
    apply Finset.card_bij (fun p _ ↦ appendParts {1} pos total p)
    · intro p hp
      exact Finset.mem_filter.mpr ⟨appendOdd _ _ _ ho hp, by simp [appendParts]⟩
    · intro p _ p' _ h
      exact append_injective _ _ _ h
    · intro p hp
      obtain ⟨odd, h1⟩ := Finset.mem_filter.mp hp
      have he := Multiset.cons_erase h1
      let r : Nat.Partition n :=
        ⟨p.parts.erase 1, fun h ↦ p.parts_pos (Multiset.mem_of_mem_erase h), by
          have h := congrArg Multiset.sum he
          rw [Multiset.sum_cons, p.parts_sum] at h
          omega⟩
      refine ⟨r, (memOdds _).2 (fun x hx ↦ (memOdds _).1 odd x (Multiset.mem_of_mem_erase hx)), ?_⟩
      apply Nat.Partition.ext
      change p.parts.erase 1 + {1} = p.parts
      rw [Multiset.add_comm, Multiset.singleton_add]
      exact he
  rw [h]
  exact Finset.card_filter_add_card_filter_not (p := fun p : Nat.Partition (n+1) ↦ 1 ∈ p.parts)

private theorem exists_extra {d : ℕ} (hd : 5 ≤ d) :
    ∃ s : Multiset ℕ, s.sum = d ∧ ∀ x ∈ s, 3 ≤ x ∧ ¬ Even x := by
  by_cases he : Even d
  · refine ⟨{3, d-3}, ?_, ?_⟩
    · simp
      omega
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · decide
      · obtain ⟨k, hk⟩ := he
        constructor
        · omega
        · rintro ⟨l, hl⟩
          omega
  · exact ⟨{d}, by simp, by simpa using And.intro (by omega : 3 ≤ d) he⟩

private theorem noOnes_le {j t : ℕ} (hj : j+5 ≤ t) :
    (noOnes j).card ≤ (noOnes t).card := by
  obtain ⟨s, hs, hp⟩ := exists_extra (d := t-j) (by omega)
  let pos : ∀ x ∈ s, 0 < x := fun x hx ↦ lt_of_lt_of_le (by decide : 0 < 3) (hp x hx).1
  let total : j + s.sum = t := by omega
  apply Finset.card_le_card_of_injOn (appendParts s pos total)
  · intro p h
    obtain ⟨hodd, h1⟩ := Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    refine ⟨appendOdd _ _ _ (fun x hx ↦ (hp x hx).2) hodd, ?_⟩
    intro hmem
    rcases Multiset.mem_add.mp hmem with h | h
    · exact h1 h
    · have := (hp 1 h).1
      omega
  · exact (append_injective _ _ _).injOn

private theorem q_zero : q 0 = (noOnes 0).card := by
  rw [q_eq_odds]
  congr 1

private theorem gap_count_bound {j t : ℕ} (h : j + 5 ≤ t) :
    q j ≤ (j + 1) * (noOnes t).card := by
  induction j with
  | zero => simpa [q_zero] using noOnes_le h
  | succ j ih =>
    have h₁ := ih (by omega)
    have h₂ := noOnes_le h
    have h₃ := q_add_gap j
    rw [Nat.succ_mul]
    omega

/-- Every target gap dominates an earlier partition count divided by its index plus one. -/
theorem gap_bound {j i : ℕ} (h : j + 4 ≤ i) :
    q j ≤ (j + 1) * (q (i+1) - q i) := by
  have hg := q_add_gap i
  have e : q (i+1) - q i = (noOnes (i+1)).card := by omega
  rw [e]
  exact gap_count_bound (by omega)

theorem q_monotone : Monotone q :=
  monotone_nat_of_le_succ (fun i ↦ by have := q_add_gap i; omega)

private theorem q_zero_pos : 0 < (noOnes 0).card := by
  apply Finset.card_pos.mpr
  refine ⟨default, Finset.mem_filter.mpr ⟨(memOdds _).2 ?_, ?_⟩⟩ <;> simp

theorem q_tail_strict {i j : ℕ} (hi : 4 ≤ i) (hij : i < j) : q i < q j := by
  have h := noOnes_le (j := 0) (t := i+1) (by omega)
  have g := q_add_gap i
  have u := q_monotone (show i + 1 ≤ j by omega)
  have := q_zero_pos
  omega

/-- Two sums lying in their own larger index's gap decode to the same pair. -/
theorem decode {i j k l : ℕ} (hj : 5 ≤ j) (hl : 5 ≤ l)
    (h : q i + q j = q k + q l)
    (h₁ : q i + q j < q (i+1)) (h₂ : q k + q l < q (k+1)) :
    i = k ∧ j = l := by
  have hik : i = k := by
    rcases lt_trichotomy i k with h' | h' | h'
    · have := q_monotone (show i+1 ≤ k by omega)
      omega
    · exact h'
    · have := q_monotone (show k+1 ≤ i by omega)
      omega
  subst k
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j l with h' | h' | h'
  · have := q_tail_strict (by omega : 4 ≤ j) h'
    omega
  · exact h'
  · have := q_tail_strict (by omega : 4 ≤ l) h'
    omega

private def exceptional (i j : ℕ) : Prop :=
  j < 5 ∨ i = j ∨ q (i+1) ≤ q i + q j

/-- Only indices on the initial plateaus, diagonals and overlapping gaps can
produce a represented value whose ordered count differs from two. -/
theorem regular_count (n : ℕ)
    (clean : ∀ i j, j ≤ i → q i + q j = n → ¬ (j < 5 ∨ i = j ∨ q (i+1) ≤ q i + q j))
    {i j : ℕ} (le : j ≤ i) (hs : q i + q j = n) : a n = 2 := by
  have h := clean i j le hs
  simp only [not_or, not_lt, not_le] at h
  have sorted : ∀ u v, v ≤ u → q u + q v = n → u = i ∧ v = j := by
    intro u v huv hv
    have g := clean u v huv hv
    simp only [not_or, not_lt, not_le] at g
    exact decode g.1 h.1 (hv.trans hs.symm) g.2.2 h.2.2
  have eqs : {p : ℕ × ℕ | q p.1 + q p.2 = n} = {(i,j), (j,i)} := by
    ext ⟨u,v⟩
    change (q u + q v = n) ↔ (u,v) ∈ ({(i,j), (j,i)} : Set (ℕ × ℕ))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro he
      rcases le_total v u with huv | huv
      · exact Or.inl (sorted u v huv he)
      · exact Or.inr (sorted v u huv (by omega)).symm
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> omega
  rw [a, eqs, Set.ncard_pair]
  exact fun hp ↦ h.2.1 (congrArg Prod.fst hp)

/-- Every finite collection of pairs lying in the indicated gaps yields that
many distinct sums. This is the lower-bound counting step. -/
theorem distinct_sum_count (pairs : Finset (ℕ × ℕ))
    (good : ∀ p ∈ pairs, 5 ≤ p.2 ∧ q p.1 + q p.2 < q (p.1+1)) :
    (pairs.image (fun p ↦ q p.1 + q p.2)).card = pairs.card := by
  apply Finset.card_image_of_injOn
  intro p hp r hr he
  obtain ⟨hl,hu⟩ := good p hp
  obtain ⟨hl',hu'⟩ := good r hr
  obtain ⟨h₁,h₂⟩ := decode hl hl' he hu hu'
  exact Prod.ext h₁ h₂

/-- The number of exceptional represented values is bounded by the number of
exceptional sorted pairs, uniformly at every cutoff. -/
theorem exceptional_count_bound (X M : ℕ) (cut : X < q (M+1)) :
    ((Finset.range (X+1)).filter (fun n ↦ 0 < a n ∧ a n ≠ 2)).card ≤
      (((Finset.range (M+1)).product (Finset.range (M+1))).filter
        (fun p ↦ p.2 ≤ p.1 ∧ (p.2 < 5 ∨ p.1 = p.2 ∨ q (p.1+1) ≤ q p.1 + q p.2))).card := by
  classical
  let pairs := ((Finset.range (M+1)).product (Finset.range (M+1))).filter
    (fun p ↦ p.2 ≤ p.1 ∧ (p.2 < 5 ∨ p.1 = p.2 ∨ q (p.1+1) ≤ q p.1 + q p.2))
  apply le_trans (b := (pairs.image (fun p ↦ q p.1 + q p.2)).card) _ Finset.card_image_le
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hX,hpos,hne⟩ := Finset.mem_filter.mp hn
  have hNX := Finset.mem_range.mp hX
  have hex : ∃ i j, j ≤ i ∧ q i + q j = n ∧ exceptional i j := by
    by_contra! h
    obtain ⟨⟨u,v⟩, (hs : q u + q v = n)⟩ :=
      Set.nonempty_of_ncard_ne_zero (show {p : ℕ × ℕ | q p.1 + q p.2 = n}.ncard ≠ 0 from hpos.ne')
    rcases le_total v u with huv | huv
    · exact hne (regular_count n h huv hs)
    · exact hne (regular_count n h huv (by omega))
  obtain ⟨i,j,hij,hs,exc⟩ := hex
  have him : i < M+1 := by
    by_contra! hge
    have := q_monotone hge
    omega
  apply Finset.mem_image.mpr
  refine ⟨(i,j), Finset.mem_filter.mpr ⟨?_, hij, exc⟩, hs⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr him, Finset.mem_range.mpr (by omega)⟩

/-- Sums involving an index on one of the initial repeated values. -/
def H1 : Prop := ∀ i j : ℕ, j ≤ i → j < 5 →
  29696 < q i + q j → a (q i + q j) ∈ ({0, 1, 2, 4, 6} : Finset ℕ)

/-- The diagonal and overlapping-gap pairs among the strictly increasing values. -/
def H2 : Prop := ∀ i j : ℕ, 5 ≤ j → j ≤ i → (i = j ∨ q (i+1) ≤ q i + q j) →
  29696 < q i + q j → a (q i + q j) ∈ ({0, 1, 2, 4, 6} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347943.main := by
  intro h₁ h₂ n hn
  by_cases ex : ∃ i j, j ≤ i ∧ q i + q j = n ∧ exceptional i j
  · obtain ⟨i,j,hij,rfl,h⟩ := ex
    by_cases hj : j < 5
    · exact h₁ i j hij hj hn
    · exact h₂ i j (by omega) hij (h.resolve_left hj) hn
  · have clean : ∀ i j, j ≤ i → q i + q j = n → ¬exceptional i j :=
      fun i j hij hs hx ↦ ex ⟨i,j,hij,hs,hx⟩
    by_cases rep : ∃ i j, j ≤ i ∧ q i + q j = n
    · obtain ⟨i,j,hij,hs⟩ := rep
      rw [regular_count n clean hij hs]
      decide
    · have e : {p : ℕ × ℕ | q p.1 + q p.2 = n} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ⟨u,v⟩ (h : q u + q v = n)
        rcases le_total v u with h' | h'
        · exact rep ⟨u,v,h',h⟩
        · exact rep ⟨v,u,h',by omega⟩
      rw [a,e,Set.ncard_empty]
      decide

end OMA.R_oeis_a347943_R1
