import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1
import Mathlib

/-!
Greedy star packing for `Erdos743.erdos_743.variants.bounded_degree.R2.H1.R1.H2`.

We choose the centre `c i` and the extra leaves `R i` one index at a time.
At step `m` the stars of the earlier indices use a set `U` of edges.
The load of a vertex `x` bounds the number of `y` with `s(x, y) ∈ U`.
It is the number of earlier `A`-sets and `R`-sets that hold `x`,
plus `d + 3` for each earlier index with centre `x`.
We only pick new centres and new `R`-leaves among vertices of small
controlled load, so every load stays below `L / 6`.
A counting argument then leaves a free centre and enough free leaves.
-/

open Finset
open scoped Sym2

namespace OMA.P_Erdos743_R2H1R1H2

variable {n : ℕ}

/-- The edges of the star at index `i`. -/
def star (A : ℕ → Finset (Fin n)) (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)) (i : ℕ) :
    Finset (Sym2 (Fin n)) :=
  (A i ∪ R i).image (fun v => s(c i, v))

/-- The edges of the stars at the indices below `m`. -/
def used (A : ℕ → Finset (Fin n)) (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)) (m : ℕ) :
    Finset (Sym2 (Fin n)) :=
  (range m).biUnion (star A c R)

/-- The controlled part of the load: `R`-memberships and centre roles. -/
def cd (d : ℕ) (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)) (m : ℕ) (x : Fin n) : ℕ :=
  ∑ i ∈ range m, ((if x ∈ R i then 1 else 0) + (if c i = x then d + 3 else 0))

/-- The forced part of the load: `A`-memberships. -/
def acnt (A : ℕ → Finset (Fin n)) (m : ℕ) (x : Fin n) : ℕ :=
  ∑ i ∈ range m, (if x ∈ A i then 1 else 0)

/-- The vertices `y` such that the edge `s(x, y)` is already used. -/
def bad (A : ℕ → Finset (Fin n)) (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)) (m : ℕ)
    (x : Fin n) : Finset (Fin n) :=
  univ.filter (fun y => s(x, y) ∈ used A c R m)

lemma bad_card_le (A : ℕ → Finset (Fin n)) (c : ℕ → Fin n) (R : ℕ → Finset (Fin n))
    (h : ℕ → ℕ) (d m : ℕ)
    (hA : ∀ i < m, (A i).card = 3) (hR : ∀ i < m, (R i).card = h i)
    (hh : ∀ i < m, h i ≤ d) (x : Fin n) :
    (bad A c R m x).card ≤ acnt A m x + cd d c R m x := by
  classical
  have hsub : bad A c R m x ⊆ (range m).biUnion (fun i =>
      (if x ∈ A i ∪ R i then ({c i} : Finset (Fin n)) else ∅) ∪
      (if c i = x then A i ∪ R i else ∅)) := by
    intro y hy
    simp only [bad, used, star, mem_filter, mem_univ, true_and, mem_biUnion,
      mem_image] at hy
    obtain ⟨i, hi, v, hv, he⟩ := hy
    rw [mem_biUnion]
    refine ⟨i, hi, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply mem_union_right
      rw [if_pos h1]
      exact h2 ▸ hv
    · apply mem_union_left
      rw [if_pos (h2 ▸ hv)]
      exact mem_singleton.mpr h1.symm
  calc (bad A c R m x).card ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ range m, ((if x ∈ A i ∪ R i then ({c i} : Finset (Fin n)) else ∅) ∪
      (if c i = x then A i ∪ R i else ∅)).card := card_biUnion_le
    _ ≤ ∑ i ∈ range m, ((if x ∈ A i then 1 else 0) +
        ((if x ∈ R i then 1 else 0) + (if c i = x then d + 3 else 0))) := by
      apply sum_le_sum
      intro i hi
      have him := mem_range.mp hi
      refine (card_union_le _ _).trans ?_
      have h1 : (if x ∈ A i ∪ R i then ({c i} : Finset (Fin n)) else ∅).card ≤
          (if x ∈ A i then 1 else 0) + (if x ∈ R i then 1 else 0) := by
        by_cases hxa : x ∈ A i <;> by_cases hxr : x ∈ R i <;> simp [hxa, hxr]
      have h2 : (if c i = x then A i ∪ R i else ∅).card ≤
          (if c i = x then d + 3 else 0) := by
        split_ifs
        · have h3 := card_union_le (A i) (R i)
          rw [hA i him, hR i him] at h3
          have := hh i him
          omega
        · simp
      omega
    _ = acnt A m x + cd d c R m x := by
      simp only [acnt, cd]
      rw [sum_add_distrib]

lemma sum_cd (d m : ℕ) (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)) (h : ℕ → ℕ)
    (hR : ∀ i < m, (R i).card = h i) (hh : ∀ i < m, h i ≤ d) :
    ∑ x, cd d c R m x ≤ m * (2 * d + 3) := by
  classical
  unfold cd
  rw [sum_comm]
  calc ∑ i ∈ range m, ∑ x : Fin n,
        ((if x ∈ R i then 1 else 0) + (if c i = x then d + 3 else 0))
      = ∑ i ∈ range m, ((R i).card + (d + 3)) := by
        apply sum_congr rfl
        intro i _
        rw [sum_add_distrib, sum_boole, sum_ite_eq]
        simp
    _ ≤ ∑ i ∈ range m, (2 * d + 3) := by
        apply sum_le_sum
        intro i hi
        have := hR i (mem_range.mp hi)
        have := hh i (mem_range.mp hi)
        omega
    _ = m * (2 * d + 3) := by simp

lemma B_card (L K : ℕ) (f : Fin n → ℕ) (hs : ∑ x, f x ≤ K) :
    L * (univ.filter (fun x => L < 8 * f x)).card ≤ 8 * K := by
  calc L * (univ.filter (fun x => L < 8 * f x)).card
      = ∑ _x ∈ univ.filter (fun x => L < 8 * f x), L := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ univ.filter (fun x => L < 8 * f x), 8 * f x :=
        sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
    _ ≤ ∑ x, 8 * f x := sum_le_sum_of_subset (filter_subset _ _)
    _ = 8 * ∑ x, f x := by rw [mul_sum]
    _ ≤ 8 * K := by omega

/-- The invariant of the greedy construction after `m` steps. -/
abbrev Good (d L : ℕ) (D : SimpleGraph (Fin n)) (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ)
    (m : ℕ) (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)) : Prop :=
  (∀ i < m, c i ∈ W i ∧ R i ⊆ W i ∧ (R i).card = h i ∧ ∀ v ∈ A i ∪ R i, D.Adj (c i) v) ∧
  (∀ i j, i < j → j < m → Disjoint (star A c R i) (star A c R j)) ∧
  (∀ x, 8 * cd d c R m x ≤ L + 8 * (d + 4))

theorem solve : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1.H2 := by
  intro n d hn D L A W h hyp
  obtain ⟨hL1, hL2, hAload, hi⟩ := hyp
  classical
  have key : ∀ m, m ≤ n - 1 → ∃ c R, Good d L D A W h m c R := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨0, hn⟩, fun _ => ∅, ?_, ?_, ?_⟩
      · intro i hi'
        omega
      · intro i j _ hj
        omega
      · intro x
        simp [cd]
    | succ m ih =>
      intro hm
      obtain ⟨c, R, hg1, hg2, hg3⟩ := ih (by omega)
      have hmn : m < n - 1 := by omega
      obtain ⟨hAm, hhm, _hdisj, hcand, hnbr⟩ := hi m hmn
      have hRc : ∀ i < m, (R i).card = h i := fun i hi' => (hg1 i hi').2.2.1
      have hAc : ∀ i < m, (A i).card = 3 := fun i hi' => (hi i (by omega)).1
      have hhd : ∀ i < m, h i ≤ d := fun i hi' => (hi i (by omega)).2.1
      have hacnt : ∀ x, 40 * acnt A m x ≤ L := by
        intro x
        refine le_trans ?_ (hAload x)
        have : acnt A m x ≤ ((range (n - 1)).filter fun i => x ∈ A i).card := by
          unfold acnt
          rw [card_filter]
          apply sum_le_sum_of_subset
          intro i hi'
          have := mem_range.mp hi'
          exact mem_range.mpr (by omega)
        omega
      have hbad : ∀ x, (bad A c R m x).card ≤ acnt A m x + cd d c R m x :=
        bad_card_le A c R h d m hAc hRc hhd
      -- the overloaded vertices
      set B := univ.filter (fun x => L < 8 * cd d c R m x) with hB
      have hBcard : 1000 * B.card ≤ 16 * L := by
        have hs := sum_cd d m c R h hRc hhd
        have hb := B_card L (m * (2 * d + 3)) (cd d c R m) hs
        have h1 : m * (2 * d + 3) ≤ (d + 3) * n * 2 := by
          have : m ≤ n := by omega
          nlinarith
        have h2 : L * (1000 * B.card) ≤ L * (16 * L) := by
          rw [hB]
          nlinarith [hb, hL2, h1]
        exact Nat.le_of_mul_le_mul_left h2 (by omega)
      -- choice of the centre
      set Cand := (W m).filter (fun w => ∀ v ∈ A m, D.Adj w v) with hCand
      set X := B ∪ (A m).biUnion (bad A c R m) with hX
      have hsumbad : 40 * ∑ a ∈ A m, (bad A c R m a).card ≤ 3 * (6 * L + 40 * (d + 4)) := by
        rw [mul_sum]
        calc ∑ a ∈ A m, 40 * (bad A c R m a).card
            ≤ ∑ _a ∈ A m, (6 * L + 40 * (d + 4)) := by
              apply sum_le_sum
              intro a _
              have := hbad a
              have := hacnt a
              have := hg3 a
              omega
          _ = 3 * (6 * L + 40 * (d + 4)) := by rw [sum_const, hAm, smul_eq_mul]
      have hXcard : X.card ≤ B.card + ∑ a ∈ A m, (bad A c R m a).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      have hlt : X.card < Cand.card := by omega
      obtain ⟨cm, hcmC, hcmX⟩ := exists_mem_notMem_of_card_lt_card hlt
      rw [hCand, mem_filter] at hcmC
      obtain ⟨hcmW, hcmAdj⟩ := hcmC
      have hcmB : cm ∉ B := fun hh => hcmX (mem_union_left _ hh)
      have hcmbad : ∀ a ∈ A m, cm ∉ bad A c R m a :=
        fun a ha hh => hcmX (mem_union_right _ (mem_biUnion.mpr ⟨a, ha, hh⟩))
      have hcmcd : 8 * cd d c R m cm ≤ L := by
        by_contra hc
        exact hcmB (by rw [hB, mem_filter]; exact ⟨mem_univ _, by omega⟩)
      -- choice of the extra leaves
      set N := (W m).filter (D.Adj cm) with hN
      set Y := bad A c R m cm ∪ B with hY
      have hNcard : L ≤ N.card := hnbr cm hcmW
      have hYcard : Y.card ≤ (bad A c R m cm).card + B.card := card_union_le _ _
      have hsd := le_card_sdiff Y N
      have hbcm := hbad cm
      have hacm := hacnt cm
      obtain ⟨Rm, hRmsub, hRmcard⟩ :=
        exists_subset_card_eq (s := N \ Y) (n := h m) (by omega)
      have hRmN : ∀ v ∈ Rm, v ∈ W m ∧ D.Adj cm v ∧ v ∉ bad A c R m cm ∧ v ∉ B := by
        intro v hv
        have hv' := hRmsub hv
        rw [mem_sdiff, hN, mem_filter] at hv'
        refine ⟨hv'.1.1, hv'.1.2, fun hh => hv'.2 (mem_union_left _ hh),
          fun hh => hv'.2 (mem_union_right _ hh)⟩
      -- the extended sequences
      refine ⟨Function.update c m cm, Function.update R m Rm, ?_⟩
      have hclt : ∀ i < m, Function.update c m cm i = c i :=
        fun i hi' => Function.update_of_ne (by omega) _ _
      have hRlt : ∀ i < m, Function.update R m Rm i = R i :=
        fun i hi' => Function.update_of_ne (by omega) _ _
      have hcm' : Function.update c m cm m = cm := Function.update_self _ _ _
      have hRm' : Function.update R m Rm m = Rm := Function.update_self _ _ _
      have hstar : ∀ i < m, star A (Function.update c m cm) (Function.update R m Rm) i =
          star A c R i := by
        intro i hi'
        simp only [star, hclt i hi', hRlt i hi']
      have hstarm : star A (Function.update c m cm) (Function.update R m Rm) m =
          (A m ∪ Rm).image (fun v => s(cm, v)) := by
        simp only [star, hcm', hRm']
      refine ⟨?_, ?_, ?_⟩
      · intro i hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · rw [hclt i hi', hRlt i hi']
          exact hg1 i hi'
        · rw [hcm', hRm']
          refine ⟨hcmW, fun v hv => (hRmN v hv).1, hRmcard, ?_⟩
          intro v hv
          rcases mem_union.mp hv with hv | hv
          · exact hcmAdj v hv
          · exact (hRmN v hv).2.1
      · intro i j hij hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [hstar i (by omega), hstar j hj]
          exact hg2 i j hij hj
        · rw [hstar i hij, hstarm, disjoint_left]
          intro e he1 he2
          have heU : e ∈ used A c R j := mem_biUnion.mpr ⟨i, mem_range.mpr hij, he1⟩
          obtain ⟨v, hv, rfl⟩ := mem_image.mp he2
          rcases mem_union.mp hv with hv | hv
          · apply hcmbad v hv
            rw [bad, mem_filter]
            refine ⟨mem_univ _, ?_⟩
            rw [Sym2.eq_swap]
            exact heU
          · apply (hRmN v hv).2.2.1
            rw [bad, mem_filter]
            exact ⟨mem_univ _, heU⟩
      · intro x
        have hcd : cd d (Function.update c m cm) (Function.update R m Rm) (m + 1) x =
            cd d c R m x + ((if x ∈ Rm then 1 else 0) + (if cm = x then d + 3 else 0)) := by
          unfold cd
          rw [sum_range_succ, hcm', hRm']
          congr 1
          apply sum_congr rfl
          intro i hi'
          rw [hclt i (mem_range.mp hi'), hRlt i (mem_range.mp hi')]
        rw [hcd]
        by_cases hx : x ∈ Rm ∨ cm = x
        · have hxB : x ∉ B := by
            rcases hx with hx | rfl
            · exact (hRmN x hx).2.2.2
            · exact hcmB
          have hx8 : 8 * cd d c R m x ≤ L := by
            by_contra hc
            exact hxB (by rw [hB, mem_filter]; exact ⟨mem_univ _, by omega⟩)
          have e1 : (if x ∈ Rm then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have e2 : (if cm = x then d + 3 else 0) ≤ d + 3 := by split_ifs <;> omega
          omega
        · simp only [not_or] at hx
          rw [if_neg hx.1, if_neg hx.2]
          have := hg3 x
          omega
  obtain ⟨c, R, hg1, hg2, _⟩ := key (n - 1) le_rfl
  exact ⟨c, R, hg1, fun i j hij hj => hg2 i j hij hj⟩

end OMA.P_Erdos743_R2H1R1H2

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1.H2 :=
  OMA.P_Erdos743_R2H1R1H2.solve
