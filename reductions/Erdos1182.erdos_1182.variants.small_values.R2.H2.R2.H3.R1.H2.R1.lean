/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1
import Mathlib

/-!
Split of the size-8 case of the order-eleven pattern by a least pair of vertices.

At least five vertices outside a largest independent set `I` (8 vertices) have at most 4 neighbours in
`I`, and two of them are non-adjacent. Among all such triples `(I, x, y)` take one of least key
`1000 (p + q) + p² + q² + 2 c`, where `p ≤ q` are the numbers of neighbours of `x`, `y` in `I` and `c`
is the number of common ones. The hypotheses are the ranges of that key.
-/

section
namespace Erdos1182SizeEightByKey

open SimpleGraph
open scoped Classical

private lemma no_common {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) {x y z : Fin 21}
    (hx : C.Adj x z) (hy : C.Adj y z) : ¬ C.Adj x y := by
  intro h
  exact hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h, hx, hy⟩)

/-- Outside vertices seeing more than half of `I` are pairwise non-adjacent. -/
private lemma high_indep {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) (I : Finset (Fin 21)) :
    C.IsIndepSet ((Finset.univ.filter fun x => I.card < 2 * (I.filter (C.Adj x)).card : Finset (Fin 21)) :
      Set (Fin 21)) := by
  intro x hx y hy _ hadj
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  have hne : ((I.filter (C.Adj x)) ∩ (I.filter (C.Adj y))).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
    have h2 : ((I.filter (C.Adj x)) ∪ (I.filter (C.Adj y))).card ≤ I.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  obtain ⟨z, hz⟩ := hne
  simp only [Finset.mem_inter, Finset.mem_filter] at hz
  exact no_common hC hz.1.2 hz.2.2 hadj

/-- At least `21 - 2a` vertices outside a maximum independent `a`-set see at most half of it. -/
private lemma many_low {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) {a : ℕ} {I : Finset (Fin 21)}
    (hI : (I.card = a ∧ C.IsIndepSet (I : Set (Fin 21)) ∧
        ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ a)) :
    21 ≤ 2 * a + (Finset.univ.filter fun x => x ∉ I ∧ 2 * (I.filter (C.Adj x)).card ≤ a).card := by
  have h1 := hI.2.2 _ (high_indep hC I)
  have h2 : (Finset.univ : Finset (Fin 21)) ⊆
      (I ∪ (Finset.univ.filter fun x => I.card < 2 * (I.filter (C.Adj x)).card)) ∪
        (Finset.univ.filter fun x => x ∉ I ∧ 2 * (I.filter (C.Adj x)).card ≤ a) := by
    intro x _
    have := hI.1
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x ∈ I
    · simp [hx]
    · by_cases h : I.card < 2 * (I.filter (C.Adj x)).card
      · simp [h]
      · right; exact ⟨hx, by omega⟩
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le (I ∪ (Finset.univ.filter fun x => I.card < 2 * (I.filter (C.Adj x)).card))
    (Finset.univ.filter fun x => x ∉ I ∧ 2 * (I.filter (C.Adj x)).card ≤ a)
  have h5 := Finset.card_union_le I (Finset.univ.filter fun x => I.card < 2 * (I.filter (C.Adj x)).card)
  have h6 := hI.1
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- The elementary bound `R(3, k) ≤ k (k + 1) / 2`, inside a finite set of vertices. -/
private lemma exists_indep {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) (k : ℕ) :
    ∀ S : Finset (Fin 21), k * (k + 1) / 2 ≤ S.card →
      ∃ J ⊆ S, J.card = k ∧ C.IsIndepSet (J : Set (Fin 21)) := by
  induction k with
  | zero => exact fun S _ => ⟨∅, by simp, rfl, by simp [SimpleGraph.IsIndepSet]⟩
  | succ k ih =>
    intro S hS
    have e : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring]
      exact Nat.add_mul_div_right _ _ (by norm_num)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    by_cases hd : k + 1 ≤ (S.filter (C.Adj v)).card
    · obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq hd
      refine ⟨J, hJ.trans (Finset.filter_subset _ _), hJc, fun x hx y hy _ => ?_⟩
      exact no_common hC (Finset.mem_filter.mp (hJ hx)).2.symm (Finset.mem_filter.mp (hJ hy)).2.symm
    · have h1 := Finset.card_filter_add_card_filter_not (s := S) (C.Adj v)
      have hvm : v ∈ S.filter (fun w => ¬ C.Adj v w) := by simp [hv]
      have h2 := Finset.card_erase_of_mem hvm
      obtain ⟨J, hJ, hJc, hJi⟩ := ih ((S.filter (fun w => ¬ C.Adj v w)).erase v) (by omega)
      have hvJ : v ∉ J := fun h => (Finset.mem_erase.mp (hJ h)).1 rfl
      have hJ' : ∀ x ∈ J, x ∈ S ∧ ¬ C.Adj v x := fun x hx => by
        simpa using (Finset.mem_erase.mp (hJ hx)).2
      refine ⟨insert v J, ?_, by rw [Finset.card_insert_of_notMem hvJ, hJc], ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (hJ' x hx).1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hx | hx <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx]; exact (hJ' y hy).2
        · rw [hy]; exact fun h => (hJ' x hx).2 h.symm
        · exact hJi hx hy hxy

private lemma exists_lowPair {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) {I : Finset (Fin 21)}
    (hI : (I.card = 8 ∧ C.IsIndepSet (I : Set (Fin 21)) ∧
        ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8)) : ∃ x y, (x ∉ I ∧ y ∉ I ∧ x ≠ y ∧ ¬ C.Adj x y ∧
        (I.filter (C.Adj x)).card ≤ 4 ∧ (I.filter (C.Adj y)).card ≤ 4) := by
  have h := many_low hC hI
  obtain ⟨J, hJ, hJc, hJi⟩ := exists_indep hC 2
    (Finset.univ.filter fun x => x ∉ I ∧ 2 * (I.filter (C.Adj x)).card ≤ 8) (by omega)
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hJc
  have hx := hJ (Finset.mem_insert_self x {y})
  have hy := hJ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact ⟨x, y, hx.1, hy.1, hxy, hJi (by simp) (by simp) hxy, by omega, by omega⟩

/-- A pair as above for which a given quantity `φ` is least. -/
private lemma exists_min_pair {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (φ : Finset (Fin 21) → Fin 21 → Fin 21 → ℕ) {I₀ : Finset (Fin 21)} (hI₀ : (I₀.card = 8 ∧ C.IsIndepSet (I₀ : Set (Fin 21)) ∧
        ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8)) :
    ∃ (I : Finset (Fin 21)) (x y : Fin 21), (I.card = 8 ∧ C.IsIndepSet (I : Set (Fin 21)) ∧
        ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) ∧ (x ∉ I ∧ y ∉ I ∧ x ≠ y ∧ ¬ C.Adj x y ∧
        (I.filter (C.Adj x)).card ≤ 4 ∧ (I.filter (C.Adj y)).card ≤ 4) ∧
      ∀ (I' : Finset (Fin 21)) (x' y' : Fin 21), (I'.card = 8 ∧ C.IsIndepSet (I' : Set (Fin 21)) ∧
        ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) → (x' ∉ I' ∧ y' ∉ I' ∧ x' ≠ y' ∧ ¬ C.Adj x' y' ∧
        (I'.filter (C.Adj x')).card ≤ 4 ∧ (I'.filter (C.Adj y')).card ≤ 4) → φ I x y ≤ φ I' x' y' := by
  obtain ⟨x₀, y₀, h₀⟩ := exists_lowPair hC hI₀
  have hne : ∃ (n : ℕ) (I : Finset (Fin 21)) (x y : Fin 21), (I.card = 8 ∧ C.IsIndepSet (I : Set (Fin 21)) ∧
        ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) ∧ (x ∉ I ∧ y ∉ I ∧ x ≠ y ∧ ¬ C.Adj x y ∧
        (I.filter (C.Adj x)).card ≤ 4 ∧ (I.filter (C.Adj y)).card ≤ 4) ∧ φ I x y = n :=
    ⟨_, I₀, x₀, y₀, hI₀, h₀, rfl⟩
  obtain ⟨I, x, y, hI, hL, hk⟩ := Nat.find_spec hne
  refine ⟨I, x, y, hI, hL, fun I' x' y' h1 h2 => ?_⟩
  rw [hk]
  exact Nat.find_min' hne ⟨I', x', y', h1, h2, rfl⟩

end Erdos1182SizeEightByKey
end

section
/-!
### A resolution checker for triangle-free graphs: soundness

**In words** (theorem `sound`). Let `C` be a triangle-free graph on `n` vertices in which any ed non-adjacent vertices have
a common neighbour. A *state* is a list of facts about vertices named `0, …, n - 1`: some pairs are edges, some are
non-edges, some vertices have a given colour, some side conditions hold. A state is *impossible* if no naming of the
vertices of `C` makes it true. If the states `S` are impossible and the checker accepts the certificate `cs` with the final
states `rs`, then the states `rs` are impossible.

**To use it.** A forbidden pattern is a state, so patterns are data: put them into `S`. `template_imp`, `indep_imp` and
`pattern_imp` prove them impossible from the absence of the template, of an independent `k`-set, or of such vertices.
Facts that only hold in some cases enter in the same way, with a side condition: the state consisting of the pattern and side condition `p`
is impossible as soon as `F p` rules out the pattern, and `p` then stays visible in every state derived from it.

**No definitions.** The functions are variables, given by their defining equations, so that this text can stand in a file
where only lemmas are allowed. `Defs.lean` has functions that satisfy the equations by `rfl` and are fast in the kernel.
-/

namespace DagSound

/-! #### Numbers as sets of facts. Position `n * x + y` (with `x, y < n`) determines `x` and `y`. -/

lemma idx {n x y a b : ℕ} (hy : y < n) (hb : b < n) (h : n * x + y = n * a + b) : x = a ∧ y = b := by
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  have hn : 0 < n := by omega
  simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hb, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hb] at h1 h2
  exact ⟨by omega, h2⟩

lemma idx_lt {n x y m : ℕ} (hx : x < m) (hy : y < n) : n * x + y < n * m := by
  have := Nat.mul_le_mul_left n (show x + 1 ≤ m from hx)
  rw [Nat.mul_add, Nat.mul_one] at this; omega

lemma lor_bit {a b i : ℕ} : (a ||| b).testBit i = true ↔ a.testBit i = true ∨ b.testBit i = true := by
  rw [Nat.testBit_lor, Bool.or_eq_true]

lemma no_bit {n : ℕ} {no : ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a)) {a b i : ℕ} :
    (no a b).testBit i = true ↔ i = n * a + b ∨ i = n * b + a := by
  rw [hno, lor_bit, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, eq_comm, @eq_comm _ (n * b + a)]

lemma shl_bit {J a i : ℕ} : (J <<< a).testBit i = true ↔ ∃ j, i = a + j ∧ J.testBit j = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨i - a, by omega, h.2⟩, fun ⟨j, e, h⟩ => ⟨by omega, by rwa [e, Nat.add_sub_cancel_left]⟩⟩

lemma ed_bit {n q : ℕ} {no ed : ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) {a b i : ℕ} :
    (ed a b).testBit i = true ↔ i = q + (n * a + b) ∨ i = q + (n * b + a) := by
  rw [hed, shl_bit]
  constructor
  · rintro ⟨j, rfl, h⟩
    rcases (no_bit hno).mp h with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨_, rfl, (no_bit hno).mpr (Or.inl rfl)⟩
    · exact ⟨_, rfl, (no_bit hno).mpr (Or.inr rfl)⟩

lemma clr_bit {clr : ℕ → ℕ → ℕ} (hclr : ∀ J d, clr J d = J ^^^ (J &&& d)) {J d i : ℕ}
    (h : J.testBit i = true) (hd : ¬ d.testBit i = true) : (clr J d).testBit i = true := by
  rw [Bool.not_eq_true] at hd
  rw [hclr, Nat.testBit_xor, Nat.testBit_and, h, hd]; rfl

lemma clr_sub {clr : ℕ → ℕ → ℕ} (hclr : ∀ J d, clr J d = J ^^^ (J &&& d)) {J d i : ℕ}
    (h : (clr J d).testBit i = true) : J.testBit i = true := by
  rw [hclr, Nat.testBit_xor, Nat.testBit_and] at h
  cases hJ : J.testBit i
  · rw [hJ] at h; cases h
  · rfl

/-! #### The rules. `X` is a set of worlds (ways to label the graph by `0, …, n - 1`); `L f i` says that fact number `i`
holds in the world `f`. A state `J` is impossible, `Imp J`, if in every world one of its facts fails. -/

lemma res_imp {X : Type} {L : X → ℕ → Prop} {n q : ℕ}
    (hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))))
    (hY : ∀ f, ∀ x < n, ∀ y < n, L f (q + (n * x + y)) → L f (q + (n * y + x)))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    {no ed clr : ℕ → ℕ → ℕ} {res : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) (hclr : ∀ J d, clr J d = J ^^^ (J &&& d))
    (hres : ∀ t u a b, res t u a b = clr t (no a b) ||| clr u (ed a b))
    {t u a b : ℕ} (ht : Imp t) (hu : Imp u) (ha : a < n) (hb : b < n) : Imp (res t u a b) := by
  refine (hI _).mpr fun f => ?_
  by_contra hc
  push Not at hc
  rw [hres] at hc
  obtain ⟨i, hi, hin⟩ := (hI t).mp ht f
  obtain ⟨j, hj, hjn⟩ := (hI u).mp hu f
  have h1 : (no a b).testBit i = true := by
    by_contra h; exact hin (hc i (lor_bit.mpr (Or.inl (clr_bit hclr hi h))))
  have h2 : (ed a b).testBit j = true := by
    by_contra h; exact hjn (hc j (lor_bit.mpr (Or.inr (clr_bit hclr hj h))))
  have h3 : L f (q + (n * a + b)) := by
    rcases (no_bit hno).mp h1 with rfl | rfl
    · rwa [hN f a ha b hb, not_not] at hin
    · rw [hN f b hb a ha, not_not] at hin; exact hY f b hb a ha hin
  rcases (ed_bit hno hed).mp h2 with rfl | rfl
  · exact hjn h3
  · exact hjn (hY f a ha b hb h3)

lemma conv_imp {X : Type} {L : X → ℕ → Prop} {n q : ℕ}
    (hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))))
    (hT : ∀ f, ∀ x < n, ∀ y < n, ∀ z < n,
      L f (q + (n * x + y)) → L f (q + (n * x + z)) → ¬ L f (q + (n * y + z)))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    {no ed clr : ℕ → ℕ → ℕ} {conv : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) (hclr : ∀ J d, clr J d = J ^^^ (J &&& d))
    (hconv : ∀ J x y z, conv J x y z = clr J (no y z) ||| ed x y ||| ed x z)
    {J x y z : ℕ} (hJ : Imp J) (hx : x < n) (hy : y < n) (hz : z < n) : Imp (conv J x y z) := by
  refine (hI _).mpr fun f => ?_
  by_contra hc
  push Not at hc
  rw [hconv] at hc
  have hxy : L f (q + (n * x + y)) := hc _ (lor_bit.mpr (Or.inl (lor_bit.mpr (Or.inr
    ((ed_bit hno hed).mpr (Or.inl rfl))))))
  have hxz : L f (q + (n * x + z)) := hc _ (lor_bit.mpr (Or.inr ((ed_bit hno hed).mpr (Or.inl rfl))))
  obtain ⟨i, hi, hin⟩ := (hI J).mp hJ f
  have h1 : (no y z).testBit i = true := by
    by_contra h; exact hin (hc i (lor_bit.mpr (Or.inl (lor_bit.mpr (Or.inl (clr_bit hclr hi h))))))
  rcases (no_bit hno).mp h1 with rfl | rfl
  · exact hin ((hN f y hy z hz).mpr (hT f x hx y hy z hz hxy hxz))
  · exact hin ((hN f z hz y hy).mpr (hT f x hx z hz y hy hxz hxy))

lemma auto_imp {X : Type} {L : X → ℕ → Prop} {n q w : ℕ} (hq : q = n * n) (hw : w = 2 ^ n)
    (hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))))
    (hY : ∀ f, ∀ x < n, ∀ y < n, L f (q + (n * x + y)) → L f (q + (n * y + x)))
    (hT : ∀ f, ∀ x < n, ∀ y < n, ∀ z < n,
      L f (q + (n * x + y)) → L f (q + (n * x + z)) → ¬ L f (q + (n * y + z)))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    {no ed clr : ℕ → ℕ → ℕ} {auto : ℕ → ℕ → ℕ → ℕ} {colE : ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) (hclr : ∀ J d, clr J d = J ^^^ (J &&& d))
    (hcolE : ∀ i, colE.testBit i = true → ∃ z < n, i = n * z)
    (hauto : ∀ x y J, auto x y J =
      clr J ((((J >>> (q + n * x)) &&& (J >>> (n * y))) % w) <<< (n * y) |||
        ((J >>> (q + x)) &&& (J >>> y) &&& colE) <<< y) ||| ed x y)
    {J x y : ℕ} (hJ : Imp J) (hx : x < n) (hy : y < n) : Imp (auto x y J) := by
  refine (hI _).mpr fun f => ?_
  by_contra hc
  push Not at hc
  rw [hauto] at hc
  have hxy : L f (q + (n * x + y)) := hc _ (lor_bit.mpr (Or.inr ((ed_bit hno hed).mpr (Or.inl rfl))))
  -- the facts that are removed
  have hr : ∀ i, ((((J >>> (q + n * x)) &&& (J >>> (n * y))) % w) <<< (n * y) |||
        ((J >>> (q + x)) &&& (J >>> y) &&& colE) <<< y).testBit i = true →
      ∃ z < n, (i = n * y + z ∧ J.testBit (q + (n * x + z)) = true) ∨
        (i = n * z + y ∧ J.testBit (q + (n * z + x)) = true) := by
    intro i h1
    rcases lor_bit.mp h1 with h1 | h1
    · obtain ⟨z, rfl, h⟩ := shl_bit.mp h1
      rw [hw, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and,
        Bool.and_eq_true, Nat.testBit_shiftRight, Nat.add_assoc] at h
      exact ⟨z, h.1, Or.inl ⟨rfl, h.2.1⟩⟩
    · obtain ⟨j, rfl, h⟩ := shl_bit.mp h1
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
        Nat.testBit_shiftRight] at h
      obtain ⟨z, hz, rfl⟩ := hcolE j h.2
      exact ⟨z, hz, Or.inr ⟨Nat.add_comm _ _, by rw [Nat.add_comm (n * z), ← Nat.add_assoc]; exact h.1.1⟩⟩
  -- edges of `J` are kept
  have he : ∀ a b, J.testBit (q + (n * a + b)) = true → L f (q + (n * a + b)) := by
    intro a b h
    refine hc _ (lor_bit.mpr (Or.inl (clr_bit hclr h fun h' => ?_)))
    obtain ⟨z, hz, ⟨e, -⟩ | ⟨e, -⟩⟩ := hr _ h'
    · have := idx_lt hy hz; omega
    · have := idx_lt hz hy; omega
  obtain ⟨i, hi, hin⟩ := (hI J).mp hJ f
  by_cases h1 : ((((J >>> (q + n * x)) &&& (J >>> (n * y))) % w) <<< (n * y) |||
        ((J >>> (q + x)) &&& (J >>> y) &&& colE) <<< y).testBit i = true
  · obtain ⟨z, hz, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := hr _ h1
    · exact hin ((hN f y hy z hz).mpr (hT f x hx y hy z hz hxy (he x z h)))
    · exact hin ((hN f z hz y hy).mpr (hT f x hx z hz y hy (hY f z hz x hx (he z x h)) hxy))
  · exact hin (hc i (lor_bit.mpr (Or.inl (clr_bit hclr hi h1))))

/-! #### Relabelling -/

lemma dsw_bit {dsw : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hdsw : ∀ m a b J, dsw m a b J = J ^^^
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< a ^^^ (((J >>> a) ^^^ (J >>> b)) &&& m) <<< b))
    {m a b J : ℕ} (hd : ∀ i j, m.testBit i = true → m.testBit j = true → a + i ≠ b + j) :
    (∀ j, m.testBit j = true → (dsw m a b J).testBit (a + j) = J.testBit (b + j) ∧
      (dsw m a b J).testBit (b + j) = J.testBit (a + j)) ∧
    ∀ i, (∀ j, m.testBit j = true → i ≠ a + j ∧ i ≠ b + j) → (dsw m a b J).testBit i = J.testBit i := by
  have gen : ∀ D c i : ℕ, (D <<< c).testBit i = (decide (c ≤ i) && D.testBit (i - c)) := fun D c i => by
    rw [Nat.testBit_shiftLeft]
  have off : ∀ c i, (∀ j, m.testBit j = true → i ≠ c + j) →
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< c).testBit i = false := by
    intro c i h
    by_contra hne
    obtain ⟨j, e, hj⟩ := shl_bit.mp (Bool.not_eq_false _ ▸ hne)
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact h j hj.2 e
  have on : ∀ c j, m.testBit j = true → ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< c).testBit (c + j) =
      (J.testBit (a + j) ^^ J.testBit (b + j)) := by
    intro c j hj
    rw [gen, Nat.add_sub_cancel_left, Nat.testBit_and, hj, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight]; simp
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [hdsw, Nat.testBit_xor, Nat.testBit_xor, on a j hj, off b _ fun k hk => hd j k hj hk]
    cases J.testBit (a + j) <;> cases J.testBit (b + j) <;> rfl
  · rw [hdsw, Nat.testBit_xor, Nat.testBit_xor, on b j hj, off a _ fun k hk => (hd k j hk hj).symm]
    cases J.testBit (a + j) <;> cases J.testBit (b + j) <;> rfl
  · rw [hdsw, Nat.testBit_xor, Nat.testBit_xor, off a _ fun k hk => (hi k hk).1,
      off b _ fun k hk => (hi k hk).2]; simp

lemma swap_lt {n a b x : ℕ} (ha : a < n) (hb : b < n) (hx : x < n) : Equiv.swap a b x < n := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

/-- Every fact number is a non-edge, an edge, a colour or a side condition. -/
lemma kinds {n q r : ℕ} (hq : q = n * n) (i : ℕ) : (∃ x < n, ∃ y < n, i = n * x + y) ∨
    (∃ x < n, ∃ y < n, i = q + (n * x + y)) ∨ (∃ p < r, ∃ y < n, i = 2 * q + (n * p + y)) ∨
      ∃ p, i = 2 * q + n * r + p := by
  have key : ∀ m j, j < n * m → ∃ x < m, ∃ y < n, j = n * x + y := by
    intro m j h
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    exact ⟨j / n, Nat.div_lt_of_lt_mul h, j % n, Nat.mod_lt _ hn, (Nat.div_add_mod j n).symm⟩
  by_cases h1 : i < q
  · exact Or.inl (key n i (hq ▸ h1))
  by_cases h2 : i < 2 * q
  · obtain ⟨x, hx, y, hy, e⟩ := key n (i - q) (by omega)
    exact Or.inr (Or.inl ⟨x, hx, y, hy, by omega⟩)
  by_cases h3 : i < 2 * q + n * r
  · obtain ⟨x, hx, y, hy, e⟩ := key r (i - 2 * q) (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i - (2 * q + n * r), by omega⟩))

lemma swp_bit {n q r rowM colM : ℕ} (hq : q = n * n)
    (hrowM : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n))
    (hcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R)
    {dsw : ℕ → ℕ → ℕ → ℕ → ℕ} {swp : ℕ → ℕ → ℕ → ℕ}
    (hdsw : ∀ m a b J, dsw m a b J = J ^^^
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< a ^^^ (((J >>> a) ^^^ (J >>> b)) &&& m) <<< b))
    (hswp : ∀ a b J, swp a b J =
      bif Nat.beq a b then J else dsw colM a b (dsw rowM (n * a) (n * b) J))
    {a b : ℕ} (ha : a < n) (hb : b < n) (J : ℕ) :
    (∀ x < n, ∀ y < n, (swp a b J).testBit (n * Equiv.swap a b x + Equiv.swap a b y) =
      J.testBit (n * x + y)) ∧
    (∀ x < n, ∀ y < n, (swp a b J).testBit (q + (n * Equiv.swap a b x + Equiv.swap a b y)) =
      J.testBit (q + (n * x + y))) ∧
    (∀ p < r, ∀ y < n, (swp a b J).testBit (2 * q + (n * p + Equiv.swap a b y)) =
      J.testBit (2 * q + (n * p + y))) ∧
    ∀ p, (swp a b J).testBit (2 * q + n * r + p) = J.testBit (2 * q + n * r + p) := by
  by_cases hab : a = b
  · subst hab; simp [hswp]
  have hbeq : Nat.beq a b = false := by
    rw [Bool.eq_false_iff]; exact fun e => hab (Nat.beq_eq.mp e)
  -- columns
  have col := dsw_bit hdsw (m := colM) (a := a) (b := b) (J := dsw rowM (n * a) (n * b) J) (by
    intro i j hi hj e
    obtain ⟨R, -, rfl⟩ := (hcolM i).mp hi
    obtain ⟨R', -, rfl⟩ := (hcolM j).mp hj
    exact hab (idx ha hb (x := R) (a := R') (by omega)).2)
  have c1 : ∀ R < 2 * n + r, ∀ y < n, (swp a b J).testBit (n * R + Equiv.swap a b y) =
      (dsw rowM (n * a) (n * b) J).testBit (n * R + y) := by
    intro R hR y hy
    rw [hswp, hbeq, cond_false]
    have hm := (hcolM (n * R)).mpr ⟨R, hR, rfl⟩
    by_cases h1 : y = a
    · subst h1; rw [Equiv.swap_apply_left, Nat.add_comm _ b, Nat.add_comm _ y]; exact (col.1 _ hm).2
    by_cases h2 : y = b
    · subst h2; rw [Equiv.swap_apply_right, Nat.add_comm _ a, Nat.add_comm _ y]; exact (col.1 _ hm).1
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine col.2 _ fun j hj => ?_
    obtain ⟨R', -, rfl⟩ := (hcolM j).mp hj
    exact ⟨fun e => h1 (idx hy ha (x := R) (a := R') (by omega)).2,
      fun e => h2 (idx hy hb (x := R) (a := R') (by omega)).2⟩
  -- rows
  have la : ∀ {c y : ℕ}, c < n → y < n → n * c + y < q := fun hc hy => hq ▸ idx_lt hc hy
  have row := dsw_bit hdsw (m := rowM) (a := n * a) (b := n * b) (J := J) (by
    intro i j hi hj e
    rcases (hrowM i).mp hi with hi | hi <;> rcases (hrowM j).mp hj with hj | hj
    · exact hab (idx hi hj e).1
    · have := la ha hi; omega
    · have := la hb hj; omega
    · exact hab (idx (x := a) (y := i - q) (a := b) (b := j - q) (n := n) (by omega) (by omega)
        (by omega)).1)
  have r1 : ∀ h, h = 0 ∨ h = q → ∀ x < n, ∀ y < n,
      (dsw rowM (n * a) (n * b) J).testBit (h + (n * Equiv.swap a b x + y)) =
        J.testBit (h + (n * x + y)) := by
    intro h hh x hx y hy
    have hm : rowM.testBit (h + y) = true := (hrowM _).mpr (by omega)
    by_cases h1 : x = a
    · subst h1; rw [Equiv.swap_apply_left, Nat.add_left_comm, Nat.add_left_comm h]; exact (row.1 _ hm).2
    by_cases h2 : x = b
    · subst h2; rw [Equiv.swap_apply_right, Nat.add_left_comm, Nat.add_left_comm h]; exact (row.1 _ hm).1
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine row.2 _ fun j hj => ?_
    have hxy := la hx hy
    have key : ∀ c < n, x ≠ c → h + (n * x + y) ≠ n * c + j := by
      intro c hc hne e
      rcases (hrowM j).mp hj with hj | hj
      · have := la hc hj
        exact hne (idx (x := x) (a := c) hy hj (by omega)).1
      · have := la hc (show j - q < n by omega)
        exact hne (idx (x := x) (y := y) (a := c) (b := j - q) (n := n) hy (by omega) (by omega)).1
    exact ⟨key a ha h1, key b hb h2⟩
  have r2 : ∀ i, 2 * q ≤ i → (dsw rowM (n * a) (n * b) J).testBit i = J.testBit i := by
    intro i hi
    refine row.2 _ fun j hj => ?_
    have key : ∀ c < n, n * c + j < 2 * q := by
      intro c hc
      rcases (hrowM j).mp hj with hj | hj
      · have := la hc hj; omega
      · have := la hc (show j - q < n by omega); omega
    exact ⟨by have := key a ha; omega, by have := key b hb; omega⟩
  have hr : n * (2 * n + r) = 2 * q + n * r := by rw [hq]; ring
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun p hp y hy => ?_, fun p => ?_⟩
  · rw [c1 _ (by have := swap_lt ha hb hx; omega) y hy]
    simpa using r1 0 (Or.inl rfl) x hx y hy
  · have e : ∀ x y, q + (n * x + y) = n * (n + x) + y := fun x y => by rw [hq]; ring
    rw [e, c1 _ (by have := swap_lt ha hb hx; omega) y hy, ← e]
    exact r1 q (Or.inr rfl) x hx y hy
  · have e : ∀ x y, 2 * q + (n * x + y) = n * (2 * n + x) + y := fun x y => by rw [hq]; ring
    rw [e, c1 _ (by omega) y hy, ← e]
    exact r2 _ (by omega)
  · rw [hswp, hbeq, cond_false, col.2, r2 _ (by omega)]
    intro j hj
    obtain ⟨R, hR, rfl⟩ := (hcolM j).mp hj
    have := idx_lt hR ha; have := idx_lt hR hb
    omega

lemma swp_imp {X : Type} {L : X → ℕ → Prop} {n q r rowM colM : ℕ} (hq : q = n * n)
    (hW : ∀ f, ∀ a < n, ∀ b < n, ∃ g,
      (∀ x < n, ∀ y < n, L f (n * Equiv.swap a b x + Equiv.swap a b y) → L g (n * x + y)) ∧
      (∀ x < n, ∀ y < n, L f (q + (n * Equiv.swap a b x + Equiv.swap a b y)) → L g (q + (n * x + y))) ∧
      (∀ p < r, ∀ y < n, L f (2 * q + (n * p + Equiv.swap a b y)) → L g (2 * q + (n * p + y))) ∧
      ∀ p, L f (2 * q + n * r + p) → L g (2 * q + n * r + p))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    (hrowM : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n))
    (hcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R)
    {dsw : ℕ → ℕ → ℕ → ℕ → ℕ} {swp : ℕ → ℕ → ℕ → ℕ}
    (hdsw : ∀ m a b J, dsw m a b J = J ^^^
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< a ^^^ (((J >>> a) ^^^ (J >>> b)) &&& m) <<< b))
    (hswp : ∀ a b J, swp a b J =
      bif Nat.beq a b then J else dsw colM a b (dsw rowM (n * a) (n * b) J))
    {J a b : ℕ} (hJ : Imp J) (ha : a < n) (hb : b < n) : Imp (swp a b J) := by
  refine (hI _).mpr fun f => ?_
  obtain ⟨g, g1, g2, g3, g4⟩ := hW f a ha b hb
  obtain ⟨b1, b2, b3, b4⟩ := swp_bit hq hrowM hcolM hdsw hswp ha hb J
  obtain ⟨i, hi, hin⟩ := (hI J).mp hJ g
  rcases kinds (r := r) hq i with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ | ⟨p, hp, y, hy, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, (b1 x hx y hy).trans hi, fun h => hin (g1 x hx y hy h)⟩
  · exact ⟨_, (b2 x hx y hy).trans hi, fun h => hin (g2 x hx y hy h)⟩
  · exact ⟨_, (b3 p hp y hy).trans hi, fun h => hin (g3 p hp y hy h)⟩
  · exact ⟨_, (b4 p).trans hi, fun h => hin (g4 p h)⟩

/-! #### The common-neighbour rule -/

lemma clean_spec {n q r rowM colM : ℕ} (hq : q = n * n)
    (hrowM : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n))
    (hcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R) {clean : ℕ → ℕ → Bool}
    (hclean : ∀ J z, clean J z =
      (Nat.beq ((J >>> (n * z)) &&& rowM) 0 && Nat.beq ((J >>> z) &&& colM) 0))
    {J z : ℕ} (h : clean J z = true) :
    (∀ x < n, ∀ y < n, J.testBit (n * x + y) = true → x ≠ z ∧ y ≠ z) ∧
    (∀ x < n, ∀ y < n, J.testBit (q + (n * x + y)) = true → x ≠ z ∧ y ≠ z) ∧
    ∀ p < r, ∀ y < n, J.testBit (2 * q + (n * p + y)) = true → y ≠ z := by
  rw [hclean, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  have hr : ∀ j, rowM.testBit j = true → J.testBit (n * z + j) = true → False := by
    intro j h1 h2
    have := congrArg (Nat.testBit · j) h.1
    simp [Nat.testBit_and, Nat.testBit_shiftRight, h1, h2] at this
  have hc : ∀ R < 2 * n + r, J.testBit (n * R + z) = true → False := by
    intro R hR h2
    have h1 := (hcolM (n * R)).mpr ⟨R, hR, rfl⟩
    rw [Nat.add_comm] at h2
    have := congrArg (Nat.testBit · (n * R)) h.2
    simp [Nat.testBit_and, Nat.testBit_shiftRight, h1, h2] at this
  refine ⟨fun x hx y hy hb => ⟨?_, ?_⟩, fun x hx y hy hb => ⟨?_, ?_⟩, fun p hp y hy hb => ?_⟩
  · rintro rfl; exact hr y ((hrowM _).mpr (Or.inl hy)) hb
  · rintro rfl; exact hc x (by omega) hb
  · rintro rfl
    exact hr (q + y) ((hrowM _).mpr (Or.inr (by omega))) (by rw [Nat.add_left_comm]; exact hb)
  · rintro rfl; exact hc (n + x) (by omega) (by rw [show n * (n + x) + y = q + (n * x + y) by rw [hq]; ring]; exact hb)
  · rintro rfl
    exact hc (2 * n + p) (by omega) (by rw [show n * (2 * n + p) + y = 2 * q + (n * p + y) by rw [hq]; ring]; exact hb)

/-- `u` refutes the edges `a w`, `b w`, and says nothing else about `w`. If `R` contains the rest `J` of `u` and the
non-edge `a b`, and makes every vertex other than `a`, `b` a non-neighbour of `a` or `b` or unknown to `J`, then `R` is
impossible: otherwise relabel by exchanging `w` with a common neighbour of `a` and `b`. -/
lemma common_imp {X : Type} {L : X → ℕ → Prop} {n q r rowM colM : ℕ} (hq : q = n * n)
    (hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))))
    (hY : ∀ f, ∀ x < n, ∀ y < n, L f (q + (n * x + y)) → L f (q + (n * y + x)))
    (hT : ∀ f, ∀ x < n, ∀ y < n, ∀ z < n,
      L f (q + (n * x + y)) → L f (q + (n * x + z)) → ¬ L f (q + (n * y + z)))
    (hM : ∀ f, ∀ a < n, ∀ b < n, a ≠ b → ¬ L f (q + (n * a + b)) →
      ∃ w < n, L f (q + (n * a + w)) ∧ L f (q + (n * b + w)))
    (hW : ∀ f, ∀ a < n, ∀ b < n, ∃ g,
      (∀ x < n, ∀ y < n, L f (n * Equiv.swap a b x + Equiv.swap a b y) → L g (n * x + y)) ∧
      (∀ x < n, ∀ y < n, L f (q + (n * Equiv.swap a b x + Equiv.swap a b y)) → L g (q + (n * x + y))) ∧
      (∀ p < r, ∀ y < n, L f (2 * q + (n * p + Equiv.swap a b y)) → L g (2 * q + (n * p + y))) ∧
      ∀ p, L f (2 * q + n * r + p) → L g (2 * q + n * r + p))
    {Imp : ℕ → Prop} (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i)
    (hrowM : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n))
    (hcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R) {clean : ℕ → ℕ → Bool}
    (hclean : ∀ J z, clean J z =
      (Nat.beq ((J >>> (n * z)) &&& rowM) 0 && Nat.beq ((J >>> z) &&& colM) 0))
    {no ed clr : ℕ → ℕ → ℕ} (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (hed : ∀ a b, ed a b = no a b <<< q) (hclr : ∀ J d, clr J d = J ^^^ (J &&& d))
    {u a b w R : ℕ} (hu : Imp u) (ha : a < n) (hb : b < n) (hw : w < n)
    (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w)
    (hcw : clean (clr (clr u (ed a w)) (ed b w)) w = true)
    (h1 : ∀ i, (clr (clr u (ed a w)) (ed b w) ||| no a b).testBit i = true → R.testBit i = true)
    (h2 : ∀ z < n, R.testBit (n * a + z) = true ∨ R.testBit (n * b + z) = true ∨
      clean (clr (clr u (ed a w)) (ed b w)) z = true ∨ z = a ∨ z = b) : Imp R := by
  refine (hI _).mpr fun f => ?_
  by_contra hc
  push Not at hc
  have irr : ∀ x < n, ¬ L f (q + (n * x + x)) := fun x hx h => hT f x hx x hx x hx h h h
  have hnab := (hN f a ha b hb).mp (hc _ (h1 _ (lor_bit.mpr (Or.inr ((no_bit hno).mpr (Or.inl rfl))))))
  obtain ⟨w', hw', e1, e2⟩ := hM f a ha b hb hab hnab
  have haw' : a ≠ w' := by rintro rfl; exact irr a ha e1
  have hbw' : b ≠ w' := by rintro rfl; exact irr b hb e2
  have hcw' : clean (clr (clr u (ed a w)) (ed b w)) w' = true := by
    rcases h2 w' hw' with h | h | h | h | h
    · exact absurd e1 ((hN f a ha w' hw').mp (hc _ h))
    · exact absurd e2 ((hN f b hb w' hw').mp (hc _ h))
    · exact h
    · exact absurd h.symm haw'
    · exact absurd h.symm hbw'
  have s1 := clean_spec hq hrowM hcolM hclean hcw
  have s2 := clean_spec hq hrowM hcolM hclean hcw'
  have ta : Equiv.swap w w' a = a := Equiv.swap_apply_of_ne_of_ne haw haw'
  have tb : Equiv.swap w w' b = b := Equiv.swap_apply_of_ne_of_ne hbw hbw'
  have tw : Equiv.swap w w' w = w' := Equiv.swap_apply_left _ _
  obtain ⟨g, g1, g2, g3, g4⟩ := hW f w hw w' hw'
  obtain ⟨i, hi, hin⟩ := (hI u).mp hu g
  by_cases k1 : (ed a w).testBit i = true
  · rcases (ed_bit hno hed).mp k1 with rfl | rfl
    · exact hin (g2 a ha w hw (by rw [ta, tw]; exact e1))
    · exact hin (g2 w hw a ha (by rw [ta, tw]; exact hY f a ha w' hw' e1))
  by_cases k2 : (ed b w).testBit i = true
  · rcases (ed_bit hno hed).mp k2 with rfl | rfl
    · exact hin (g2 b hb w hw (by rw [tb, tw]; exact e2))
    · exact hin (g2 w hw b hb (by rw [tb, tw]; exact hY f b hb w' hw' e2))
  have hJ := clr_bit hclr (clr_bit hclr hi k1) k2
  have hL := hc _ (h1 _ (lor_bit.mpr (Or.inl hJ)))
  have fx : ∀ {x}, x ≠ w → x ≠ w' → Equiv.swap w w' x = x := Equiv.swap_apply_of_ne_of_ne
  rcases kinds (r := r) hq i with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ | ⟨p, hp, y, hy, rfl⟩ | ⟨p, rfl⟩
  · have c1 := s1.1 x hx y hy hJ; have c2 := s2.1 x hx y hy hJ
    exact hin (g1 x hx y hy (by rwa [fx c1.1 c2.1, fx c1.2 c2.2]))
  · have c1 := s1.2.1 x hx y hy hJ; have c2 := s2.2.1 x hx y hy hJ
    exact hin (g2 x hx y hy (by rwa [fx c1.1 c2.1, fx c1.2 c2.2]))
  · have c1 := s1.2.2 p hp y hy hJ; have c2 := s2.2.2 p hp y hy hJ
    exact hin (g3 p hp y hy (by rwa [fx c1 c2]))
  · exact hin (g4 p hL)

/-! #### The interpreter. Each function passes its result to a continuation `k`; `G` is any statement that follows once a
continuation accepts, provided it was given impossible states only. -/

lemma force_spec {force : ℕ → (ℕ → Bool) → Bool} (h0 : ∀ k, force 0 k = k 0)
    (h1 : ∀ m k, force (m + 1) k = k (m + 1)) : ∀ N k, force N k = k N
  | 0, k => h0 k
  | m + 1, k => h1 m k

lemma relab_ok {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {swp : ℕ → ℕ → ℕ → ℕ}
    (hswp : ∀ {J a b}, Imp J → a < n → b < n → Imp (swp a b J))
    {relab : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (h0 : ∀ r c J k, relab r 0 c J k = k c J)
    (h1 : ∀ r i c J k, relab r (i + 1) c J k = read r c fun g c => bif Nat.beq g 0 then
      read (n - i) c fun d c => force (swp i (i + d) J) fun J => relab r i c J k else relab r i c J k)
    (r : ℕ) {k : ℕ → ℕ → Bool} (hk : ∀ c J, Imp J → k c J = true → G) :
    ∀ m ≤ n, ∀ c J, Imp J → relab r m c J k = true → G := by
  intro m
  induction m with
  | zero => intro _ c J hJ h; rw [h0] at h; exact hk c J hJ h
  | succ i ih =>
    intro hm c J hJ h
    rw [h1, hread] at h
    cases hg : Nat.beq (c % r) 0 <;> rw [hg] at h
    · exact ih (by omega) _ _ hJ h
    · rw [cond_true, hread, hforce] at h
      have := Nat.mod_lt (c / r) (show 0 < n - i by omega)
      exact ih (by omega) _ _ (hswp hJ (by omega) (by omega)) h

lemma get_ok {Imp : ℕ → Prop} {G : Prop} {get : BinaryTree ℕ → ℕ → (ℕ → Bool) → Bool}
    {Ok : BinaryTree ℕ → Prop} (hOk : ∀ s a b, Ok (.node s a b) → Imp s ∧ Ok a ∧ Ok b)
    (h0 : ∀ i k, get .nil i k = false)
    (h1 : ∀ s a b i k, get (.node s a b) i k = bif Nat.beq i 0 then k s else
      bif Nat.beq (i % 2) 0 then get b (i / 2 - 1) k else get a (i / 2) k)
    {k : ℕ → Bool} (hk : ∀ J, Imp J → k J = true → G) :
    ∀ t, Ok t → ∀ i, get t i k = true → G := by
  intro t
  induction t with
  | nil => intro _ i h; rw [h0] at h; cases h
  | node s a b iha ihb =>
    intro ht i h
    obtain ⟨hs, ha, hb⟩ := hOk s a b ht
    rw [h1] at h
    cases c1 : Nat.beq i 0 <;> rw [c1] at h
    · cases c2 : Nat.beq (i % 2) 0 <;> rw [c2] at h
      · exact iha ha _ h
      · exact ihb hb _ h
    · exact hk s hs h

lemma put_ok {Imp : ℕ → Prop} {G : Prop}
    {put : ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → Bool) → Bool} {Ok : BinaryTree ℕ → Prop}
    (hnil : Ok .nil) (hOk : ∀ s a b, Ok (.node s a b) ↔ Imp s ∧ Ok a ∧ Ok b)
    (h0 : ∀ J i k, put J .nil i k = k (.node J .nil .nil))
    (h1 : ∀ J s a b i k, put J (.node s a b) i k = bif Nat.beq i 0 then k (.node J a b) else
      bif Nat.beq (i % 2) 0 then put J b (i / 2 - 1) fun b => k (.node s a b)
      else put J a (i / 2) fun a => k (.node s a b)) {J : ℕ} (hJ : Imp J) :
    ∀ t, Ok t → ∀ i (k : BinaryTree ℕ → Bool), (∀ t, Ok t → k t = true → G) → put J t i k = true → G := by
  intro t
  induction t with
  | nil => intro _ i k hk h; rw [h0] at h; exact hk _ ((hOk _ _ _).mpr ⟨hJ, hnil, hnil⟩) h
  | node s a b iha ihb =>
    intro ht i k hk h
    obtain ⟨hs, ha, hb⟩ := (hOk s a b).mp ht
    rw [h1] at h
    cases c1 : Nat.beq i 0 <;> rw [c1] at h
    · cases c2 : Nat.beq (i % 2) 0 <;> rw [c2] at h
      · exact iha ha _ _ (fun t ht h => hk _ ((hOk _ _ _).mpr ⟨hs, ht, hb⟩) h) h
      · exact ihb hb _ _ (fun t ht h => hk _ ((hOk _ _ _).mpr ⟨hs, ha, ht⟩) h) h
    · exact hk _ ((hOk _ _ _).mpr ⟨hJ, ha, hb⟩) h

lemma pop_ok {Imp : ℕ → Prop} {G : Prop} {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool}
    (h0 : ∀ k, pop [] k = false) (h1 : ∀ J st k, pop (J :: st) k = k J st) {st : List ℕ}
    (hst : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
    (hk : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G) (h : pop st k = true) : G := by
  cases st with
  | nil => rw [h0] at h; cases h
  | cons J st =>
    rw [h1] at h
    exact hk J st (hst J (by simp)) (fun J hJ => hst J (by simp [hJ])) h

lemma expl_ok {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {conv : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hconv : ∀ {J x y z}, Imp J → x < n → y < n → z < n → Imp (conv J x y z))
    {expl : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (h0 : ∀ x y c J k, expl x y 0 c J k = k c J)
    (h1 : ∀ x y f c J k, expl x y (f + 1) c J k =
      read n c fun z c => force (conv J x y z) fun J => expl x y f c J k)
    {x y : ℕ} (hx : x < n) (hy : y < n) {k : ℕ → ℕ → Bool} (hk : ∀ c J, Imp J → k c J = true → G) :
    ∀ f c J, Imp J → expl x y f c J k = true → G := by
  intro f
  induction f with
  | zero => intro c J hJ h; rw [h0] at h; exact hk c J hJ h
  | succ f ih =>
    intro c J hJ h
    rw [h1, hread, hforce] at h
    exact ih _ _ (hconv hJ hx hy (Nat.mod_lt _ (by omega))) h

lemma pre_ok {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {auto : ℕ → ℕ → ℕ → ℕ}
    (hauto : ∀ {J x y}, Imp J → x < n → y < n → Imp (auto x y J))
    {pre : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (hpre : ∀ x y J k, pre x y J k = force (auto x y J) fun J => force (auto y x J) k)
    {x y J : ℕ} (hJ : Imp J) (hx : x < n) (hy : y < n) {k : ℕ → Bool}
    (hk : ∀ J, Imp J → k J = true → G) (h : pre x y J k = true) : G := by
  rw [hpre, hforce, hforce] at h
  exact hk _ (hauto (hauto hJ hx hy) hy hx) h

lemma cnt_ok {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b))
    {cnt : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hcnt : ∀ e b f c k, cnt e b f c k = bif Nat.beq f e then read b c k else k f c)
    {e b f c : ℕ} {k : ℕ → ℕ → Bool} (hk : ∀ f c, k f c = true → G) (h : cnt e b f c k = true) : G := by
  rw [hcnt] at h
  cases c1 : Nat.beq f e <;> rw [c1] at h
  · exact hk _ _ h
  · rw [cond_true, hread] at h; exact hk _ _ h

lemma targ_ok {n q : ℕ} {Imp : ℕ → Prop} {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {swp : ℕ → ℕ → ℕ → ℕ}
    (hswp : ∀ {J a b}, Imp J → a < n → b < n → Imp (swp a b J)) {res : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hres : ∀ {t u a b}, Imp t → Imp u → a < n → b < n → Imp (res t u a b))
    {copy : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (hcopy : ∀ u x y a b t k, copy u x y a b t k = force (swp x a u) fun v =>
      force (swp (bif Nat.beq y a then x else y) b v) fun v => force (res t v a b) k)
    {targ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (h0 : ∀ u x y c t k, targ u x y 0 c t k = k c t)
    (h1 : ∀ u x y f c t k, targ u x y (f + 1) c t k = read q c fun d c =>
      bif Nat.blt d n then copy u x y d y t fun t => targ u x y f c t k else
      bif Nat.blt d (2 * n) then copy u x y x (d - n) t fun t => targ u x y f c t k else
      read n c fun a c => read n c fun b c => copy u x y a b t fun t => targ u x y f c t k)
    {u x y : ℕ} (hu : Imp u) (hx : x < n) (hy : y < n) {k : ℕ → ℕ → Bool}
    (hk : ∀ c J, Imp J → k c J = true → G) :
    ∀ f c t, Imp t → targ u x y f c t k = true → G := by
  have md : ∀ m, m % n < n := fun m => Nat.mod_lt _ (by omega)
  have cp : ∀ {a b t : ℕ} {k : ℕ → Bool}, a < n → b < n → Imp t →
      copy u x y a b t k = true → ∃ t', Imp t' ∧ k t' = true := by
    intro a b t k ha hb ht h
    rw [hcopy, hforce, hforce, hforce] at h
    refine ⟨_, hres ht (hswp (hswp hu hx ha) ?_ hb) ha hb, h⟩
    cases Nat.beq y a
    · exact hy
    · exact hx
  intro f
  induction f with
  | zero => intro c t ht h; rw [h0] at h; exact hk c t ht h
  | succ f ih =>
    intro c t ht h
    rw [h1, hread] at h
    cases c1 : Nat.blt (c % q) n <;> rw [c1] at h
    · cases c2 : Nat.blt (c % q) (2 * n) <;> rw [c2] at h
      · rw [cond_false, cond_false, hread, hread] at h
        obtain ⟨t', ht', h⟩ := cp (md _) (md _) ht h
        exact ih _ _ ht' h
      · rw [Nat.blt_eq] at c2
        obtain ⟨t', ht', h⟩ := cp hx (by omega) ht h
        exact ih _ _ ht' h
    · rw [Nat.blt_eq] at c1
      obtain ⟨t', ht', h⟩ := cp c1 hy ht h
      exact ih _ _ ht' h

lemma top_ok {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {top : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool} (h0 : ∀ J d k, top 0 J d k = k d)
    (h1 : ∀ i J d k, top (i + 1) J d k = force (J >>> (1 <<< i)) fun H =>
      bif Nat.beq H 0 then top i J d k else force (d + 1 <<< i) fun d => top i H d k) :
    ∀ i J d k, ∃ d', top i J d k = k d' := by
  intro i
  induction i with
  | zero => exact fun J d k => ⟨d, h0 J d k⟩
  | succ i ih =>
    intro J d k
    rw [h1, hforce]
    cases Nat.beq (J >>> (1 <<< i)) 0
    · rw [cond_false, hforce]; exact ih _ _ _
    · exact ih _ _ _

lemma pair_ok {n q half : ℕ} (hn : 0 < n) {G : Prop} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {top : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (htop : ∀ i J d k, ∃ d', top i J d k = k d') {s : ℕ}
    {pair : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool}
    (hpair : ∀ g c u t k, pair g c u t k = bif Nat.beq g 1 then
      force ((u >>> q) &&& (t % half)) fun J => top s J 0 fun d =>
        read n d fun y d => read n d fun x _ => k x y c
      else read n c fun x c => read n c fun y c => k x y c)
    {g c u t : ℕ} {k : ℕ → ℕ → ℕ → Bool} (hk : ∀ x y c, x < n → y < n → k x y c = true → G)
    (h : pair g c u t k = true) : G := by
  rw [hpair] at h
  cases c1 : Nat.beq g 1 <;> rw [c1] at h
  · rw [cond_false, hread, hread] at h
    exact hk _ _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  · rw [cond_true, hforce] at h
    obtain ⟨d, e⟩ := htop s ((u >>> q) &&& (t % half)) 0 fun d =>
      read n d fun y d => read n d fun x _ => k x y c
    rw [e, hread, hread] at h
    exact hk _ _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h

lemma cover_ok {n : ℕ} {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hread : ∀ b c k, read b c k = k (c % b) (c / b)) {force : ℕ → (ℕ → Bool) → Bool}
    (hforce : ∀ N k, force N k = k N) {no : ℕ → ℕ → ℕ}
    (hno : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    {clean : ℕ → ℕ → Bool}
    {cover : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (h0 : ∀ a b J c R k, cover a b J 0 c R k = k c R)
    (h1 : ∀ a b J z c R k, cover a b J (z + 1) c R k = read 4 c fun d c =>
      bif Nat.beq d 0 then force (R ||| no a z) fun R => cover a b J z c R k else
      bif Nat.beq d 1 then force (R ||| no b z) fun R => cover a b J z c R k else
      bif Nat.beq d 2 then bif clean J z then cover a b J z c R k else false else
      bif Nat.beq z a || Nat.beq z b then cover a b J z c R k else false)
    {a b J : ℕ} {k : ℕ → ℕ → Bool} : ∀ i c R, cover a b J i c R k = true →
      ∃ c' R', k c' R' = true ∧ (∀ j, R.testBit j = true → R'.testBit j = true) ∧
        ∀ z < i, R'.testBit (n * a + z) = true ∨ R'.testBit (n * b + z) = true ∨
          clean J z = true ∨ z = a ∨ z = b := by
  intro i
  induction i with
  | zero => intro c R h; rw [h0] at h; exact ⟨c, R, h, fun _ h => h, fun z hz => by omega⟩
  | succ i ih =>
    intro c R h
    rw [h1, hread] at h
    have last : ∀ {R1 : ℕ}, (∀ j, R.testBit j = true → R1.testBit j = true) →
        (∀ R' : ℕ, (∀ j, R1.testBit j = true → R'.testBit j = true) →
          R'.testBit (n * a + i) = true ∨ R'.testBit (n * b + i) = true ∨
          clean J i = true ∨ i = a ∨ i = b) → cover a b J i (c / 4) R1 k = true →
        ∃ c' R', k c' R' = true ∧ (∀ j, R.testBit j = true → R'.testBit j = true) ∧
          ∀ z < i + 1, R'.testBit (n * a + z) = true ∨ R'.testBit (n * b + z) = true ∨
            clean J z = true ∨ z = a ∨ z = b := by
      intro R1 e1 e2 e3
      obtain ⟨c', R', f1, f2, f3⟩ := ih _ _ e3
      refine ⟨c', R', f1, fun j hj => f2 j (e1 j hj), fun z hz => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hz | rfl
      · exact f3 z hz
      · exact e2 R' f2
    have bt : ∀ x, (R ||| no x i).testBit (n * x + i) = true := fun x =>
      lor_bit.mpr (Or.inr ((no_bit hno).mpr (Or.inl rfl)))
    cases c1 : Nat.beq (c % 4) 0 <;> rw [c1] at h
    · cases c2 : Nat.beq (c % 4) 1 <;> rw [c2] at h
      · cases c3 : Nat.beq (c % 4) 2 <;> rw [c3] at h
        · cases c4 : (Nat.beq i a || Nat.beq i b) <;> rw [c4] at h
          · cases h
          · rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at c4
            exact last (fun j hj => hj) (fun _ _ => Or.inr (Or.inr (Or.inr c4))) h
        · cases c4 : clean J i <;> rw [c4] at h
          · cases h
          · exact last (fun j hj => hj) (fun _ _ => Or.inr (Or.inr (Or.inl c4))) h
      · rw [cond_true, cond_false, hforce] at h
        exact last (fun j hj => lor_bit.mpr (Or.inl hj)) (fun R' h' => Or.inr (Or.inl (h' _ (bt b)))) h
    · rw [cond_true, hforce] at h
      exact last (fun j hj => lor_bit.mpr (Or.inl hj)) (fun R' h' => Or.inl (h' _ (bt a))) h

lemma place_ok {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {get : BinaryTree ℕ → ℕ → (ℕ → Bool) → Bool}
    (hget : ∀ {k : ℕ → Bool} (_ : ∀ J, Imp J → k J = true → G) t (_ : Ok t) i, get t i k = true → G)
    {relab : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hrelab : ∀ r {k : ℕ → ℕ → Bool} (_ : ∀ c J, Imp J → k c J = true → G) m (_ : m ≤ n) c J (_ : Imp J),
      relab r m c J k = true → G)
    {place : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hplace : ∀ r m i c st tr ix k, place r m i c st tr ix k =
      get tr i fun J => relab r m c J fun c J => k c (J :: st) tr ix)
    {r m i c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hm : m ≤ n) (hst : ∀ J ∈ st, Imp J) (htr : Ok tr)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
    (h : place r m i c st tr ix k = true) : G := by
  rw [hplace] at h
  refine hget (fun J hJ h => ?_) tr htr i h
  refine hrelab r (fun c J hJ h => ?_) m hm c J hJ h
  exact hk _ _ _ _ (List.forall_mem_cons.mpr ⟨hJ, hst⟩) htr h

lemma opC_ok {q v : ℕ} {n : ℕ} {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (hread : ∀ b c k, read b c k = k (c % b) (c / b))
    {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool}
    (hpop : ∀ {st : List ℕ} (_ : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
      (_ : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G), pop st k = true → G)
    {pair : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool}
    (hpair : ∀ {g c u t} {k : ℕ → ℕ → ℕ → Bool} (_ : ∀ x y c, x < n → y < n → k x y c = true → G),
      pair g c u t k = true → G)
    {pre : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (hpre : ∀ {x y J} (_ : Imp J) (_ : x < n) (_ : y < n) {k : ℕ → Bool}
      (_ : ∀ J, Imp J → k J = true → G), pre x y J k = true → G)
    {cnt : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hcnt : ∀ {e b f c} {k : ℕ → ℕ → Bool} (_ : ∀ f c, k f c = true → G), cnt e b f c k = true → G)
    {expl : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hexpl : ∀ {x y} (_ : x < n) (_ : y < n) {k : ℕ → ℕ → Bool}
      (_ : ∀ c J, Imp J → k c J = true → G) f c J (_ : Imp J), expl x y f c J k = true → G)
    {res : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hres : ∀ {t u a b}, Imp t → Imp u → a < n → b < n → Imp (res t u a b))
    {targ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (htarg : ∀ {u x y} (_ : Imp u) (_ : x < n) (_ : y < n) {k : ℕ → ℕ → Bool}
      (_ : ∀ c J, Imp J → k c J = true → G) f c t (_ : Imp t), targ u x y f c t k = true → G)
    {opC : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hopC : ∀ c st tr ix k, opC c st tr ix k = pop st fun u st => pop st fun t st =>
      read v c fun h c => pair (h / 4 % 2) c u t fun x y c => pre x y u fun u =>
      cnt 1 n (h % 2) c fun f c => expl x y f c u fun c u =>
      cnt 1 n (h / 2 % 2) c fun f c => expl y x f c u fun c u =>
      force (res t u x y) fun t => cnt 6 q (h / 8) c fun f c =>
      targ u x y f c t fun c t => k c (t :: st) tr ix)
    {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hst : ∀ J ∈ st, Imp J) (htr : Ok tr)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
    (h : opC c st tr ix k = true) : G := by
  rw [hopC] at h
  refine hpop hst (fun u st hu hst h => ?_) h
  refine hpop hst (fun t st ht hst h => ?_) h
  rw [hread] at h
  refine hpair (fun x y c hx hy h => ?_) h
  refine hpre hu hx hy (fun u hu h => ?_) h
  refine hcnt (fun f c h => ?_) h
  refine hexpl hx hy (fun c u hu h => ?_) f c u hu h
  refine hcnt (fun f c h => ?_) h
  refine hexpl hy hx (fun c u hu h => ?_) f c u hu h
  rw [hforce] at h
  refine hcnt (fun f c h => ?_) h
  refine htarg hu hx hy (fun c t ht h => ?_) f c _ (hres ht hu hx hy) h
  exact hk _ _ _ _ (List.forall_mem_cons.mpr ⟨ht, hst⟩) htr h

lemma opM_ok {n : ℕ} (hn : 0 < n) {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (hread : ∀ b c k, read b c k = k (c % b) (c / b))
    {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool}
    (hpop : ∀ {st : List ℕ} (_ : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
      (_ : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G), pop st k = true → G)
    {pre : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (hpre : ∀ {x y J} (_ : Imp J) (_ : x < n) (_ : y < n) {k : ℕ → Bool}
      (_ : ∀ J, Imp J → k J = true → G), pre x y J k = true → G)
    {expl : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hexpl : ∀ {x y} (_ : x < n) (_ : y < n) {k : ℕ → ℕ → Bool}
      (_ : ∀ c J, Imp J → k c J = true → G) f c J (_ : Imp J), expl x y f c J k = true → G)
    {no ed clr : ℕ → ℕ → ℕ} {clean : ℕ → ℕ → Bool}
    {cover : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (hcover : ∀ {u a b w c : ℕ} {k : ℕ → ℕ → Bool}, Imp u → a < n → b < n → w < n → a ≠ b → a ≠ w → b ≠ w →
      clean (clr (clr u (ed a w)) (ed b w)) w = true →
      cover a b (clr (clr u (ed a w)) (ed b w)) n c
        (clr (clr u (ed a w)) (ed b w) ||| no a b) k = true → ∃ c' R, Imp R ∧ k c' R = true)
    {opM : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hopM : ∀ c st tr ix k, opM c st tr ix k = pop st fun u st =>
      read n c fun a c => read n c fun b c => read n c fun w c => pre a w u fun u => pre b w u fun u =>
      read n c fun f c => expl a w f c u fun c u => read n c fun f c => expl b w f c u fun c u =>
      force (clr (clr u (ed a w)) (ed b w)) fun J =>
      bif clean J w && (!Nat.beq a b && (!Nat.beq a w && !Nat.beq b w)) then
        cover a b J n c (J ||| no a b) fun c R => k c (R :: st) tr ix else false)
    {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hst : ∀ J ∈ st, Imp J) (htr : Ok tr)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
    (h : opM c st tr ix k = true) : G := by
  rw [hopM] at h
  refine hpop hst (fun u st hu hst h => ?_) h
  rw [hread, hread, hread] at h
  have ha := Nat.mod_lt c hn
  have hb := Nat.mod_lt (c / n) hn
  have hw := Nat.mod_lt (c / n / n) hn
  revert h
  generalize c % n = a at ha ⊢
  generalize c / n % n = b at hb ⊢
  generalize c / n / n % n = w at hw ⊢
  intro h
  refine hpre hu ha hw (fun u hu h => ?_) h
  refine hpre hu hb hw (fun u hu h => ?_) h
  rw [hread] at h
  refine hexpl ha hw (fun c u hu h => ?_) _ _ u hu h
  rw [hread] at h
  refine hexpl hb hw (fun c u hu h => ?_) _ _ u hu h
  rw [hforce] at h
  cases hc : (clean (clr (clr u (ed a w)) (ed b w)) w &&
      (!Nat.beq a b && (!Nat.beq a w && !Nat.beq b w))) <;> rw [hc] at h
  · cases h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have ne : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by
      rw [e, Nat.beq_refl] at h; cases h
    obtain ⟨c', R, hR, h⟩ := hcover hu ha hb hw (ne hc.2.1) (ne hc.2.2.1) (ne hc.2.2.2) hc.1 h
    exact hk _ _ _ _ (List.forall_mem_cons.mpr ⟨hR, hst⟩) htr h

lemma step_ok {n : ℕ} (hn : 0 < n) {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (hread : ∀ b c k, read b c k = k (c % b) (c / b))
    {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool}
    (hpop : ∀ {st : List ℕ} (_ : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
      (_ : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G), pop st k = true → G)
    {put : ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → Bool) → Bool}
    (hput : ∀ {J} (_ : Imp J) t (_ : Ok t) i (k : BinaryTree ℕ → Bool) (_ : ∀ t, Ok t → k t = true → G),
      put J t i k = true → G)
    {conv : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hconv : ∀ {J x y z}, Imp J → x < n → y < n → z < n → Imp (conv J x y z))
    {place : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    {opC opM opX : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hopX : ∀ c st tr ix k, opX c st tr ix k = read 4 c fun o c =>
      bif Nat.beq o 0 then
        pop st fun J _ => put J tr ix fun tr => force (ix + 1) fun ix => k c st tr ix else
      bif Nat.beq o 1 then pop st fun J st => read n c fun x c => read n c fun y c => read n c fun z c =>
        force (conv J x y z) fun J => k c (J :: st) tr ix else
      bif Nat.beq o 2 then opM c st tr ix k else pop st fun _ st => k c st tr ix)
    {P m l : ℕ} {step : ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hstep : ∀ c st tr ix k, step P m c st tr ix k = read 4 c fun o c =>
      bif Nat.beq o 0 then read P c fun i c => place 1 m i c st tr ix k else
      bif Nat.beq o 1 then opC c st tr ix k else
      bif Nat.beq o 2 then read ix c fun i c => place 2 l i c st tr ix k else opX c st tr ix k)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
    {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hst : ∀ J ∈ st, Imp J) (htr : Ok tr)
    (hplace1 : ∀ i c, place 1 m i c st tr ix k = true → G)
    (hplace2 : ∀ i c, place 2 l i c st tr ix k = true → G)
    (hopC : ∀ c, opC c st tr ix k = true → G) (hopM : ∀ c, opM c st tr ix k = true → G)
    (h : step P m c st tr ix k = true) : G := by
  have md : ∀ m, m % n < n := fun m => Nat.mod_lt _ hn
  rw [hstep, hread] at h
  cases c1 : Nat.beq (c % 4) 0 <;> rw [c1] at h
  swap
  · rw [cond_true, hread] at h; exact hplace1 _ _ h
  cases c2 : Nat.beq (c % 4) 1 <;> rw [c2] at h
  swap
  · exact hopC _ h
  cases c3 : Nat.beq (c % 4) 2 <;> rw [c3] at h
  swap
  · rw [cond_false, cond_false, cond_true, hread] at h; exact hplace2 _ _ h
  rw [cond_false, cond_false, cond_false, hopX, hread] at h
  generalize c / 4 % 4 = o at h
  generalize c / 4 / 4 = c at h
  cases c1 : Nat.beq o 0 <;> rw [c1] at h
  swap
  · refine hpop hst (fun J _ hJ _ h => ?_) h
    refine hput hJ tr htr ix _ (fun t ht h => ?_) h
    rw [hforce] at h
    exact hk _ _ _ _ hst ht h
  cases c2 : Nat.beq o 1 <;> rw [c2] at h
  swap
  · refine hpop hst (fun J st hJ hst h => ?_) h
    rw [hread, hread, hread, hforce] at h
    exact hk _ _ _ _ (List.forall_mem_cons.mpr ⟨hconv hJ (md _) (md _) (md _), hst⟩) htr h
  cases c3 : Nat.beq o 2 <;> rw [c3] at h
  · exact hpop hst (fun _ st _ hst h => hk _ _ _ _ hst htr h) h
  · exact hopM _ h

lemma run_ok {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop} {P m : ℕ}
    {step : ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hstep : ∀ {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (_ : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
      {c ix st tr}, (∀ J ∈ st, Imp J) → Ok tr → step P m c st tr ix k = true → G)
    {run : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (h0 : ∀ c st tr ix k, run P m 0 c st tr ix k = false)
    (h1 : ∀ f c st tr ix k, run P m (f + 1) c st tr ix k = bif Nat.beq c 1 then k c st tr ix else
      step P m c st tr ix fun c st tr ix => run P m f c st tr ix k)
    {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
    (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) :
    ∀ f c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → run P m f c st tr ix k = true → G := by
  intro f
  induction f with
  | zero => intro c st tr ix _ _ h; rw [h0] at h; cases h
  | succ f ih =>
    intro c st tr ix hst htr h
    rw [h1] at h
    cases c1 : Nat.beq c 1 <;> rw [c1] at h
    · exact hstep (fun c st tr ix hst htr h => ih c st tr ix hst htr h) hst htr h
    · exact hk _ _ _ _ hst htr h

lemma runs_ok {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop} {P m l : ℕ}
    {run : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (hrun : ∀ {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (_ : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G)
      f c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → run P m f c st tr ix k = true → G)
    {runs : ℕ → ℕ → List ℕ → List ℕ → BinaryTree ℕ → ℕ → (List ℕ → Bool) → Bool}
    (h0 : ∀ st tr ix k, runs P m [] st tr ix k = k st)
    (h1 : ∀ c cs st tr ix k, runs P m (c :: cs) st tr ix k =
      run P m l c st tr ix fun _ st tr ix => runs P m cs st tr ix k)
    {k : List ℕ → Bool} (hk : ∀ st, (∀ J ∈ st, Imp J) → k st = true → G) :
    ∀ cs st tr ix, (∀ J ∈ st, Imp J) → Ok tr → runs P m cs st tr ix k = true → G := by
  intro cs
  induction cs with
  | nil => intro st tr ix hst _ h; rw [h0] at h; exact hk st hst h
  | cons c cs ih =>
    intro st tr ix hst htr h
    rw [h1] at h
    exact hrun (fun _ st tr ix hst htr h => ih st tr ix hst htr h) _ _ _ _ _ hst htr h

lemma load_ok {Imp : ℕ → Prop} {G : Prop} {Ok : BinaryTree ℕ → Prop}
    {force : ℕ → (ℕ → Bool) → Bool} (hforce : ∀ N k, force N k = k N)
    {put : ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → Bool) → Bool}
    (hput : ∀ {J} (_ : Imp J) t (_ : Ok t) i (k : BinaryTree ℕ → Bool) (_ : ∀ t, Ok t → k t = true → G),
      put J t i k = true → G)
    {load : List ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → ℕ → Bool) → Bool}
    (h0 : ∀ tr ix k, load [] tr ix k = k tr ix)
    (h1 : ∀ J l tr ix k, load (J :: l) tr ix k =
      force J fun J => put J tr ix fun tr => force (ix + 1) fun ix => load l tr ix k)
    {k : BinaryTree ℕ → ℕ → Bool} (hk : ∀ tr ix, Ok tr → k tr ix = true → G) :
    ∀ l tr ix, (∀ J ∈ l, Imp J) → Ok tr → load l tr ix k = true → G := by
  intro l
  induction l with
  | nil => intro tr ix _ htr h; rw [h0] at h; exact hk _ _ htr h
  | cons J l ih =>
    intro tr ix hl htr h
    rw [h1, hforce] at h
    refine hput (hl J (by simp)) tr htr ix _ (fun t ht h => ?_) h
    rw [hforce] at h
    exact ih _ _ (fun J hJ => hl J (by simp [hJ])) ht h

/-- A state that contains an impossible state is impossible. -/
lemma sub_imp {X : Type} {L : X → ℕ → Prop} {Imp : ℕ → Prop}
    (hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i) {s r : ℕ}
    (h : Nat.beq (s ||| r) r = true) (hs : Imp s) : Imp r := by
  rw [Nat.beq_eq] at h
  refine (hI r).mpr fun f => ?_
  obtain ⟨i, hi, hin⟩ := (hI s).mp hs f
  exact ⟨i, by rw [← h]; exact lor_bit.mpr (Or.inl hi), hin⟩

lemma eqv_ok {Imp : ℕ → Prop} {e : ℕ → ℕ → Bool} (he : ∀ s r, e s r = true → Imp s → Imp r) :
    ∀ st rs : List ℕ, (∀ J ∈ st, Imp J) → List.isEqv st rs e = true → ∀ J ∈ rs, Imp J
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | s :: st, r :: rs, hs, h => by
    rw [List.isEqv, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨he s r h.1 (hs s (by simp)),
      eqv_ok he st rs (fun J hJ => hs J (by simp [hJ])) h.2⟩

/-! #### The main theorem -/

/-- **Soundness.** `C` is a triangle-free graph on `n` vertices in which any ed non-adjacent vertices have a common
neighbour; `U p` (for `p < r`) are sets of vertices (colours) and `F p` are statements (side conditions).
A state `J` lists non-edges, edges, colours and side conditions; `Imp J` says that `J` is impossible: no labelling of the
vertices by `0, …, n - 1` makes everything in `J` true. If the states `S` are impossible (forbidden patterns, or states
refuted elsewhere) and the checker accepts the certificate `cs` with the final states `rs`, then all states `rs` are
impossible. The other hypotheses are the defining equations of the functions in `Defs.lean`. -/
theorem sound {V : Type} {n q r w half : ℕ} (hn : 0 < n) (hq : q = n * n) (hw : w = 2 ^ n)
    -- the graph and the meaning of a state
    (C : SimpleGraph V) (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w)
    (U : ℕ → V → Prop) (F : ℕ → Prop) (Imp : ℕ → Prop)
    (hImp : ∀ J, Imp J ↔ ¬ ∃ f : Fin n ≃ V,
      (∀ x y : Fin n, J.testBit (n * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, J.testBit (q + (n * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, J.testBit (2 * q + (n * p + y)) = true → U p (f y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p)
    -- the masks
    {rowM colE colM : ℕ} (hrowM : rowM < 2 ^ (2 * q) ∧ ∀ i < 2 * q, rowM.testBit i =
      (Nat.blt i n || (Nat.ble q i && Nat.blt i (q + n))))
    (hcolE : colE < 2 ^ q ∧ ∀ i < q, colE.testBit i = Nat.beq (i % n) 0)
    (hcolM : colM < 2 ^ (2 * q + n * r) ∧ ∀ i < 2 * q + n * r, colM.testBit i = Nat.beq (i % n) 0)
    -- the functions
    {force : ℕ → (ℕ → Bool) → Bool} (force0 : ∀ k, force 0 k = k 0)
    (force1 : ∀ m k, force (m + 1) k = k (m + 1))
    {cas : {α : Type} → Bool → α → α → α} (cas0 : ∀ {α : Type} (x y : α), cas false x y = y)
    (cas1 : ∀ {α : Type} (x y : α), cas true x y = x)
    {read : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (read1 : ∀ b c k, read b c k = force (c % b) fun d => force (c / b) fun c => k d c)
    {no ed clr : ℕ → ℕ → ℕ} (no1 : ∀ a b, no a b = 1 <<< (n * a + b) ||| 1 <<< (n * b + a))
    (ed1 : ∀ a b, ed a b = no a b <<< q) (clr1 : ∀ J d, clr J d = J ^^^ (J &&& d))
    {res conv : ℕ → ℕ → ℕ → ℕ → ℕ} (res1 : ∀ t u a b, res t u a b = clr t (no a b) ||| clr u (ed a b))
    (conv1 : ∀ J x y z, conv J x y z = clr J (no y z) ||| ed x y ||| ed x z)
    {auto : ℕ → ℕ → ℕ → ℕ} (auto1 : ∀ x y J, auto x y J =
      clr J ((((J >>> (q + n * x)) &&& (J >>> (n * y))) % w) <<< (n * y) |||
        ((J >>> (q + x)) &&& (J >>> y) &&& colE) <<< y) ||| ed x y)
    {dsw : ℕ → ℕ → ℕ → ℕ → ℕ} (dsw1 : ∀ m a b J, dsw m a b J = J ^^^
      ((((J >>> a) ^^^ (J >>> b)) &&& m) <<< a ^^^ (((J >>> a) ^^^ (J >>> b)) &&& m) <<< b))
    {swp : ℕ → ℕ → ℕ → ℕ} (swp1 : ∀ a b J, swp a b J =
      cas (Nat.beq a b) J (dsw colM a b (dsw rowM (n * a) (n * b) J)))
    {relab : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (relab0 : ∀ r c J k, relab r 0 c J k = k c J)
    (relab1 : ∀ r i c J k, relab r (i + 1) c J k = read r c fun g c => cas (Nat.beq g 0)
      (read (n - i) c fun d c => force (swp i (i + d) J) fun J => relab r i c J k) (relab r i c J k))
    {get : BinaryTree ℕ → ℕ → (ℕ → Bool) → Bool} (get0 : ∀ i k, get .nil i k = false)
    (get1 : ∀ s a b i k, get (.node s a b) i k = cas (Nat.beq i 0) (k s)
      (cas (Nat.beq (i % 2) 0) (get b (i / 2 - 1) k) (get a (i / 2) k)))
    {put : ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → Bool) → Bool}
    (put0 : ∀ J i k, put J .nil i k = k (.node J .nil .nil))
    (put1 : ∀ J s a b i k, put J (.node s a b) i k = cas (Nat.beq i 0) (k (.node J a b))
      (cas (Nat.beq (i % 2) 0) (put J b (i / 2 - 1) fun b => k (.node s a b)) <|
      put J a (i / 2) fun a => k (.node s a b)))
    {pop : List ℕ → (ℕ → List ℕ → Bool) → Bool} (pop0 : ∀ k, pop [] k = false)
    (pop1 : ∀ J st k, pop (J :: st) k = k J st)
    {expl : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (expl0 : ∀ x y c J k, expl x y 0 c J k = k c J)
    (expl1 : ∀ x y f c J k, expl x y (f + 1) c J k =
      read n c fun z c => force (conv J x y z) fun J => expl x y f c J k)
    {pre : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (pre1 : ∀ x y J k, pre x y J k = force (auto x y J) fun J => force (auto y x J) k)
    {cnt : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (cnt1 : ∀ e b f c k, cnt e b f c k = cas (Nat.beq f e) (read b c k) (k f c))
    {copy : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool}
    (copy1 : ∀ u x y a b t k, copy u x y a b t k = force (swp x a u) fun v =>
      force (swp (cas (Nat.beq y a) x y) b v) fun v => force (res t v a b) k)
    {targ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool} (targ0 : ∀ u x y c t k, targ u x y 0 c t k = k c t)
    {v : ℕ} (targ1 : ∀ u x y f c t k, targ u x y (f + 1) c t k = read v c fun d c =>
      cas (Nat.blt d n) (copy u x y d y t fun t => targ u x y f c t k) <|
      cas (Nat.blt d (2 * n)) (copy u x y x (d - n) t fun t => targ u x y f c t k) <|
      read n c fun a c => read n c fun b c => copy u x y a b t fun t => targ u x y f c t k)
    {top : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool} (top0 : ∀ J d k, top 0 J d k = k d)
    (top1 : ∀ i J d k, top (i + 1) J d k = force (J >>> (1 <<< i)) fun H =>
      cas (Nat.beq H 0) (top i J d k) <|
      force (d + 1 <<< i) fun d => top i H d k)
    {s : ℕ} {pair : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool}
    (pair1 : ∀ g c u t k, pair g c u t k = cas (Nat.beq g 1)
      (force ((u >>> q) &&& (t % half)) fun J => top s J 0 fun d =>
        read n d fun y d => read n d fun x _ => k x y c) (read n c fun x c => read n c fun y c => k x y c))
    {clean : ℕ → ℕ → Bool} (clean1 : ∀ J z, clean J z =
      (Nat.beq ((J >>> (n * z)) &&& rowM) 0 && Nat.beq ((J >>> z) &&& colM) 0))
    {cover : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool}
    (cover0 : ∀ a b J c R k, cover a b J 0 c R k = k c R)
    (cover1 : ∀ a b J z c R k, cover a b J (z + 1) c R k = read 4 c fun d c =>
      cas (Nat.beq d 0) (force (R ||| no a z) fun R => cover a b J z c R k) <|
      cas (Nat.beq d 1) (force (R ||| no b z) fun R => cover a b J z c R k) <|
      cas (Nat.beq d 2) (cas (clean J z) (cover a b J z c R k) false) <|
      cas (Nat.beq z a || Nat.beq z b) (cover a b J z c R k) false)
    {place : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (place1 : ∀ r m i c st tr ix k, place r m i c st tr ix k =
      get tr i fun J => relab r m c J fun c J => k c (J :: st) tr ix)
    {opC opM opX : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    {h₀ : ℕ} (opC1 : ∀ c st tr ix k, opC c st tr ix k = pop st fun u st => pop st fun t st =>
      read h₀ c fun h c => pair (h / 4 % 2) c u t fun x y c => pre x y u fun u =>
      cnt 1 n (h % 2) c fun f c => expl x y f c u fun c u =>
      cnt 1 n (h / 2 % 2) c fun f c => expl y x f c u fun c u =>
      force (res t u x y) fun t => cnt 6 q (h / 8) c fun f c =>
      targ u x y f c t fun c t => k c (t :: st) tr ix)
    (opM1 : ∀ c st tr ix k, opM c st tr ix k = pop st fun u st =>
      read n c fun a c => read n c fun b c => read n c fun w c => pre a w u fun u => pre b w u fun u =>
      read n c fun f c => expl a w f c u fun c u => read n c fun f c => expl b w f c u fun c u =>
      force (clr (clr u (ed a w)) (ed b w)) fun J =>
      cas (clean J w && (!Nat.beq a b && (!Nat.beq a w && !Nat.beq b w)))
        (cover a b J n c (J ||| no a b) fun c R => k c (R :: st) tr ix) false)
    (opX1 : ∀ c st tr ix k, opX c st tr ix k = read 4 c fun o c =>
      cas (Nat.beq o 0) (pop st fun J _ => put J tr ix fun tr => force (ix + 1) fun ix => k c st tr ix) <|
      cas (Nat.beq o 1) (pop st fun J st => read n c fun x c => read n c fun y c => read n c fun z c =>
        force (conv J x y z) fun J => k c (J :: st) tr ix) <|
      cas (Nat.beq o 2) (opM c st tr ix k) <|
      pop st fun _ st => k c st tr ix)
    {l : ℕ} (hl : l ≤ n) {step : ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (step1 : ∀ P m c st tr ix k, step P m c st tr ix k = read 4 c fun o c =>
      cas (Nat.beq o 0) (read P c fun i c => place 1 m i c st tr ix k) <|
      cas (Nat.beq o 1) (opC c st tr ix k) <|
      cas (Nat.beq o 2) (read ix c fun i c => place 2 l i c st tr ix k) (opX c st tr ix k))
    {run : ℕ → ℕ → ℕ → ℕ → List ℕ → BinaryTree ℕ → ℕ →
      (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool}
    (run0 : ∀ P m c st tr ix k, run P m 0 c st tr ix k = false)
    (run1 : ∀ P m f c st tr ix k, run P m (f + 1) c st tr ix k = cas (Nat.beq c 1) (k c st tr ix)
      (step P m c st tr ix fun c st tr ix => run P m f c st tr ix k))
    {fuel : ℕ} {runs : ℕ → ℕ → List ℕ → List ℕ → BinaryTree ℕ → ℕ → (List ℕ → Bool) → Bool}
    (runs0 : ∀ P m st tr ix k, runs P m [] st tr ix k = k st)
    (runs1 : ∀ P m c cs st tr ix k, runs P m (c :: cs) st tr ix k =
      run P m fuel c st tr ix fun _ st tr ix => runs P m cs st tr ix k)
    {load : List ℕ → BinaryTree ℕ → ℕ → (BinaryTree ℕ → ℕ → Bool) → Bool}
    (load0 : ∀ tr ix k, load [] tr ix k = k tr ix)
    (load1 : ∀ J l tr ix k, load (J :: l) tr ix k =
      force J fun J => put J tr ix fun tr => force (ix + 1) fun ix => load l tr ix k)
    {check : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool}
    (check1 : ∀ P m S cs rs, check P m S cs rs = load S .nil 0 fun tr ix => runs P m cs [] tr ix fun st =>
      List.isEqv st rs fun s r => Nat.beq (s ||| r) r)
    -- the conclusion
    {P m : ℕ} (hm : m ≤ n) {S cs rs : List ℕ} (hS : ∀ J ∈ S, Imp J) (h : check P m S cs rs = true) :
    ∀ J ∈ rs, Imp J := by
  obtain rfl : @cas = @cond := by
    funext α b x y; cases b
    · exact cas0 x y
    · exact cas1 x y
  -- the meaning of fact number `i` under the labelling `f`
  obtain ⟨L, hL⟩ : ∃ L : (Fin n ≃ V) → ℕ → Prop, ∀ f i, L f i ↔
      (∀ x y : Fin n, i = n * x + y → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, i = q + (n * x + y) → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, i = 2 * q + (n * p + y) → U p (f y)) ∧
      ∀ p, i = 2 * q + n * r + p → F p := ⟨_, fun _ _ => Iff.rfl⟩
  have lq : ∀ {x y : ℕ}, x < n → y < n → n * x + y < q := fun hx hy => hq ▸ idx_lt hx hy
  have L1 : ∀ f (x y : Fin n), L f (n * x + y) ↔ ¬ C.Adj (f x) (f y) := by
    intro f x y
    have h0 := lq x.isLt y.isLt
    rw [hL]
    refine ⟨fun h => h.1 x y rfl, fun h => ⟨fun x' y' e => ?_, fun x' y' e => by omega,
      fun p _ y' e => by omega, fun p e => by omega⟩⟩
    obtain ⟨e1, e2⟩ := idx y.isLt y'.isLt e
    rw [← Fin.ext e1, ← Fin.ext e2]; exact h
  have L2 : ∀ f (x y : Fin n), L f (q + (n * x + y)) ↔ C.Adj (f x) (f y) := by
    intro f x y
    have h0 := lq x.isLt y.isLt
    rw [hL]
    refine ⟨fun h => h.2.1 x y rfl, fun h => ⟨fun x' y' e => ?_, fun x' y' e => ?_,
      fun p _ y' e => by omega, fun p e => by omega⟩⟩
    · have := lq x'.isLt y'.isLt; omega
    · obtain ⟨e1, e2⟩ := idx y.isLt y'.isLt (by omega : n * x.val + y = n * x' + y')
      rw [← Fin.ext e1, ← Fin.ext e2]; exact h
  have L3 : ∀ f, ∀ p < r, ∀ y : Fin n, L f (2 * q + (n * p + y)) ↔ U p (f y) := by
    intro f p hp y
    have h0 := idx_lt hp y.isLt
    rw [hL]
    refine ⟨fun h => h.2.2.1 p hp y rfl, fun h => ⟨fun x' y' e => ?_, fun x' y' e => ?_,
      fun p' _ y' e => ?_, fun p e => by omega⟩⟩
    · have := lq x'.isLt y'.isLt; omega
    · have := lq x'.isLt y'.isLt; omega
    · obtain ⟨e1, e2⟩ := idx y.isLt y'.isLt (by omega : n * p + y.val = n * p' + y')
      rw [← e1, ← Fin.ext e2]; exact h
  have L4 : ∀ f p, L f (2 * q + n * r + p) ↔ F p := by
    intro f p
    rw [hL]
    refine ⟨fun h => h.2.2.2 p rfl, fun h => ⟨fun x' y' e => ?_, fun x' y' e => ?_,
      fun p' hp' y' e => ?_, fun p' e => ?_⟩⟩
    · have := lq x'.isLt y'.isLt; omega
    · have := lq x'.isLt y'.isLt; omega
    · have := idx_lt hp' y'.isLt; omega
    · rw [← show p = p' by omega]; exact h
  have hI : ∀ J, Imp J ↔ ∀ f, ∃ i, J.testBit i = true ∧ ¬ L f i := by
    intro J
    rw [hImp, not_exists]
    refine forall_congr' fun f => ?_
    rw [← not_iff_not, not_not]
    push Not
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ i hi
      rw [hL]
      exact ⟨fun x y e => h1 x y (e ▸ hi), fun x y e => h2 x y (e ▸ hi),
        fun p hp y e => h3 p hp y (e ▸ hi), fun p e => h4 p (e ▸ hi)⟩
    · exact fun h => ⟨fun x y hb => (L1 f x y).mp (h _ hb), fun x y hb => (L2 f x y).mp (h _ hb),
        fun p hp y hb => (L3 f p hp y).mp (h _ hb), fun p hb => (L4 f p).mp (h _ hb)⟩
  -- the facts about labelled graphs that the rules use
  have hN : ∀ f, ∀ x < n, ∀ y < n, (L f (n * x + y) ↔ ¬ L f (q + (n * x + y))) :=
    fun f x hx y hy => (L1 f ⟨x, hx⟩ ⟨y, hy⟩).trans (not_congr (L2 f ⟨x, hx⟩ ⟨y, hy⟩).symm)
  have hY : ∀ f, ∀ x < n, ∀ y < n, L f (q + (n * x + y)) → L f (q + (n * y + x)) :=
    fun f x hx y hy h => (L2 f ⟨y, hy⟩ ⟨x, hx⟩).mpr ((L2 f ⟨x, hx⟩ ⟨y, hy⟩).mp h).symm
  have hT : ∀ f, ∀ x < n, ∀ y < n, ∀ z < n,
      L f (q + (n * x + y)) → L f (q + (n * x + z)) → ¬ L f (q + (n * y + z)) := by
    classical
    exact fun f x hx y hy z hz h1 h2 h3 => hC _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(L2 f ⟨x, hx⟩ ⟨y, hy⟩).mp h1, (L2 f ⟨x, hx⟩ ⟨z, hz⟩).mp h2, (L2 f ⟨y, hy⟩ ⟨z, hz⟩).mp h3⟩)
  have hM' : ∀ f, ∀ a < n, ∀ b < n, a ≠ b → ¬ L f (q + (n * a + b)) →
      ∃ w < n, L f (q + (n * a + w)) ∧ L f (q + (n * b + w)) := by
    intro f a ha b hb hab h
    obtain ⟨z, h1, h2⟩ := hM (f ⟨a, ha⟩) (f ⟨b, hb⟩) (fun e => hab (Fin.mk.inj (f.injective e)))
      fun h' => h ((L2 f ⟨a, ha⟩ ⟨b, hb⟩).mpr h')
    refine ⟨f.symm z, (f.symm z).isLt, (L2 f ⟨a, ha⟩ _).mpr ?_, (L2 f ⟨b, hb⟩ _).mpr ?_⟩ <;>
      rwa [Equiv.apply_symm_apply]
  have hW : ∀ f, ∀ a < n, ∀ b < n, ∃ g,
      (∀ x < n, ∀ y < n, L f (n * Equiv.swap a b x + Equiv.swap a b y) → L g (n * x + y)) ∧
      (∀ x < n, ∀ y < n, L f (q + (n * Equiv.swap a b x + Equiv.swap a b y)) → L g (q + (n * x + y))) ∧
      (∀ p < r, ∀ y < n, L f (2 * q + (n * p + Equiv.swap a b y)) → L g (2 * q + (n * p + y))) ∧
      ∀ p, L f (2 * q + n * r + p) → L g (2 * q + n * r + p) := by
    intro f a ha b hb
    have e : ∀ x (hx : x < n), (Equiv.swap (⟨a, ha⟩ : Fin n) ⟨b, hb⟩ ⟨x, hx⟩).val = Equiv.swap a b x := by
      intro x hx
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      simp only [Fin.mk.injEq]
      split_ifs <;> rfl
    refine ⟨(Equiv.swap (⟨a, ha⟩ : Fin n) ⟨b, hb⟩).trans f, fun x hx y hy h => ?_, fun x hx y hy h => ?_,
      fun p hp y hy h => ?_, fun p h => (L4 _ p).mpr ((L4 f p).mp h)⟩
    · rw [← e x hx, ← e y hy] at h; exact (L1 _ ⟨x, hx⟩ ⟨y, hy⟩).mpr ((L1 f _ _).mp h)
    · rw [← e x hx, ← e y hy] at h; exact (L2 _ ⟨x, hx⟩ ⟨y, hy⟩).mpr ((L2 f _ _).mp h)
    · rw [← e y hy] at h; exact (L3 _ p hp ⟨y, hy⟩).mpr ((L3 f p hp _).mp h)
  -- the masks
  have below : ∀ {M b i : ℕ}, M < 2 ^ b → M.testBit i = true → i < b := by
    intro M b i hM hi
    by_contra hlt
    rw [Nat.testBit_lt_two_pow (hM.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hlt)))] at hi
    cases hi
  have hnq : n ≤ q := hq ▸ Nat.le_mul_self n
  have mrow : ∀ i, rowM.testBit i = true ↔ i < n ∨ (q ≤ i ∧ i < q + n) := by
    intro i
    by_cases hi : i < 2 * q
    · rw [hrowM.2 i hi, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.ble_eq]
    · exact iff_of_false (fun h => hi (below hrowM.1 h)) (by omega)
  have mcolE : ∀ i, colE.testBit i = true → ∃ z < n, i = n * z := by
    intro i h
    have hi := below hcolE.1 h
    rw [hcolE.2 i hi, Nat.beq_eq] at h
    exact ⟨i / n, Nat.div_lt_of_lt_mul (hq ▸ hi), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm⟩
  have hB : n * (2 * n + r) = 2 * q + n * r := by rw [hq]; ring
  have mcolM : ∀ i, colM.testBit i = true ↔ ∃ R < 2 * n + r, i = n * R := by
    intro i
    constructor
    · intro h
      have hi := below hcolM.1 h
      rw [hcolM.2 i hi, Nat.beq_eq] at h
      exact ⟨i / n, Nat.div_lt_of_lt_mul (hB ▸ hi), (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm⟩
    · rintro ⟨R, hR, rfl⟩
      have := idx_lt hR hn
      rw [hcolM.2 _ (by omega), Nat.beq_eq, Nat.mul_mod_right]
  -- the rules
  have hforce := force_spec force0 force1
  have hread : ∀ b c k, read b c k = k (c % b) (c / b) := fun b c k => by rw [read1, hforce, hforce]
  have hres : ∀ {t u a b}, Imp t → Imp u → a < n → b < n → Imp (res t u a b) :=
    res_imp hN hY hI no1 ed1 clr1 res1
  have hconv : ∀ {J x y z}, Imp J → x < n → y < n → z < n → Imp (conv J x y z) :=
    conv_imp hN hT hI no1 ed1 clr1 conv1
  have hauto : ∀ {J x y}, Imp J → x < n → y < n → Imp (auto x y J) :=
    auto_imp hq hw hN hY hT hI no1 ed1 clr1 mcolE auto1
  have hswp : ∀ {J a b}, Imp J → a < n → b < n → Imp (swp a b J) :=
    swp_imp hq hW hI mrow mcolM dsw1 swp1
  -- the interpreter
  obtain ⟨Ok, ok0, ok1⟩ : ∃ Ok : BinaryTree ℕ → Prop, Ok .nil ∧
      ∀ s a b, Ok (.node s a b) ↔ Imp s ∧ Ok a ∧ Ok b :=
    ⟨fun t => BinaryTree.rec True (fun s _ _ a b => Imp s ∧ a ∧ b) t, trivial, fun _ _ _ => Iff.rfl⟩
  have hpop {G : Prop} {st : List ℕ} (h1 : ∀ J ∈ st, Imp J) {k : ℕ → List ℕ → Bool}
      (h2 : ∀ J st, Imp J → (∀ J ∈ st, Imp J) → k J st = true → G) : pop st k = true → G :=
    pop_ok pop0 pop1 h1 h2
  have hput {G : Prop} {J : ℕ} (hJ : Imp J) := put_ok (G := G) ok0 ok1 put0 put1 hJ
  have hexpl {G : Prop} {x y : ℕ} (hx : x < n) (hy : y < n) {k : ℕ → ℕ → Bool}
      (h2 : ∀ c J, Imp J → k c J = true → G) := expl_ok hread hforce hconv expl0 expl1 hx hy h2
  have hpre {G : Prop} {x y J : ℕ} (hJ : Imp J) (hx : x < n) (hy : y < n) {k : ℕ → Bool}
      (h2 : ∀ J, Imp J → k J = true → G) : pre x y J k = true → G :=
    pre_ok hforce hauto pre1 hJ hx hy h2
  have hplace {G : Prop} (r : ℕ) {m i c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ} (hm : m ≤ n)
      (hst : ∀ J ∈ st, Imp J) (htr : Ok tr) {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) :
      place r m i c st tr ix k = true → G :=
    place_ok (get := get) (fun h => get_ok (fun s a b => (ok1 s a b).mp) get0 get1 h)
      (fun r _ h => relab_ok hread hforce hswp relab0 relab1 r h) place1 hm hst htr hk
  have hpair {G : Prop} {g c u t : ℕ} {k : ℕ → ℕ → ℕ → Bool}
      (hk : ∀ x y c, x < n → y < n → k x y c = true → G) : pair g c u t k = true → G :=
    pair_ok hn hread hforce (top_ok hforce top0 top1) pair1 hk
  have hcnt {G : Prop} {e b f c : ℕ} {k : ℕ → ℕ → Bool} (hk : ∀ f c, k f c = true → G) :
      cnt e b f c k = true → G := cnt_ok hread cnt1 hk
  have hopC {G : Prop} {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ}
      (hst : ∀ J ∈ st, Imp J) (htr : Ok tr) {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) :
      opC c st tr ix k = true → G :=
    opC_ok (pair := pair) (cnt := cnt) hread hforce hpop hpair hpre hcnt hexpl hres
      (targ_ok hread hforce hswp hres copy1 targ0 targ1)
      opC1 hst htr hk
  have hopM {G : Prop} {c ix : ℕ} {st : List ℕ} {tr : BinaryTree ℕ}
      (hst : ∀ J ∈ st, Imp J) (htr : Ok tr) {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) :
      opM c st tr ix k = true → G := by
    refine opM_ok hn hread hforce hpop hpre hexpl ?_ opM1 hst htr hk
    intro u a b w c k hu ha hb hw hab haw hbw hcw h
    obtain ⟨c', R, h1, h2, h3⟩ := cover_ok hread hforce no1 cover0 cover1 n c _ h
    exact ⟨c', R, common_imp hq hN hY hT hM' hW hI mrow mcolM clean1 no1 ed1 clr1 hu ha hb hw hab haw hbw
      hcw h2 h3, h1⟩
  have hstep {G : Prop} {k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool}
      (hk : ∀ c st tr ix, (∀ J ∈ st, Imp J) → Ok tr → k c st tr ix = true → G) {c ix : ℕ}
      {st : List ℕ} {tr : BinaryTree ℕ} (hst : ∀ J ∈ st, Imp J) (htr : Ok tr) :
      step P m c st tr ix k = true → G :=
    step_ok hn hread hforce hpop hput hconv opX1 (step1 P m) hk hst htr
      (fun _ _ => hplace 1 hm hst htr hk) (fun _ _ => hplace 2 hl hst htr hk)
      (fun _ => hopC hst htr hk) fun _ => hopM hst htr hk
  rw [check1] at h
  refine load_ok hforce hput load0 load1 (fun tr ix htr h => ?_) S .nil 0 hS ok0 h
  refine runs_ok (fun hk => run_ok hstep (run0 P m) (run1 P m) hk) (runs0 P m) (runs1 P m)
    (fun st hst h => ?_) cs [] tr ix (by simp) htr h
  exact eqv_ok (fun s r h1 h2 => sub_imp hI h1 h2) st rs hst h

/-! #### How a graph property becomes an impossible state -/

/-- A pattern on the labels `0, …, k - 1` that `C` does not contain (with the given edges, non-edges, colours and side
conditions) is an impossible state. The state may contain further facts. -/
lemma pattern_imp {V : Type} {n q r k : ℕ} (hk : k ≤ n) {C : SimpleGraph V} {U : ℕ → V → Prop}
    {F : ℕ → Prop} {Imp : ℕ → Prop}
    (hImp : ∀ J, Imp J ↔ ¬ ∃ f : Fin n ≃ V,
      (∀ x y : Fin n, J.testBit (n * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, J.testBit (q + (n * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, J.testBit (2 * q + (n * p + y)) = true → U p (f y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p)
    {J : ℕ} (h : ¬ ∃ g : Fin k ↪ V,
      (∀ x y : Fin k, J.testBit (n * x + y) = true → ¬ C.Adj (g x) (g y)) ∧
      (∀ x y : Fin k, J.testBit (q + (n * x + y)) = true → C.Adj (g x) (g y)) ∧
      (∀ p < r, ∀ y : Fin k, J.testBit (2 * q + (n * p + y)) = true → U p (g y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p) : Imp J :=
  (hImp J).mpr fun ⟨f, h1, h2, h3, h4⟩ => h ⟨(Fin.castLEEmb hk).trans f.toEmbedding,
    fun x y => h1 (Fin.castLE hk x) (Fin.castLE hk y), fun x y => h2 (Fin.castLE hk x) (Fin.castLE hk y),
    fun p hp y => h3 p hp (Fin.castLE hk y), h4⟩

/-- Template embedding: if no `k` vertices of `C` span only edges listed in `T`, then the state with all other pairs as
non-edges is impossible. -/
lemma template_imp {V : Type} {n q r k : ℕ} (hk : k ≤ n) {C : SimpleGraph V} {U : ℕ → V → Prop}
    {F : ℕ → Prop} {Imp : ℕ → Prop}
    (hImp : ∀ J, Imp J ↔ ¬ ∃ f : Fin n ≃ V,
      (∀ x y : Fin n, J.testBit (n * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, J.testBit (q + (n * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, J.testBit (2 * q + (n * p + y)) = true → U p (f y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p)
    {T : List (ℕ × ℕ)}
    (hE : ¬ ∃ g : Fin k ↪ V, ∀ i j, i < j → C.Adj (g i) (g j) → (i.val, j.val) ∈ T) {J : ℕ}
    (hJ : ∀ i j : Fin k, i < j → (i.val, j.val) ∉ T → J.testBit (n * i + j) = true) : Imp J :=
  pattern_imp hk hImp fun ⟨g, h2, _⟩ => hE ⟨g, fun i j hij ha => by
    by_contra hT; exact h2 i j (hJ i j hij hT) ha⟩

/-- No independent `k`-set: the state in which the first `k` labels are pairwise non-adjacent is impossible. -/
lemma indep_imp {V : Type} {n q r k : ℕ} (hk : k ≤ n) {C : SimpleGraph V} {U : ℕ → V → Prop}
    {F : ℕ → Prop} {Imp : ℕ → Prop}
    (hImp : ∀ J, Imp J ↔ ¬ ∃ f : Fin n ≃ V,
      (∀ x y : Fin n, J.testBit (n * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin n, J.testBit (q + (n * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < r, ∀ y : Fin n, J.testBit (2 * q + (n * p + y)) = true → U p (f y)) ∧
      ∀ p, J.testBit (2 * q + n * r + p) = true → F p)
    (hI : ∀ I : Finset V, C.IsIndepSet (I : Set V) → I.card < k) {J : ℕ}
    (hJ : ∀ i j : Fin k, i < j → J.testBit (n * i + j) = true) : Imp J := by
  refine template_imp hk hImp (T := []) (fun ⟨g, hg⟩ => ?_) fun i j hij _ => hJ i j hij
  have hno : ∀ i j, i < j → ¬ C.Adj (g i) (g j) := fun i j hij h => by simpa using hg i j hij h
  have := hI (Finset.univ.map g) (by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    rcases lt_trichotomy i j with h | rfl | h
    · exact hno i j h
    · exact absurd rfl hab
    · exact fun h' => hno j i h h'.symm)
  simp at this

/-! #### Two general lemmas that the leaves use -/

/-- An independent set `J` outside a largest independent set `I` sees at least `J.card` vertices of `I`. -/
lemma hall {V : Type} [DecidableEq V] {C : SimpleGraph V} [DecidableRel C.Adj] {I J : Finset V}
    (hi : C.IsIndepSet (I : Set V))
    (hm : ∀ J : Finset V, C.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hJ : C.IsIndepSet (J : Set V)) (hd : Disjoint I J) :
    J.card ≤ (I.filter fun z => ∃ x ∈ J, C.Adj x z).card := by
  have h2 := hm (I.filter (fun z => ¬ ∃ x ∈ J, C.Adj x z) ∪ J) (by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_filter, not_exists,
      not_and] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hi hx.1 hy.1 hxy
    · exact fun h => hx.2 y hy h.symm
    · exact hy.2 x hx
    · exact hJ hx hy hxy)
  rw [Finset.card_union_of_disjoint (hd.mono_left (Finset.filter_subset _ _))] at h2
  have h3 := Finset.card_filter_add_card_filter_not (s := I) (fun z => ∃ x ∈ J, C.Adj x z)
  omega

lemma getD_mid {V : Type} [Zero V] {l1 l2 l3 : List V} {i : ℕ} (h : l1.length ≤ i)
    (h2 : i < l1.length + l2.length) : (l1 ++ (l2 ++ l3)).getD i 0 ∈ l2 := by
  rw [← List.append_assoc, List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
    List.getElem_append_left (by simpa using h2), List.getElem_append_right h]
  exact List.getElem_mem _

end DagSound

namespace Size8

open SimpleGraph
open scoped Classical

/-! ### From the statements to states of the checker

A configuration `(p, q, c)`: eight independent vertices `0, …, 7`; vertex `8` is adjacent to `0, …, p - 1` among them, vertex
`9` to `0, …, c - 1` and `p, …, p + q - c - 1`; `8` and `9` are not adjacent. -/

/-- A configuration whose key is below the least key does not occur. `J` contains all its non-edges and side condition `i`. -/
lemma key_imp {C : SimpleGraph (Fin 21)} {F : ℕ → Prop} {K i p q c J : ℕ}
    (hK : ∀ (I : Finset (Fin 21)) (x y : Fin 21), I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y → (I.filter (C.Adj x)).card ≤ 4 → (I.filter (C.Adj y)).card ≤ 4 →
      K ≤ 1000 * ((I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card) + (I.filter (C.Adj x)).card ^ 2 +
        (I.filter (C.Adj y)).card ^ 2 + 2 * (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)
    (hp : p ≤ 4) (hq : q ≤ 4) (hc : c ≤ q)
    (hJ : ∀ a b : Fin 10, a < b → ¬ ((b.val = 8 ∧ a.val < p) ∨ (b.val = 9 ∧ (a.val < c ∨ (p ≤ a.val ∧ a.val < p + q - c)))) →
      J.testBit (21 * a + b) = true)
    (hi : J.testBit (2 * 441 + 21 * 0 + i) = true) (hF : F i → 1000 * (p + q) + p ^ 2 + q ^ 2 + 2 * c < K) :
    ¬ ∃ g : Fin 10 ↪ Fin 21, (∀ x y : Fin 10, J.testBit (21 * x + y) = true → ¬ C.Adj (g x) (g y)) ∧
      (∀ x y : Fin 10, J.testBit (441 + (21 * x + y)) = true → C.Adj (g x) (g y)) ∧
      (∀ p < 0, ∀ y : Fin 10, J.testBit (2 * 441 + (21 * p + y)) = true → True) ∧
      ∀ p, J.testBit (2 * 441 + 21 * 0 + p) = true → F p := by
  rintro ⟨g, h2, -, -, h4⟩
  have hlt := hF (h4 i hi)
  have hno : ∀ a b : Fin 10, a < b →
      ¬ ((b.val = 8 ∧ a.val < p) ∨ (b.val = 9 ∧ (a.val < c ∨ (p ≤ a.val ∧ a.val < p + q - c)))) →
      ¬ C.Adj (g a) (g b) := fun a b hab h => h2 a b (hJ a b hab h)
  obtain ⟨v, hv⟩ : ∃ v : Fin 8 ↪ Fin 21, ∀ a : Fin 8, v a = g ⟨a, by omega⟩ :=
    ⟨(Fin.castLEEmb (by norm_num : 8 ≤ 10)).trans g, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Finset.univ.map v := ⟨_, rfl⟩
  have hmem : ∀ z ∈ I, ∃ a : Fin 8, v a = z := fun z hz => by simpa [hI] using hz
  have hind : C.IsIndepSet (I : Set (Fin 21)) := by
    intro x hx y hy hxy hadj
    obtain ⟨a, rfl⟩ := hmem x (Finset.mem_coe.mp hx)
    obtain ⟨b, rfl⟩ := hmem y (Finset.mem_coe.mp hy)
    rw [hv, hv] at hadj
    rcases lt_trichotomy a b with h | rfl | h
    · exact hno ⟨a, by omega⟩ ⟨b, by omega⟩ h (by dsimp only; omega) hadj
    · exact hxy rfl
    · exact hno ⟨b, by omega⟩ ⟨a, by omega⟩ h (by dsimp only; omega) hadj.symm
  have hout : ∀ s : Fin 10, 8 ≤ s.val → g s ∉ I := by
    intro s hs h
    obtain ⟨a, e⟩ := hmem _ h
    have := congrArg Fin.val (g.injective ((hv a).symm.trans e))
    simp only at this; omega
  -- values `v a` with `a` in a set `T`
  have card : ∀ (S : Finset (Fin 21)) (T : Finset ℕ), (∀ z ∈ S, ∃ a : Fin 8, v a = z ∧ a.val ∈ T) → S.card ≤ T.card := by
    intro S T hS
    refine (Finset.card_le_card (t := T.image fun a => if h : a < 8 then v ⟨a, h⟩ else 0) fun z hz => ?_).trans
      Finset.card_image_le
    obtain ⟨a, rfl, ha⟩ := hS z hz
    exact Finset.mem_image.mpr ⟨a, ha, by simp [a.isLt]⟩
  have h8 : ∀ a : Fin 8, C.Adj (g 8) (v a) → a.val < p := by
    intro a ha
    by_contra h
    rw [hv] at ha
    exact hno ⟨a, by omega⟩ 8 (Fin.lt_def.mpr (by show a.val < 8; omega))
      (by show ¬ ((8 = 8 ∧ a.val < p) ∨ (8 = 9 ∧ _)); omega) ha.symm
  have h9 : ∀ a : Fin 8, C.Adj (g 9) (v a) → a.val < c ∨ (p ≤ a.val ∧ a.val < p + q - c) := by
    intro a ha
    by_contra h
    rw [hv] at ha
    exact hno ⟨a, by omega⟩ 9 (Fin.lt_def.mpr (by show a.val < 9; omega))
      (by show ¬ ((9 = 8 ∧ a.val < p) ∨ (9 = 9 ∧ (a.val < c ∨ (p ≤ a.val ∧ a.val < p + q - c)))); omega) ha.symm
  have c1 := card (I.filter (C.Adj (g 8))) (Finset.range p) fun z hz => by
    obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨a, rfl⟩ := hmem z hz; exact ⟨a, rfl, Finset.mem_range.mpr (h8 a ha)⟩
  have c2 := card (I.filter (C.Adj (g 9))) (Finset.range c ∪ Finset.Ico p (p + q - c)) fun z hz => by
    obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨a, rfl⟩ := hmem z hz
    exact ⟨a, rfl, by rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; exact h9 a ha⟩
  have c3 := card (I.filter (C.Adj (g 8)) ∩ I.filter (C.Adj (g 9))) (Finset.range c) fun z hz => by
    obtain ⟨hz, hz'⟩ := Finset.mem_inter.mp hz
    obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨a, rfl⟩ := hmem z hz
    have e1 := h8 a ha
    have e2 := h9 a (Finset.mem_filter.mp hz').2
    exact ⟨a, rfl, Finset.mem_range.mpr (by omega)⟩
  have c4 := Finset.card_union_le (Finset.range c) (Finset.Ico p (p + q - c))
  rw [Finset.card_range] at c1 c3
  rw [Finset.card_range, Nat.card_Ico] at c4
  replace c2 : (I.filter (C.Adj (g 9))).card ≤ q := by omega
  have h := hK I (g 8) (g 9) (by simp [hI]) hind (hout 8 (by decide)) (hout 9 (by decide))
    (fun e => by simpa using g.injective e) (hno 8 9 (by decide)
      (by show ¬ ((9 = 8 ∧ 8 < p) ∨ (9 = 9 ∧ (8 < c ∨ (p ≤ 8 ∧ 8 < p + q - c)))); omega))
    (c1.trans hp) (c2.trans hq)
  have m1 := Nat.pow_le_pow_left c1 2
  have m2 := Nat.pow_le_pow_left c2 2
  omega

/-- The vertices of `C` can be labelled so that the first ten show the configuration given by `I`, `x`, `y`. -/
lemma exists_labelling {C : SimpleGraph (Fin 21)} {I : Finset (Fin 21)} (hI : I.card = 8)
    (hi : C.IsIndepSet (I : Set (Fin 21))) {x y : Fin 21} (ox : x ∉ I) (oy : y ∉ I) (oxy : x ≠ y)
    (nxy : ¬ C.Adj x y) {p q c : ℕ} (hp : (I.filter (C.Adj x)).card = p) (hq : (I.filter (C.Adj y)).card = q)
    (hc : (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = c) :
    ∃ f : Fin 21 ≃ Fin 21, ∀ i j : Fin 21, i < j → j.val < 10 → (C.Adj (f i) (f j) ↔
      (j.val = 8 ∧ i.val < p) ∨ (j.val = 9 ∧ (i.val < c ∨ (p ≤ i.val ∧ i.val < p + q - c)))) := by
  have hsub : ∀ x, I.filter (C.Adj x) ⊆ I := fun x => Finset.filter_subset _ _
  have hnb : ∀ x, ∀ z ∈ I, (C.Adj x z ↔ z ∈ I.filter (C.Adj x)) := fun x z hz => by simp [hz]
  have hIi : ∀ a ∈ I, ∀ b ∈ I, ¬ C.Adj a b := fun a ha b hb h =>
    hi (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h.ne h
  have hx := hnb x
  have hy := hnb y
  have sP := hsub x
  have sQ := hsub y
  generalize I.filter (C.Adj x) = P at *
  generalize I.filter (C.Adj y) = Q at *
  have b1 : (P \ Q).card = p - c := by have := Finset.card_sdiff_add_card_inter P Q; omega
  have b2 : (Q \ P).card = q - c := by
    have := Finset.card_sdiff_add_card_inter Q P; rw [Finset.inter_comm] at this; omega
  have hcp : c ≤ p := hc ▸ hp ▸ Finset.card_le_card Finset.inter_subset_left
  have hcq : c ≤ q := hc ▸ hq ▸ Finset.card_le_card Finset.inter_subset_right
  have hUc : (P ∪ Q).card = p + (q - c) := by
    have := Finset.card_union_add_card_inter P Q; omega
  have hUI : P ∪ Q ⊆ I := Finset.union_subset sP sQ
  have hU8 : p + (q - c) ≤ 8 := by rw [← hUc, ← hI]; exact Finset.card_le_card hUI
  obtain ⟨F, hF⟩ : ∃ F, F = I \ (P ∪ Q) := ⟨_, rfl⟩
  have hFc : F.card = 8 - (p + (q - c)) := by rw [hF, Finset.card_sdiff_of_subset hUI, hUc, hI]
  obtain ⟨R, hR⟩ : ∃ R, R = (Finset.univ \ I) \ {x, y} := ⟨_, rfl⟩
  have hRc : R.card = 11 := by
    rw [hR, Finset.card_sdiff_of_subset (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [ox, oy]),
      Finset.card_sdiff_of_subset (by simp), hI, Finset.card_pair oxy]; simp
  -- the labelling: common neighbours, neighbours of `x`, of `y`, rest of `I`, `x`, `y`, rest
  obtain ⟨L, hL⟩ : ∃ L, L = (P ∩ Q).toList ++ ((P \ Q).toList ++ ((Q \ P).toList ++
    (F.toList ++ ([x, y] ++ R.toList)))) := ⟨_, rfl⟩
  have hlen : L.length = 21 := by
    simp only [hL, List.length_append, Finset.length_toList, List.length_cons, List.length_nil,
      hRc, hFc, b1, b2, hc]
    omega
  have hall : ∀ z, z ∈ L := by
    intro z
    simp only [hL, hF, hR, List.mem_append, Finset.mem_toList, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_univ, List.mem_cons, Finset.mem_insert, Finset.mem_singleton,
      List.not_mem_nil, or_false, true_and]
    tauto
  have hnod : L.Nodup := by
    have h1 : L.toFinset = Finset.univ := Finset.eq_univ_of_forall fun z => by simp [hall z]
    have h2 : L.toFinset.card = L.length := by rw [h1, hlen]; simp
    exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp h2)
  have hinj : Function.Injective fun i : Fin 21 => L.getD i 0 := by
    intro i j h
    simp only at h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp h)
  have lA : (P ∩ Q).toList.length = c := by rw [Finset.length_toList, hc]
  have lB : (P \ Q).toList.length = p - c := by rw [Finset.length_toList, b1]
  have lD : (Q \ P).toList.length = q - c := by rw [Finset.length_toList, b2]
  have lF : F.toList.length = 8 - (p + (q - c)) := by rw [Finset.length_toList, hFc]
  have hmem : ∀ i < 8, L.getD i 0 ∈ I ∧ (L.getD i 0 ∈ P ↔ i < p) ∧
      (L.getD i 0 ∈ Q ↔ (i < c ∨ (p ≤ i ∧ i < p + q - c))) := by
    intro i hi
    by_cases i1 : i < c
    · have h := Finset.mem_inter.mp (Finset.mem_toList.mp (hL ▸ DagSound.getD_mid (l1 := []) (i := i) (by simp)
        (by rw [lA]; simpa using i1) : L.getD i 0 ∈ (P ∩ Q).toList))
      exact ⟨sP h.1, iff_of_true h.1 (by omega), iff_of_true h.2 (Or.inl i1)⟩
    by_cases i2 : i < p
    · have h := Finset.mem_sdiff.mp (Finset.mem_toList.mp (hL ▸ DagSound.getD_mid (i := i) (by omega) (by omega) :
        L.getD i 0 ∈ (P \ Q).toList))
      exact ⟨sP h.1, iff_of_true h.1 i2, iff_of_false h.2 (by omega)⟩
    rw [← List.append_assoc] at hL
    have lAB : ((P ∩ Q).toList ++ (P \ Q).toList).length = p := by rw [List.length_append]; omega
    by_cases i3 : i < p + (q - c)
    · have h := Finset.mem_sdiff.mp (Finset.mem_toList.mp (hL ▸ DagSound.getD_mid (i := i) (by omega) (by omega) :
        L.getD i 0 ∈ (Q \ P).toList))
      exact ⟨sQ h.1, iff_of_false h.2 i2, iff_of_true h.1 (by omega)⟩
    · rw [← List.append_assoc] at hL
      have h := Finset.mem_toList.mp (hL ▸ DagSound.getD_mid (i := i) (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega) : L.getD i 0 ∈ F.toList)
      rw [hF, Finset.mem_sdiff, Finset.mem_union, not_or] at h
      exact ⟨h.1, iff_of_false h.2.1 i2, iff_of_false h.2.2 (by omega)⟩
  have hsp : ∀ k, L.getD (8 + k) 0 = (x :: y :: R.toList).getD k 0 := fun k => by
    rw [show L = ((P ∩ Q).toList ++ (P \ Q).toList ++ (Q \ P).toList ++ F.toList) ++ (x :: y :: R.toList) by
      simp [hL], List.getD_append_right _ _ _ _ (by simp only [List.length_append]; omega)]
    congr 1; simp only [List.length_append]; omega
  have v8 : L.getD 8 0 = x := hsp 0
  have v9 : L.getD 9 0 = y := hsp 1
  have tab : ∀ j < 10, ∀ i < j, (C.Adj (L.getD i 0) (L.getD j 0) ↔
      (j = 8 ∧ i < p) ∨ (j = 9 ∧ (i < c ∨ (p ≤ i ∧ i < p + q - c)))) := by
    intro j hj i hij
    by_cases hj8 : j < 8
    · exact iff_of_false (hIi _ (hmem i (by omega)).1 _ (hmem j hj8).1) (by omega)
    · have : j = 8 ∨ (j = 9 ∧ i < 8) ∨ (j = 9 ∧ i = 8) := by omega
      rcases this with rfl | ⟨rfl, h8⟩ | ⟨rfl, rfl⟩
      · obtain ⟨k0, k1, -⟩ := hmem i hij
        rw [SimpleGraph.adj_comm, v8, hx _ k0, k1]; omega
      · obtain ⟨k0, -, k2⟩ := hmem i h8
        rw [SimpleGraph.adj_comm, v9, hy _ k0, k2]; omega
      · rw [v8, v9]; exact iff_of_false nxy (by omega)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun i j hij hj => ?_⟩
  have := tab j hj i hij
  exact this

/-- What a size-8 leaf has to supply: states for the template (`T`), the independent 9-set (`N`), the configurations `key i`
used as patterns (`P i`), the starting configurations (`R t`) in the range `rng` of keys, and a run of the checker that
refutes the latter from the former. -/
theorem solve {rng : ℕ → Prop} {n T N : ℕ} {P : ℕ → ℕ} {R : ℕ × ℕ × ℕ → ℕ} {key : ℕ → ℕ × ℕ × ℕ}
    {grp : List (ℕ × ℕ × ℕ)} {Imp : SimpleGraph (Fin 21) → (ℕ → Prop) → ℕ → Prop}
    (hImp : ∀ C F J, Imp C F J ↔ ¬ ∃ f : Fin 21 ≃ Fin 21,
      (∀ x y : Fin 21, J.testBit (21 * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
      (∀ x y : Fin 21, J.testBit (441 + (21 * x + y)) = true → C.Adj (f x) (f y)) ∧
      (∀ p < 0, ∀ y : Fin 21, J.testBit (2 * 441 + (21 * p + y)) = true → True) ∧
      ∀ p, J.testBit (2 * 441 + 21 * 0 + p) = true → F p)
    (hT : ∀ i j : Fin 11, i < j → (i.val, j.val) ∉ ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7),
      (4, 5), (5, 6), (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ)) → T.testBit (21 * i + j) = true)
    (hN : ∀ i j : Fin 9, i < j → N.testBit (21 * i + j) = true)
    (hP : ∀ i < n, ((key i).1 ≤ 4 ∧ (key i).2.1 ≤ 4 ∧ (key i).2.2 ≤ (key i).2.1) ∧
      (P i).testBit (2 * 441 + 21 * 0 + i) = true ∧ ∀ a b : Fin 10, a < b →
        ¬ ((b.val = 8 ∧ a.val < (key i).1) ∨ (b.val = 9 ∧ (a.val < (key i).2.2 ∨
          ((key i).1 ≤ a.val ∧ a.val < (key i).1 + (key i).2.1 - (key i).2.2)))) →
        (P i).testBit (21 * a + b) = true)
    (hgrp : ∀ p q c : Fin 5, (1 ≤ p.val ∧ p.val ≤ q.val ∧ c.val ≤ p.val ∧ 2 + c.val ≤ p.val + q.val) ∧
      rng (1000 * (p.val + q.val) + p.val ^ 2 + q.val ^ 2 + 2 * c.val) → (p.val, q.val, c.val) ∈ grp)
    (hR0 : ∀ t ∈ grp, R t < 2 ^ 946 ∧ ∀ i : Fin 64, (R t).testBit (2 * 441 + 21 * 0 + i) = true →
      1000 * ((key i).1 + (key i).2.1) + (key i).1 ^ 2 + (key i).2.1 ^ 2 + 2 * (key i).2.2 <
        1000 * (t.1 + t.2.1) + t.1 ^ 2 + t.2.1 ^ 2 + 2 * t.2.2)
    (hR1 : ∀ t ∈ grp, ∀ a b : Fin 21, (R t).testBit (21 * a + b) = true → a ≠ b ∧ max a.val b.val < 10 ∧
      ¬ ((max a.val b.val = 8 ∧ min a.val b.val < t.1) ∨ (max a.val b.val = 9 ∧
        (min a.val b.val < t.2.2 ∨ (t.1 ≤ min a.val b.val ∧ min a.val b.val < t.1 + t.2.1 - t.2.2)))))
    (hR2 : ∀ t ∈ grp, ∀ a b : Fin 21, (R t).testBit (441 + (21 * a + b)) = true → a ≠ b ∧ max a.val b.val < 10 ∧
      ((max a.val b.val = 8 ∧ min a.val b.val < t.1) ∨ (max a.val b.val = 9 ∧
        (min a.val b.val < t.2.2 ∨ (t.1 ≤ min a.val b.val ∧ min a.val b.val < t.1 + t.2.1 - t.2.2)))))
    (hrun : ∀ (C : SimpleGraph (Fin 21)) (F : ℕ → Prop), C.CliqueFree 3 →
      (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
      (∀ J ∈ T :: N :: (List.range n).map P, Imp C F J) → ∀ t ∈ grp, Imp C F (R t))
    (C : SimpleGraph (Fin 21)) (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w)
    (I : Finset (Fin 21)) (x y : Fin 21) (hI : I.card = 8) (hi : C.IsIndepSet (I : Set (Fin 21)))
    (hm : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8)
    (ox : x ∉ I) (oy : y ∉ I) (oxy : x ≠ y) (nxy : ¬ C.Adj x y)
    (hle : (I.filter (C.Adj x)).card ≤ (I.filter (C.Adj y)).card) (h4 : (I.filter (C.Adj y)).card ≤ 4)
    (hmin : ∀ (J : Finset (Fin 21)) (u v : Fin 21), J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      1000 * ((I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card) + (I.filter (C.Adj x)).card ^ 2 +
        (I.filter (C.Adj y)).card ^ 2 + 2 * (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card ≤
      1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + (J.filter (C.Adj u)).card ^ 2 +
        (J.filter (C.Adj v)).card ^ 2 + 2 * (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)
    (hrng : rng (1000 * ((I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card) + (I.filter (C.Adj x)).card ^ 2 +
        (I.filter (C.Adj y)).card ^ 2 + 2 * (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) :
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈
      ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6), (5, 8), (6, 7), (7, 8),
        (8, 9)] : List (ℕ × ℕ)) := by
  by_contra hE
  have hm' : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ I.card := hI ▸ hm
  have h1 : 1 ≤ (I.filter (C.Adj x)).card := by
    simpa using DagSound.hall (J := {x}) hi hm' (by simp [SimpleGraph.IsIndepSet]) (by simpa using ox)
  have h2 := DagSound.hall (J := {x, y}) hi hm' (by
    simpa [SimpleGraph.IsIndepSet, Set.pairwise_insert, C.adj_comm y x] using fun _ => nxy) (by simp [ox, oy])
  rw [Finset.card_pair oxy] at h2
  replace h2 := h2.trans (Finset.card_le_card (t := I.filter (C.Adj x) ∪ I.filter (C.Adj y)) fun z hz => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left] at hz ⊢; tauto)
  have h3 := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
  have h5 := Finset.card_le_card (Finset.inter_subset_left (s₁ := I.filter (C.Adj x)) (s₂ := I.filter (C.Adj y)))
  obtain ⟨f, hf⟩ := exists_labelling hI hi ox oy oxy nxy rfl rfl rfl
  have ht := hgrp ⟨(I.filter (C.Adj x)).card, by omega⟩ ⟨(I.filter (C.Adj y)).card, by omega⟩
    ⟨(I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card, by omega⟩ ⟨⟨h1, hle, h5, by dsimp only; omega⟩, hrng⟩
  dsimp only at ht
  generalize (I.filter (C.Adj x)).card = p at *
  generalize (I.filter (C.Adj y)).card = q at *
  generalize (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = c at *
  -- the claim of `hf` for two different labels in any order
  have hf' : ∀ a b : Fin 21, a ≠ b → max a.val b.val < 10 → (C.Adj (f a) (f b) ↔
      ((max a.val b.val = 8 ∧ min a.val b.val < p) ∨ (max a.val b.val = 9 ∧
        (min a.val b.val < c ∨ (p ≤ min a.val b.val ∧ min a.val b.val < p + q - c))))) := by
    intro a b hab h
    rcases lt_or_gt_of_ne hab with h' | h'
    · have e : a.val ≤ b.val := h'.le
      rw [max_eq_right e] at h ⊢; rw [min_eq_left e]; exact hf a b h' h
    · have e : b.val ≤ a.val := h'.le
      rw [max_eq_left e] at h ⊢; rw [min_eq_right e, C.adj_comm]; exact hf b a h' h
  refine (hImp C (fun i => 1000 * ((key i).1 + (key i).2.1) + (key i).1 ^ 2 + (key i).2.1 ^ 2 + 2 * (key i).2.2 <
    1000 * (p + q) + p ^ 2 + q ^ 2 + 2 * c) _).mp (hrun C _ hC hM ?_ _ ht) ⟨f, fun a b h => ?_, fun a b h => ?_,
      fun _ h => absurd h (Nat.not_lt_zero _), fun i h => ?_⟩
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, fun J hJ => ?_⟩⟩
    · exact DagSound.template_imp (n := 21) (q := 441) (r := 0) (C := C) (U := fun _ _ => True) (by norm_num)
        (hImp C _) hE hT
    · exact DagSound.indep_imp (n := 21) (q := 441) (r := 0) (C := C) (U := fun _ _ => True) (by norm_num)
        (hImp C _) (fun J hJ => Nat.lt_succ_of_le (hm J hJ)) hN
    · obtain ⟨i, hin, rfl⟩ := List.mem_map.mp hJ
      obtain ⟨⟨k1, k2, k3⟩, k4, k5⟩ := hP i (List.mem_range.mp hin)
      exact DagSound.pattern_imp (n := 21) (q := 441) (r := 0) (C := C) (U := fun _ _ => True) (by norm_num)
        (hImp C _) (key_imp hmin k1 k2 k3 k5 k4 id)
  · obtain ⟨e1, e2, e3⟩ := hR1 _ ht a b h
    exact fun ha => e3 ((hf' a b e1 e2).mp ha)
  · obtain ⟨e1, e2, e3⟩ := hR2 _ ht a b h
    exact (hf' a b e1 e2).mpr e3
  · by_cases hk : i < 64
    · exact (hR0 _ ht).2 ⟨i, hk⟩ h
    · rw [Nat.testBit_lt_two_pow ((hR0 _ ht).1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
      cases h

end Size8
end

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H2_R1

/-- The least key is below 5016. Here `I` is a largest independent set (8 vertices) and `x`, `y` are
non-adjacent vertices outside it with at most 4 neighbours in it; the key is `1000 (p + q) + p² + q² + 2 c` for the
numbers `p ≤ q` of neighbours of `x`, `y` in `I` and the number `c` of common ones. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    let nb := fun (I : Finset (Fin 21)) (x : Fin 21) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 21)) (x y : Fin 21) =>
      1000 * ((nb I x).card + (nb I y).card) + (nb I x).card ^ 2 + (nb I y).card ^ 2 +
        2 * (nb I x ∩ nb I y).card
    ∀ (I : Finset (Fin 21)) (x y : Fin 21), I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y → (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
    (∀ (J : Finset (Fin 21)) (u v : Fin 21), J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (nb J u).card ≤ 4 → (nb J v).card ≤ 4 →
      key I x y ≤ key J u v) →
    key I x y < 5016 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- The least key is in `[5016, 6021)`. Here `I` is a largest independent set (8 vertices) and `x`, `y` are
non-adjacent vertices outside it with at most 4 neighbours in it; the key is `1000 (p + q) + p² + q² + 2 c` for the
numbers `p ≤ q` of neighbours of `x`, `y` in `I` and the number `c` of common ones. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    let nb := fun (I : Finset (Fin 21)) (x : Fin 21) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 21)) (x y : Fin 21) =>
      1000 * ((nb I x).card + (nb I y).card) + (nb I x).card ^ 2 + (nb I y).card ^ 2 +
        2 * (nb I x ∩ nb I y).card
    ∀ (I : Finset (Fin 21)) (x y : Fin 21), I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y → (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
    (∀ (J : Finset (Fin 21)) (u v : Fin 21), J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (nb J u).card ≤ 4 → (nb J v).card ≤ 4 →
      key I x y ≤ key J u v) →
    5016 ≤ key I x y →
    key I x y < 6021 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- The least key is in `[6021, 6023)`. Here `I` is a largest independent set (8 vertices) and `x`, `y` are
non-adjacent vertices outside it with at most 4 neighbours in it; the key is `1000 (p + q) + p² + q² + 2 c` for the
numbers `p ≤ q` of neighbours of `x`, `y` in `I` and the number `c` of common ones. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    let nb := fun (I : Finset (Fin 21)) (x : Fin 21) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 21)) (x y : Fin 21) =>
      1000 * ((nb I x).card + (nb I y).card) + (nb I x).card ^ 2 + (nb I y).card ^ 2 +
        2 * (nb I x ∩ nb I y).card
    ∀ (I : Finset (Fin 21)) (x y : Fin 21), I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y → (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
    (∀ (J : Finset (Fin 21)) (u v : Fin 21), J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (nb J u).card ≤ 4 → (nb J v).card ≤ 4 →
      key I x y ≤ key J u v) →
    6021 ≤ key I x y →
    key I x y < 6023 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- The least key is at least 6023. Here `I` is a largest independent set (8 vertices) and `x`, `y` are
non-adjacent vertices outside it with at most 4 neighbours in it; the key is `1000 (p + q) + p² + q² + 2 c` for the
numbers `p ≤ q` of neighbours of `x`, `y` in `I` and the number `c` of common ones. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    let nb := fun (I : Finset (Fin 21)) (x : Fin 21) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 21)) (x y : Fin 21) =>
      1000 * ((nb I x).card + (nb I y).card) + (nb I x).card ^ 2 + (nb I y).card ^ 2 +
        2 * (nb I x ∩ nb I y).card
    ∀ (I : Finset (Fin 21)) (x y : Fin 21), I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y → (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
    (∀ (J : Finset (Fin 21)) (u v : Fin 21), J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (nb J u).card ≤ 4 → (nb J v).card ≤ 4 →
      key I x y ≤ key J u v) →
    6023 ≤ key I x y →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

open Erdos1182SizeEightByKey in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 C hC hM _ I₀ hI hIi hmax
  obtain ⟨I, x, y, hI, hL, hmin⟩ := exists_min_pair hC (fun I x y =>
    1000 * ((I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card) +
      (I.filter (C.Adj x)).card ^ 2 + (I.filter (C.Adj y)).card ^ 2 +
      2 * (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card) ⟨hI, hIi, hmax⟩
  -- the claim for a least pair ordered by the number of neighbours
  have go : ∀ x y, x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (I.filter (C.Adj x)).card ≤ (I.filter (C.Adj y)).card → (I.filter (C.Adj y)).card ≤ 4 →
      (∀ (I' : Finset (Fin 21)) (x' y' : Fin 21), I'.card = 8 → C.IsIndepSet (I' : Set (Fin 21)) →
        x' ∉ I' → y' ∉ I' → x' ≠ y' → ¬ C.Adj x' y' →
        (I'.filter (C.Adj x')).card ≤ 4 → (I'.filter (C.Adj y')).card ≤ 4 →
        1000 * ((I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card) +
      (I.filter (C.Adj x)).card ^ 2 + (I.filter (C.Adj y)).card ^ 2 +
      2 * (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card ≤
        1000 * ((I'.filter (C.Adj x')).card + (I'.filter (C.Adj y')).card) +
      (I'.filter (C.Adj x')).card ^ 2 + (I'.filter (C.Adj y')).card ^ 2 +
      2 * (I'.filter (C.Adj x') ∩ I'.filter (C.Adj y')).card) →
      ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
        (i.val, j.val) ∈
          ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
            (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ)) := by
    intro x y b1 b2 b3 b4 b5 b6 hm
    by_cases k1 : 1000 * ((I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card) +
      (I.filter (C.Adj x)).card ^ 2 + (I.filter (C.Adj y)).card ^ 2 +
      2 * (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card < 5016
    · exact h1 C hC hM I x y hI.1 hI.2.1 hI.2.2 b1 b2 b3 b4 b5 b6 hm k1
    by_cases k2 : 1000 * ((I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card) +
      (I.filter (C.Adj x)).card ^ 2 + (I.filter (C.Adj y)).card ^ 2 +
      2 * (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card < 6021
    · exact h2 C hC hM I x y hI.1 hI.2.1 hI.2.2 b1 b2 b3 b4 b5 b6 hm (not_lt.mp k1) k2
    by_cases k3 : 1000 * ((I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card) +
      (I.filter (C.Adj x)).card ^ 2 + (I.filter (C.Adj y)).card ^ 2 +
      2 * (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card < 6023
    · exact h3 C hC hM I x y hI.1 hI.2.1 hI.2.2 b1 b2 b3 b4 b5 b6 hm (not_lt.mp k2) k3
    exact h4 C hC hM I x y hI.1 hI.2.1 hI.2.2 b1 b2 b3 b4 b5 b6 hm (not_lt.mp k3)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hL
  have hm := fun (I' : Finset (Fin 21)) (x' y' : Fin 21) (h1 : I'.card = 8)
    (h2 : C.IsIndepSet (I' : Set (Fin 21))) (h3 : x' ∉ I') (h4 : y' ∉ I') (h5 : x' ≠ y')
    (h6 : ¬ C.Adj x' y') (h7 : (I'.filter (C.Adj x')).card ≤ 4)
    (h8 : (I'.filter (C.Adj y')).card ≤ 4) =>
      hmin I' x' y' ⟨h1, h2, hI.2.2⟩ ⟨h3, h4, h5, h6, h7, h8⟩
  rcases le_total (I.filter (C.Adj x)).card (I.filter (C.Adj y)).card with hle | hle
  · exact go x y c1 c2 c3 c4 hle c6 hm
  · refine go y x c2 c1 c3.symm (fun h => c4 h.symm) hle c5
      fun I' x' y' h1 h2 h3 h4 h5 h6 h7 h8 => ?_
    have h := hm I' x' y' h1 h2 h3 h4 h5 h6 h7 h8
    rw [Finset.inter_comm (I.filter (C.Adj y))]
    omega

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H2_R1
