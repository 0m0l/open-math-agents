import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1
import Mathlib

-- Credit: @pRizz

/-!
Kochol's regularization and the cut form of a 5-regular modulo-three orientation.
Once the graph is 5-regular, the two possible outdegrees are 1 and 4.
A balanced cut-discrepancy bisection yields these outdegrees by Hall's theorem.
-/

namespace OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1

open Finset OMA.S_opg_3_flow_conjecture
open scoped BigOperators

private theorem flow_of_bisection {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hd : ∀ v, (Finset.univ.filter (fun e => tail e = v)).card +
        (Finset.univ.filter (fun e => head e = v)).card = 5)
    (hX : ∃ X : Finset V, 2 * X.card = Fintype.card V ∧
        ∀ S : Finset V, 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
          (Finset.univ.filter (fun e =>
            (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card) :
    ∃ g : E → ZMod 3, (∀ e : E, g e ≠ 0) ∧
        ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), g e) =
          ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g e := by
  let FiberCount (source : E → V) (v : V) : ℕ :=
    ((univ : Finset E).filter (fun e => source e = v)).card

  let Degree (tail head : E → V) (v : V) : ℕ :=
    FiberCount tail v + FiberCount head v

  let sourceOf (tail head : E → V) (r : E → Bool) (e : E) : V :=
    if r e then tail e else head e

  let targetOf (tail head : E → V) (r : E → Bool) (e : E) : V :=
    if r e then head e else tail e

  let signFlow (r : E → Bool) (e : E) : ZMod 3 :=
    if r e then 1 else -1

  let Flow (tail head : E → V) : Prop :=
    ∃ g : E → ZMod 3, (∀ e, g e ≠ 0) ∧
      ∀ v, (∑ e ∈ univ.filter (fun e => head e = v), g e) =
        ∑ e ∈ univ.filter (fun e => tail e = v), g e

  have fiber_count_as_sum (f : E → V) (v : V) :
      FiberCount f v = ∑ e : E, if f e = v then 1 else 0 := by
    rw [← sum_filter]
    simp [FiberCount]

  have fiber_count_cast (f : E → V) (v : V) :
      (FiberCount f v : ZMod 3) = ∑ e : E, if f e = v then 1 else 0 := by
    rw [← sum_filter]
    simp [FiberCount]

  have reoriented_degree (tail head : E → V) (r : E → Bool) (v : V) :
      FiberCount (sourceOf tail head r) v + FiberCount (targetOf tail head r) v =
        Degree tail head v := by
    dsimp only [Degree]
    simp only [fiber_count_as_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases h : r e <;> simp [sourceOf, targetOf, h, add_comm]

  have oriented_boundary (tail head : E → V) (r : E → Bool) (v : V) :
      (∑ e ∈ univ.filter (fun e => head e = v), signFlow r e) -
        (∑ e ∈ univ.filter (fun e => tail e = v), signFlow r e) =
      (FiberCount (targetOf tail head r) v : ZMod 3) -
        (FiberCount (sourceOf tail head r) v : ZMod 3) := by
    simp only [sum_filter, fiber_count_cast, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    cases q : r e <;> by_cases h : head e = v <;> by_cases t : tail e = v <;>
      norm_num [sourceOf, targetOf, signFlow, q, h, t]

  have flow_iff_modular_orientation (tail head : E → V) :
      Flow tail head ↔ ∃ r : E → Bool, ∀ v,
        FiberCount (sourceOf tail head r) v ≡ FiberCount (targetOf tail head r) v [MOD 3] := by
    constructor
    · rintro ⟨g, hg, hcon⟩
      let r : E → Bool := fun e => decide (g e = 1)
      have hsign : signFlow r = g := by
        funext e
        have hcases : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1 := by decide
        rcases hcases (g e) (hg e) with h | h
        · simp [signFlow, r, h]
        · rw [h]
          have hne : (-1 : ZMod 3) ≠ 1 := by decide
          simp [signFlow, r, h, hne]
      refine ⟨r, fun v => (ZMod.natCast_eq_natCast_iff _ _ 3).mp ?_⟩
      have hs := oriented_boundary tail head r v
      rw [hsign, hcon, sub_self] at hs
      exact (sub_eq_zero.mp hs.symm).symm
    · rintro ⟨r, hr⟩
      refine ⟨signFlow r, ?_, ?_⟩
      · intro e
        have hcases : ∀ b : Bool, (if b then (1 : ZMod 3) else -1) ≠ 0 := by decide
        exact hcases (r e)
      · intro v
        have hs := oriented_boundary tail head r v
        have hc := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr (hr v)
        rw [hc, sub_self] at hs
        exact sub_eq_zero.mp hs

  let SourceAssignment (tail head source : E → V) : Prop :=
    ∀ e, source e = tail e ∨ source e = head e

  have flow_five_iff_source (tail head : E → V) (hd : ∀ v, Degree tail head v = 5) :
      Flow tail head ↔ ∃ source : E → V, SourceAssignment tail head source ∧
        ∀ v, FiberCount source v = 1 ∨ FiberCount source v = 4 := by
    rw [flow_iff_modular_orientation]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨sourceOf tail head r, fun e => ?_, fun v => ?_⟩
      · cases h : r e <;> simp [sourceOf, h]
      · have ht := reoriented_degree tail head r v
        rw [hd] at ht
        have hc := hr v
        change FiberCount (sourceOf tail head r) v % 3 =
          FiberCount (targetOf tail head r) v % 3 at hc
        omega
    · rintro ⟨source, hs, ho⟩
      let r : E → Bool := fun e => decide (source e = tail e)
      have he : sourceOf tail head r = source := by
        funext e
        by_cases ht : source e = tail e
        · simp [sourceOf, r, ht]
        · have hh := (hs e).resolve_left ht
          simpa only [sourceOf, r, ht, decide_false, Bool.false_eq_true, if_false] using hh.symm
      refine ⟨r, fun v => ?_⟩
      have ht := reoriented_degree tail head r v
      rw [he, hd] at ht
      have hc := ho v
      change FiberCount (sourceOf tail head r) v % 3 =
        FiberCount (targetOf tail head r) v % 3
      rw [he]
      omega


  let Internal (tail head : E → V) (S : Finset V) : Finset E :=
    univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)

  let Cut (tail head : E → V) (S : Finset V) : Finset E :=
    univ.filter (fun e => (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))

  have sum_fiber (f : E → V) (S : Finset V) :
      (∑ v ∈ S, FiberCount f v) = (univ.filter (fun e => f e ∈ S)).card := by
    change (∑ v ∈ S, ((univ : Finset E).bipartiteAbove (fun v e => f e = v) v).card) = _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    have he (e : E) : (S.bipartiteBelow (fun v e => f e = v) e).card =
        if f e ∈ S then 1 else 0 := by
      by_cases h : f e ∈ S
      · have eq : S.bipartiteBelow (fun v e => f e = v) e = {f e} := by
          ext v
          simp only [mem_bipartiteBelow, mem_singleton]
          exact ⟨fun hv => hv.2.symm, fun hv => ⟨hv ▸ h, hv.symm⟩⟩
        rw [eq, card_singleton, if_pos h]
      · have eq : S.bipartiteBelow (fun v e => f e = v) e = ∅ := by
          ext v
          simp only [mem_bipartiteBelow, notMem_empty, iff_false]
          rintro ⟨hv, rfl⟩
          exact h hv
        rw [eq, card_empty, if_neg h]
    simp_rw [he]
    rw [← sum_filter]
    simp


  have total_fiber (f : E → V) : (∑ v : V, FiberCount f v) = Fintype.card E := by
    rw [sum_fiber]
    simp

  have sum_degree_cut (tail head : E → V) (S : Finset V) :
      (∑ v ∈ S, Degree tail head v) =
        2 * (Internal tail head S).card + (Cut tail head S).card := by
    simp only [Degree, sum_add_distrib, sum_fiber, Internal, Cut]
    simp only [card_eq_sum_ones, sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [h, hh]

  have source_iff_internal_le (tail head : E → V) (d : V → ℕ)
      (htotal : (∑ v : V, d v) = Fintype.card E) :
      (∃ source : E → V, SourceAssignment tail head source ∧ ∀ v, FiberCount source v = d v) ↔
        ∀ S : Finset V, (Internal tail head S).card ≤ ∑ v ∈ S, d v := by
    classical
    constructor
    · rintro ⟨src, hs, heq⟩ S
      simp only [← heq, sum_fiber]
      refine card_le_card fun e he => ?_
      obtain ⟨_, ht, hh⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hs e with h | h
      · simpa only [h] using ht
      · simpa only [h] using hh
    · intro hcut
      let slots (S : Finset V) : Finset (Σ v : V, Fin (d v)) :=
        S.sigma (fun v => (univ : Finset (Fin (d v))))
      have hslots (S : Finset V) : (slots S).card = ∑ v ∈ S, d v := by
        simp [slots, card_sigma]
      let target (e : E) := slots {tail e, head e}
      have hall (T : Finset E) : T.card ≤ (T.biUnion target).card := by
        let S := T.image tail ∪ T.image head
        have hTS : T ⊆ Internal tail head S := by
          intro e he
          exact mem_filter.mpr ⟨mem_univ _, mem_union.mpr (Or.inl (mem_image_of_mem _ he)),
            mem_union.mpr (Or.inr (mem_image_of_mem _ he))⟩
        have heq : T.biUnion target = slots S := by
          ext a
          simp only [mem_biUnion, target, slots, S, mem_sigma, mem_univ, and_true,
            mem_union, mem_image, mem_insert, mem_singleton]
          constructor
          · rintro ⟨e, he, h | h⟩
            · exact Or.inl ⟨e, he, h.symm⟩
            · exact Or.inr ⟨e, he, h.symm⟩
          · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
            · exact ⟨e, he, Or.inl h.symm⟩
            · exact ⟨e, he, Or.inr h.symm⟩
        rw [heq, hslots]
        exact (card_le_card hTS).trans (hcut S)
      obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' target).mp hall
      let src (e : E) := (f e).fst
      refine ⟨src, fun e => ?_, ?_⟩
      · simpa [src, target, slots] using (mem_sigma.mp (hmem e)).1
      · have hle (v : V) : FiberCount src v ≤ d v := by
          have hS : ((univ.filter (fun e => src e = v)).map ⟨f, hf⟩) ⊆ slots {v} := by
            intro a ha
            obtain ⟨e, he, rfl⟩ := mem_map.mp ha
            exact mem_sigma.mpr ⟨mem_singleton.mpr (mem_filter.mp he).2, mem_univ _⟩
          have hc := card_le_card hS
          simpa [FiberCount, hslots] using hc
        have heq : (∑ v : V, FiberCount src v) = ∑ v : V, d v :=
          (total_fiber src).trans htotal.symm
        exact fun v => ((sum_eq_sum_iff_of_le (fun v _ => hle v)).mp heq) v (mem_univ _)


  let Quota (X : Finset V) (v : V) : ℕ := if v ∈ X then 4 else 1

  let BalancedCutBisection (tail head : E → V) (X : Finset V) : Prop :=
    2 * X.card = Fintype.card V ∧
      ∀ S : Finset V, 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤ (Cut tail head S).card

  have sum_quota (X S : Finset V) :
      (∑ v ∈ S, Quota X v) = S.card + 3 * (S ∩ X).card := by
    have h (v : V) : Quota X v = 1 + 3 * (if v ∈ X then 1 else 0) := by
      by_cases h : v ∈ X <;> simp [Quota, h]
    simp_rw [h]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter]
    simp [filter_mem_eq_inter]

  have total_degree_five (tail head : E → V) (hd : ∀ v, Degree tail head v = 5) :
      5 * Fintype.card V = 2 * Fintype.card E := by
    have h := sum_degree_cut tail head univ
    simp [hd, Internal, Cut] at h
    simpa only [Nat.mul_comm] using h

  have cut_compl (tail head : E → V) (S : Finset V) :
      Cut tail head Sᶜ = Cut tail head S := by
    ext e
    simp [Cut, or_comm]

  have five_regular_flow_iff_balanced_cut (tail head : E → V)
      (hd : ∀ v, Degree tail head v = 5) :
      Flow tail head ↔ ∃ X : Finset V, BalancedCutBisection tail head X := by
    classical
    rw [flow_five_iff_source tail head hd]
    have htotal := total_degree_five tail head hd
    constructor
    · rintro ⟨source, hs, ho⟩
      let X := univ.filter (fun v => FiberCount source v = 4)
      have hq : ∀ v, FiberCount source v = Quota X v := by
        intro v
        rcases ho v with h | h <;> simp [Quota, X, h]
      have ht := total_fiber source
      simp only [hq, sum_quota, card_univ, univ_inter] at ht
      have hbal : 2 * X.card = Fintype.card V := by omega
      refine ⟨X, hbal, fun S => ?_⟩
      have hquota : (∑ v : V, Quota X v) = Fintype.card E := by
        simpa only [hq] using total_fiber source
      have hAll := (source_iff_internal_le tail head (Quota X) hquota).mp ⟨source, hs, hq⟩
      have h₁ (T : Finset V) : 3 * T.card ≤ 6 * (T ∩ X).card + (Cut tail head T).card := by
        have hi := hAll T
        rw [sum_quota] at hi
        have hdeg := sum_degree_cut tail head T
        simp only [hd, sum_const, Nat.nsmul_eq_mul] at hdeg
        omega
      have hs := h₁ S
      have hc := h₁ Sᶜ
      rw [cut_compl, card_compl] at hc
      have hint : Sᶜ ∩ X = X \ S := by ext v; simp [and_comm]
      rw [hint] at hc
      have hx := card_sdiff_add_card_inter X S
      rw [inter_comm X S] at hx
      have hcard := card_le_univ S
      omega
    · rintro ⟨X, hbal, hdis⟩
      have hquota : (∑ v : V, Quota X v) = Fintype.card E := by
        rw [sum_quota, univ_inter, card_univ]
        omega
      have hcut (S : Finset V) : (Internal tail head S).card ≤ ∑ v ∈ S, Quota X v := by
        have hdeg := sum_degree_cut tail head S
        simp only [hd, sum_const, Nat.nsmul_eq_mul] at hdeg
        have hh := hdis S
        rw [sum_quota]
        omega
      obtain ⟨source, hs, hq⟩ := (source_iff_internal_le tail head (Quota X) hquota).mpr hcut
      refine ⟨source, hs, fun v => ?_⟩
      rw [hq]
      dsimp only [Quota]
      split <;> simp
  exact (five_regular_flow_iff_balanced_cut tail head hd).mpr hX

-- A counterexample has a 5-regular, 4-edge-connected representative.
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 6 →
    (¬ ∃ g : E → ZMod 3, (∀ e : E, g e ≠ 0) ∧
        ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), g e) =
          ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g e) →
      ∃ n m : ℕ, ∃ t h : Fin m → Fin n, EdgeConnected t h 4 ∧
        (∀ v, (Finset.univ.filter (fun e => t e = v)).card +
        (Finset.univ.filter (fun e => h e = v)).card = 5) ∧
        ¬ (∃ g : Fin m → ZMod 3, (∀ e : Fin m, g e ≠ 0) ∧
        ∀ v : Fin n, (∑ e ∈ Finset.univ.filter (fun e => h e = v), g e) =
          ∑ e ∈ Finset.univ.filter (fun e => t e = v), g e)

-- The 5-regular bisection claim, with one inequality per cut.
def H2 : Prop :=
  ∀ (n m : ℕ) (tail head : Fin m → Fin n), EdgeConnected tail head 4 →
    (∀ v, (Finset.univ.filter (fun e => tail e = v)).card +
        (Finset.univ.filter (fun e => head e = v)).card = 5) →
    ∃ X : Finset (Fin n), 2 * X.card = n ∧
        ∀ S : Finset (Fin n), 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
          (Finset.univ.filter (fun e =>
            (tail e ∈ S ∧ head e ∉ S) ∨ (tail e ∉ S ∧ head e ∈ S))).card

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2_H2_R1.H2 := by
  intro core solve V E _ _ _ tail head h4 h6
  by_contra bad
  obtain ⟨n, m, t, h, connected, degree, noflow⟩ := core V E tail head h4 h6 bad
  have split := solve n m t h connected degree
  apply noflow
  exact flow_of_bisection t h degree (by simpa only [Fintype.card_fin] using split)

end OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1
