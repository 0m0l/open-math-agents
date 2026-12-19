import OMAReductions.R_opg_5_flow_conjecture_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_opg_5_flow_conjecture_R1_H1_R1.H1` (Celmins 1984 / Kochol 2004):
Every loopless bridgeless subcubic multigraph on `4 ≤ |V| ≤ 27` vertices with a simple edge
admits a nowhere-zero `5`-flow.

Architecture of the proof:
1. Tutte lifting theorem: any nowhere-zero `ZMod 5`-flow lifts to an integer nowhere-zero `5`-flow.
2. Universal deletion-contraction theorem for `ZMod 5` port-flow counts `flowCount`.
3. Minimal counterexample reductions on `(|V|, |E|)`: loopless, `3`-regular, simple, no `2`-cut,
   no non-trivial `3`-cut (via `k = 3` deletion-contraction), and no non-trivial `4`-cut
   (via `k = 4` deletion-contraction and the three `2`-vertex tree gadgets).
4. Short-cycle elimination: explicit `ZMod 5`-flow on `K_4`, no `3`-cycle, no `4`-cycle,
   no `5`-cycle, no `6`-cycle, and no `7`-cycle (via the `(2, 2, 3)` reduction and an exact
   `k = 7` deletion-contraction identity verified over all `162` singleton-free partitions).
5. Moore bound for girth `≥ 8`: a `3`-regular simple graph of girth `≥ 8` has at least
   `2 + 4 + 8 + 16 = 30 > 27` vertices, contradiction.
-/

namespace OMA.P_opg_5_flow_conjecture_R1_H1_R1_H1

open OMA.S_opg_5_flow_conjecture
open OMA.R_opg_5_flow_conjecture_R1_H1_R1
open Classical

/-! ### Section 1: `ZMod 5` flows, incidence signs, degrees, and cuts -/

private def deg {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => head e = v)).card +
  (Finset.univ.filter (fun e => tail e = v)).card

private def incSign {V E : Type} [DecidableEq V] (tail head : E → V) (v : V) (e : E) : ZMod 5 :=
  (if head e = v then 1 else 0) - (if tail e = v then 1 else 0)

private def IsNZFlow5 {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (f : E → ZMod 5) : Prop :=
  (∀ e : E, f e ≠ 0) ∧
  ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
    ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e

private lemma isNZFlow5_iff_incSign {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ZMod 5) :
    IsNZFlow5 tail head f ↔
      (∀ e : E, f e ≠ 0) ∧ ∀ v : V, (∑ e : E, incSign tail head v e * f e) = 0 := by
  constructor <;> rintro ⟨hnz, hbal⟩ <;> refine ⟨hnz, fun v => ?_⟩
  · have hv := hbal v
    have hrew : (∑ e : E, incSign tail head v e * f e) =
        (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) -
        (∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e) := by
      simp only [incSign, sub_mul, Finset.sum_sub_distrib, Finset.sum_filter]
      congr 1 <;> refine Finset.sum_congr rfl (fun e _ => by split_ifs <;> simp)
    rw [hrew, hv, sub_self]
  · have hv := hbal v
    have hrew : (∑ e : E, incSign tail head v e * f e) =
        (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) -
        (∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e) := by
      simp only [incSign, sub_mul, Finset.sum_sub_distrib, Finset.sum_filter]
      congr 1 <;> refine Finset.sum_congr rfl (fun e _ => by split_ifs <;> simp)
    rw [hrew] at hv
    exact sub_eq_zero.mp hv

private lemma zmod5_mul_ne_zero {a b : ZMod 5} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  revert a b; decide

private def zmod5Inv (a : ZMod 5) : ZMod 5 := a * a * a

private lemma zmod5Inv_ne_zero {a : ZMod 5} (ha : a ≠ 0) : zmod5Inv a ≠ 0 := by
  revert a ha; decide

private lemma zmod5Inv_mul {a : ZMod 5} (ha : a ≠ 0) : zmod5Inv a * a = 1 := by
  revert a ha; decide

private lemma isNZFlow5_smul {V E : Type} [Fintype E] [DecidableEq V]
    {tail head : E → V} {f : E → ZMod 5} (hf : IsNZFlow5 tail head f)
    {c : ZMod 5} (hc : c ≠ 0) :
    IsNZFlow5 tail head (fun e => c * f e) := by
  rw [isNZFlow5_iff_incSign] at hf ⊢
  refine ⟨fun e => zmod5_mul_ne_zero hc (hf.1 e), fun v => ?_⟩
  have h1 : (∑ e : E, incSign tail head v e * (c * f e)) =
      c * ∑ e : E, incSign tail head v e * f e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => by ring)
  rw [h1, hf.2 v, mul_zero]

private lemma incSign_self_sq {V E : Type} [DecidableEq V] {tail head : E → V}
    {u v : V} {e : E} (hne : tail e ≠ head e)
    (hend : (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)) :
    incSign tail head u e * incSign tail head u e = 1 := by
  rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have huv : u ≠ v := by rw [← ht, ← hh]; exact hne
    simp [incSign, ht, hh, huv.symm]
  · have hvu : v ≠ u := by rw [← ht, ← hh]; exact hne
    simp [incSign, ht, hh, hvu]

private lemma incSign_ne_zero_of_end {V E : Type} [DecidableEq V] {tail head : E → V}
    {u v : V} {e : E} (hne : tail e ≠ head e)
    (hend : (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)) :
    incSign tail head u e ≠ 0 := by
  intro h0
  have hsq := incSign_self_sq hne hend
  rw [h0, zero_mul] at hsq
  exact (by decide : (0 : ZMod 5) ≠ 1) hsq

private lemma incSign_other_end {V E : Type} [DecidableEq V] {tail head : E → V}
    {u v : V} {e : E} (hne : tail e ≠ head e)
    (hend : (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)) :
    incSign tail head v e = -incSign tail head u e := by
  rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have huv : u ≠ v := by rw [← ht, ← hh]; exact hne
    simp [incSign, ht, hh, huv, huv.symm]
  · have hvu : v ≠ u := by rw [← ht, ← hh]; exact hne
    simp [incSign, ht, hh, hvu, hvu.symm]

private lemma incSign_eq_zero_of_ne {V E : Type} [DecidableEq V] {tail head : E → V}
    {v : V} {e : E} (ht : tail e ≠ v) (hh : head e ≠ v) :
    incSign tail head v e = 0 := by
  simp [incSign, ht, hh]

private def cutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S))

private def innerEdges {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)

private lemma cutEdges_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) :
    cutEdges tail head Sᶜ = cutEdges tail head S := by
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  tauto

private lemma bridgeless_iff_no_cut1 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) :
    Bridgeless tail head ↔ ∀ S : Finset V, (cutEdges tail head S).card ≠ 1 := by
  constructor
  · intro hbr S hcard
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard
    have he_mem : e ∈ cutEdges tail head S := by rw [he_eq]; exact Finset.mem_singleton_self e
    have hstep : ∀ x y : V, AdjWithout tail head e x y → (x ∈ S ↔ y ∈ S) := by
      rintro x y ⟨e', he'ne, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · constructor <;> intro hxy
        · by_contra hy
          have hmem : e' ∈ cutEdges tail head S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht ▸ hxy, hh ▸ hy⟩⟩
          rw [he_eq, Finset.mem_singleton] at hmem
          exact he'ne hmem
        · by_contra hx
          have hmem : e' ∈ cutEdges tail head S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh ▸ hxy, ht ▸ hx⟩⟩
          rw [he_eq, Finset.mem_singleton] at hmem
          exact he'ne hmem
      · constructor <;> intro hxy
        · by_contra hy
          have hmem : e' ∈ cutEdges tail head S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh ▸ hxy, ht ▸ hy⟩⟩
          rw [he_eq, Finset.mem_singleton] at hmem
          exact he'ne hmem
        · by_contra hx
          have hmem : e' ∈ cutEdges tail head S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht ▸ hxy, hh ▸ hx⟩⟩
          rw [he_eq, Finset.mem_singleton] at hmem
          exact he'ne hmem
    have hrtc : ∀ x y : V, Relation.ReflTransGen (AdjWithout tail head e) x y →
        (x ∈ S ↔ y ∈ S) := by
      intro x y hxy
      induction hxy with
      | refl => exact Iff.rfl
      | tail _ hstep' ih => exact ih.trans (hstep _ _ hstep')
    have hsame := hrtc (tail e) (head e) (hbr e)
    have hcut := (Finset.mem_filter.mp he_mem).2
    rcases hcut with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · exact hh (hsame.mp ht)
    · exact ht (hsame.mpr hh)
  · intro hno e
    by_contra hnot
    let S : Finset V :=
      Finset.univ.filter (fun w => Relation.ReflTransGen (AdjWithout tail head e) (tail e) w)
    have htS : tail e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hhS : head e ∉ S := fun h => hnot (Finset.mem_filter.mp h).2
    have hcut_eq : cutEdges tail head S = {e} := by
      ext e'
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hcross
        by_contra hne
        rcases hcross with ⟨ht', hh'⟩ | ⟨hh', ht'⟩
        · have h1 := (Finset.mem_filter.mp ht').2
          have h2 : AdjWithout tail head e (tail e') (head e') := ⟨e', hne, Or.inl ⟨rfl, rfl⟩⟩
          exact hh' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.tail h2⟩)
        · have h1 := (Finset.mem_filter.mp hh').2
          have h2 : AdjWithout tail head e (head e') (tail e') := ⟨e', hne, Or.inr ⟨rfl, rfl⟩⟩
          exact ht' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.tail h2⟩)
      · rintro rfl
        exact Or.inl ⟨htS, hhS⟩
    exact hno S (by rw [hcut_eq, Finset.card_singleton])

private lemma sum_deg_eq_two_inner_add_cut {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) :
    (∑ v ∈ S, deg tail head v) =
      2 * (innerEdges tail head S).card + (cutEdges tail head S).card := by
  have h1 : (∑ v ∈ S, (Finset.univ.filter (fun e => head e = v)).card) =
      (Finset.univ.filter (fun e => head e ∈ S)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : head e ∈ S
    · rw [if_pos h, Finset.sum_ite_eq S (head e), if_pos h]
    · rw [if_neg h, Finset.sum_ite_eq S (head e), if_neg h]
  have h2 : (∑ v ∈ S, (Finset.univ.filter (fun e => tail e = v)).card) =
      (Finset.univ.filter (fun e => tail e ∈ S)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : tail e ∈ S
    · rw [if_pos h, Finset.sum_ite_eq S (tail e), if_pos h]
    · rw [if_neg h, Finset.sum_ite_eq S (tail e), if_neg h]
  have hsum : (∑ v ∈ S, deg tail head v) =
      ∑ e : E, ((if head e ∈ S then 1 else 0) + (if tail e ∈ S then 1 else 0)) := by
    unfold deg
    rw [Finset.sum_add_distrib, h1, h2, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
  have hrhs : 2 * (innerEdges tail head S).card + (cutEdges tail head S).card =
      ∑ e : E, (2 * (if tail e ∈ S ∧ head e ∈ S then 1 else 0) +
        (if (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S) then 1 else 0)) := by
    simp only [innerEdges, cutEdges, Finset.card_filter, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsum, hrhs]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh]

private lemma sum_deg_univ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) :
    (∑ v : V, deg tail head v) = 2 * Fintype.card E := by
  have h := sum_deg_eq_two_inner_add_cut tail head Finset.univ
  have hin : innerEdges tail head Finset.univ = Finset.univ := by
    ext e; simp [innerEdges]
  have hcut : cutEdges tail head Finset.univ = ∅ := by
    ext e; simp [cutEdges]
  rw [hin, hcut, Finset.card_univ, Finset.card_empty, add_zero] at h
  exact h

private lemma deg_eq_cut_singleton {V E : Type} [Fintype E] [DecidableEq V]
    {tail head : E → V} (hloop : ∀ e, tail e ≠ head e) (v : V) :
    deg tail head v = (cutEdges tail head {v}).card := by
  have h := sum_deg_eq_two_inner_add_cut tail head {v}
  rw [Finset.sum_singleton] at h
  have hin : innerEdges tail head {v} = ∅ := by
    ext e
    simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    intro ht hh
    exact hloop e (ht.trans hh.symm)
  rw [hin, Finset.card_empty, mul_zero, zero_add] at h
  exact h

/-! ### Section 2: Tutte lifting theorem (`ZMod 5`-flow to integer `5`-flow) -/

private def intBal {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (g : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => head e = v), g e) -
  (∑ e ∈ Finset.univ.filter (fun e => tail e = v), g e)

private lemma sum_intBal_eq_zero {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ℤ) :
    (∑ v : V, intBal tail head g v) = 0 := by
  simp only [intBal, Finset.sum_sub_distrib, Finset.sum_filter]
  have h1 : ∀ f : E → V, (∑ v : V, ∑ e : E, if f e = v then g e else 0) = ∑ e : E, g e := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_ite_eq Finset.univ (f e)]
    simp
  rw [h1 head, h1 tail, sub_self]

private lemma sum_intBal_subset {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ℤ) (R : Finset V) :
    (∑ v ∈ R, intBal tail head g v) =
      ∑ e : E, ((if head e ∈ R then g e else 0) - (if tail e ∈ R then g e else 0)) := by
  simp only [intBal, Finset.sum_sub_distrib, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := R)]
  congr 1 <;> refine Finset.sum_congr rfl (fun e _ => ?_)
  · by_cases h : head e ∈ R
    · rw [if_pos h, Finset.sum_ite_eq R (head e), if_pos h]
    · rw [if_neg h, Finset.sum_ite_eq R (head e), if_neg h]
  · by_cases h : tail e ∈ R
    · rw [if_pos h, Finset.sum_ite_eq R (tail e), if_pos h]
    · rw [if_neg h, Finset.sum_ite_eq R (tail e), if_neg h]

private def ResStep {V E : Type} (tail head : E → V) (g : E → ℤ) (u w : V) : Prop :=
  (∃ e : E, head e = u ∧ tail e = w ∧ 0 < g e) ∨
  (∃ e : E, tail e = u ∧ head e = w ∧ g e < 0)

private def IsResPath {V E : Type} (tail head : E → V) (g : E → ℤ) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => ResStep tail head g x y ∧ IsResPath tail head g (y :: rest)

private lemma isResPath_append_singleton {V E : Type} {tail head : E → V} {g : E → ℤ}
    {L : List V} {a b : V} (hL : IsResPath tail head g L)
    (hlast : L.getLast? = some a) (hab : ResStep tail head g a b) :
    IsResPath tail head g (L ++ [b]) := by
  induction L with
  | nil => simp at hlast
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨hab, trivial⟩
    | cons y ys =>
      exact ⟨hL.1, ih hL.2 (by simpa using hlast)⟩

private lemma isResPath_suffix {V E : Type} {tail head : E → V} {g : E → ℤ}
    {A B : List V} (h : IsResPath tail head g (A ++ B)) : IsResPath tail head g B := by
  induction A with
  | nil => simpa using h
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => trivial
      | cons b bs => exact h.2
    | cons a2 as2 => exact ih h.2

private lemma isResPath_shortcut {V E : Type} {tail head : E → V} {g : E → ℤ} :
    ∀ (L : List V) (a b : V), ¬ L.Nodup → L.head? = some a → L.getLast? = some b →
      IsResPath tail head g L →
      ∃ L' : List V, L'.length < L.length ∧ L'.head? = some a ∧ L'.getLast? = some b ∧
        IsResPath tail head g L' := by
  intro L
  induction L with
  | nil => intro _ _ hnd; exact (hnd List.nodup_nil).elim
  | cons x xs ih =>
    intro a b hnd hh hl hpath
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    by_cases hxmem : x ∈ xs
    · obtain ⟨A, B, hxs⟩ := List.append_of_mem hxmem
      refine ⟨x :: B, ?_, rfl, ?_, ?_⟩
      · rw [hxs]; simp
      · rw [hxs] at hl
        have hne : x :: B ≠ [] := List.cons_ne_nil x B
        have h1 : (x :: (A ++ x :: B)).getLast? = (A ++ x :: B).getLast? := by
          cases A <;> simp
        rw [h1, List.getLast?_append_of_ne_nil _ hne] at hl
        exact hl
      · rw [hxs] at hpath
        exact isResPath_suffix (A := x :: A) (B := x :: B) (by simpa using hpath)
    · have hnd_xs : ¬ xs.Nodup := fun h => hnd (List.nodup_cons.mpr ⟨hxmem, h⟩)
      cases xs with
      | nil => exact (hnd_xs List.nodup_nil).elim
      | cons y ys =>
        have hl' : (y :: ys).getLast? = some b := by simpa using hl
        obtain ⟨L', hlen', hh', hl'', hpath'⟩ := ih y b hnd_xs rfl hl' hpath.2
        cases L' with
        | nil => simp at hh'
        | cons z zs =>
          simp only [List.head?_cons, Option.some.injEq] at hh'
          subst hh'
          exact ⟨x :: z :: zs, by simp at hlen' ⊢; omega, rfl, by simpa using hl'', ⟨hpath.1, hpath'⟩⟩

private lemma abs_sub_five_of_pos {a : ℤ} (hpos : 0 < a) (hlt : |a| < 5) :
    0 < |a - 5| ∧ |a - 5| < 5 := by
  rw [abs_of_pos hpos] at hlt
  rw [abs_of_neg (by omega)]
  omega

private lemma abs_add_five_of_neg {a : ℤ} (hneg : a < 0) (hlt : |a| < 5) :
    0 < |a + 5| ∧ |a + 5| < 5 := by
  rw [abs_of_neg hneg] at hlt
  rw [abs_of_pos (by omega)]
  omega

private lemma res_flip_exists {V E : Type} [Fintype E] [DecidableEq V]
    {tail head : E → V} {g : E → ℤ} {u w : V}
    (hstep : ResStep tail head g u w) (hbd : ∀ e, 0 < |g e| ∧ |g e| < 5) :
    ∃ g' : E → ℤ, (∀ e, 0 < |g' e| ∧ |g' e| < 5) ∧
      (∀ e, (g' e : ZMod 5) = (g e : ZMod 5)) ∧
      (∀ v : V, intBal tail head g' v =
        intBal tail head g v - (if v = u then 5 else 0) + (if v = w then 5 else 0)) := by
  rcases hstep with ⟨e₀, hh, ht, hpos⟩ | ⟨e₀, ht, hh, hneg⟩
  · refine ⟨fun e => if e = e₀ then g e₀ - 5 else g e, ?_, ?_, ?_⟩
    · intro e
      by_cases he : e = e₀
      · rw [he]; simp only [ite_true]
        exact abs_sub_five_of_pos hpos (hbd e₀).2
      · simp only [he, ite_false]; exact hbd e
    · intro e
      by_cases he : e = e₀
      · rw [he]; simp only [ite_true, Int.cast_sub, Int.cast_ofNat]
        have h5 : (5 : ZMod 5) = 0 := by decide
        rw [h5, sub_zero]
      · simp [he]
    · intro v
      have hsub : intBal tail head (fun e => if e = e₀ then g e₀ - 5 else g e) v -
          intBal tail head g v = -(if v = u then 5 else 0) + (if v = w then 5 else 0) := by
        simp only [intBal, Finset.sum_filter]
        have hrew : ∀ (p : E → V),
            (∑ e : E, if p e = v then (if e = e₀ then g e₀ - 5 else g e) else 0) -
            (∑ e : E, if p e = v then g e else 0) =
            -(if p e₀ = v then (5 : ℤ) else 0) := by
          intro p
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single e₀]
          · simp only [ite_true]; split_ifs <;> ring
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ e₀)).elim
        have hh' := hrew head
        have ht' := hrew tail
        rw [hh] at hh'
        rw [ht] at ht'
        have heq_u : (u = v) ↔ (v = u) := eq_comm
        have heq_w : (w = v) ↔ (v = w) := eq_comm
        simp only [heq_u, heq_w] at hh' ht'
        linarith
      linarith
  · refine ⟨fun e => if e = e₀ then g e₀ + 5 else g e, ?_, ?_, ?_⟩
    · intro e
      by_cases he : e = e₀
      · rw [he]; simp only [ite_true]
        exact abs_add_five_of_neg hneg (hbd e₀).2
      · simp only [he, ite_false]; exact hbd e
    · intro e
      by_cases he : e = e₀
      · rw [he]; simp only [ite_true, Int.cast_add, Int.cast_ofNat]
        have h5 : (5 : ZMod 5) = 0 := by decide
        rw [h5, add_zero]
      · simp [he]
    · intro v
      have hsub : intBal tail head (fun e => if e = e₀ then g e₀ + 5 else g e) v -
          intBal tail head g v = -(if v = u then 5 else 0) + (if v = w then 5 else 0) := by
        simp only [intBal, Finset.sum_filter]
        have hrew : ∀ (p : E → V),
            (∑ e : E, if p e = v then (if e = e₀ then g e₀ + 5 else g e) else 0) -
            (∑ e : E, if p e = v then g e else 0) =
            (if p e₀ = v then (5 : ℤ) else 0) := by
          intro p
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single e₀]
          · simp only [ite_true]; split_ifs <;> ring
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ e₀)).elim
        have hh' := hrew head
        have ht' := hrew tail
        rw [hh] at hh'
        rw [ht] at ht'
        have heq_u : (u = v) ↔ (v = u) := eq_comm
        have heq_w : (w = v) ↔ (v = w) := eq_comm
        simp only [heq_u, heq_w] at hh' ht'
        linarith
      linarith

/-- Tutte lifting theorem: every nowhere-zero `ZMod 5`-flow lifts to an integer nowhere-zero
`5`-flow. -/
private lemma lift_zmod5_flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {f : E → ZMod 5} (hf : IsNZFlow5 tail head f) :
    ∃ g : E → ℤ, IsNowhereZeroFlow tail head 5 g := by
  have hmod5 : ∀ g : E → ℤ, (∀ e, (g e : ZMod 5) = f e) → ∀ v : V, (5 : ℤ) ∣ intBal tail head g v := by
    intro g hg v
    have h0 : ((intBal tail head g v : ℤ) : ZMod 5) = 0 := by
      simp only [intBal, Int.cast_sub, Int.cast_sum, hg]
      rw [hf.2 v, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
  let pot : (E → ℤ) → ℕ := fun g => ∑ v : V, (intBal tail head g v).natAbs
  have hstep_drop : ∀ g : E → ℤ, (∀ e, 0 < |g e| ∧ |g e| < 5) →
      (∀ e, (g e : ZMod 5) = f e) → 0 < pot g →
      ∃ g' : E → ℤ, (∀ e, 0 < |g' e| ∧ |g' e| < 5) ∧
        (∀ e, (g' e : ZMod 5) = f e) ∧ pot g' < pot g := by
    intro g hbd hmod hpos
    -- Find a vertex `v₀` with `intBal g v₀ > 0`.
    have hex_pos : ∃ v₀ : V, 0 < intBal tail head g v₀ := by
      by_contra hall
      push_neg at hall
      have hsum0 := sum_intBal_eq_zero tail head g
      have hzero : ∀ v : V, intBal tail head g v = 0 := by
        intro v
        have hle := Finset.sum_le_sum (s := Finset.univ.erase v) (fun u _ => hall u)
        simp only [Finset.sum_const_zero] at hle
        have hsp := Finset.add_sum_erase Finset.univ (intBal tail head g) (Finset.mem_univ v)
        linarith [hall v]
      have hpot0 : pot g = 0 := Finset.sum_eq_zero (fun v _ => by simp [hzero v])
      omega
    obtain ⟨v₀, hv₀_pos⟩ := hex_pos
    have hv₀_ge5 : 5 ≤ intBal tail head g v₀ := by
      obtain ⟨k, hk⟩ := hmod5 g hmod v₀
      omega
    let R : Finset V :=
      Finset.univ.filter (fun w => Relation.ReflTransGen (ResStep tail head g) v₀ w)
    have hv₀R : v₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    -- Either some `w ∈ R` has `intBal g w < 0`, or all `w ∈ R` have `intBal g w ≥ 0` (impossible).
    by_cases hneg_ex : ∃ w ∈ R, intBal tail head g w < 0
    · -- Prove by induction on the ReflTransGen path to `w` that we can strictly drop `pot g`,
      -- wait: along a path `v₀ → ... → w`, the first vertex `w` with `intBal < 0` might have
      -- intermediate vertices with `intBal = 0` or `> 0`; flipping the single step INTO `w`
      -- (from `u` with `intBal g u ≥ 0` to `w` with `intBal g w ≤ -5`) might not drop `pot`
      -- if `intBal g u = 0`. Instead, we prove by induction on `n` that any `n`-step path
      -- `v₀ = x₀ → ... → x_n = w` with `intBal g x_i ≥ 0` for `i < n` and `intBal g w < 0`
      -- either has a step from `intBal > 0` to `intBal < 0` (immediate drop), OR we take a
      -- simple path (minimum length) and flip all edges on the path simultaneously!
      -- Even simpler: prove by induction on path length `r` that for ANY `r ≥ 1` and ANY
      -- `x : Fin (r + 1) → V` with `x 0 = v₀`, `intBal g (x r) < 0`, and `ResStep g (x i) (x (i+1))`,
      -- we get `g'` with `pot g' < pot g`!
      have hpath : ∀ r : ℕ, ∀ (L : List V), L.length = r + 1 →
          L.head? = some v₀ → (∃ w, L.getLast? = some w ∧ intBal tail head g w < 0) →
          IsResPath tail head g L →
          ∃ g' : E → ℤ, (∀ e, 0 < |g' e| ∧ |g' e| < 5) ∧
            (∀ e, (g' e : ZMod 5) = f e) ∧ pot g' < pot g := by
        intro r
        induction r using Nat.strongRecOn with
        | ind r ih =>
          intro L hlen hhead ⟨w, hlast, hw_neg⟩ hchain
          by_cases hnodup : L.Nodup
          · have hchain_flip : ∀ (M : List V) (a b : V), M.Nodup → IsResPath tail head g M →
                M.head? = some a → M.getLast? = some b → a ≠ b →
                ∀ (g₁ : E → ℤ), (∀ e, 0 < |g₁ e| ∧ |g₁ e| < 5) →
                  (∀ e, (g₁ e : ZMod 5) = f e) →
                  (∀ e, (head e ∈ M ∧ tail e ∈ M) → g₁ e = g e) →
                  ∃ g' : E → ℤ, (∀ e, 0 < |g' e| ∧ |g' e| < 5) ∧
                    (∀ e, (g' e : ZMod 5) = f e) ∧
                    (∀ v, intBal tail head g' v =
                      intBal tail head g₁ v - (if v = a then 5 else 0) + (if v = b then 5 else 0)) := by
              intro M
              induction M with
              | nil => intro _ _ _ _ hh; simp at hh
              | cons x xs ihM =>
                intro a b hnd hch hh hl hab g₁ hbd₁ hmod₁ hag
                simp only [List.head?_cons, Option.some.injEq] at hh
                subst hh
                cases xs with
                | nil =>
                  simp only [List.getLast?_singleton, Option.some.injEq] at hl
                  exact (hab hl).elim
                | cons y ys =>
                  rcases hch with ⟨hxy, hch_tail⟩
                  rw [List.nodup_cons] at hnd
                  rcases hnd with ⟨hx_not, hnd_tail⟩
                  have hxy₁ : ResStep tail head g₁ x y := by
                    rcases hxy with ⟨e, hhe, hte, hpe⟩ | ⟨e, hte, hhe, hne⟩
                    · have heq : g₁ e = g e := hag e ⟨hhe ▸ List.mem_cons_self, hte ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩
                      exact Or.inl ⟨e, hhe, hte, heq ▸ hpe⟩
                    · have heq : g₁ e = g e := hag e ⟨hhe ▸ List.mem_cons_of_mem _ List.mem_cons_self, hte ▸ List.mem_cons_self⟩
                      exact Or.inr ⟨e, hte, hhe, heq ▸ hne⟩
                  by_cases hyb : y = b
                  · have hys_nil : ys = [] := by
                      cases ys with
                      | nil => rfl
                      | cons z zs =>
                        exfalso
                        have hb_mem : b ∈ z :: zs := List.mem_of_getLast? (by simpa using hl)
                        rw [← hyb] at hb_mem
                        exact (List.nodup_cons.mp hnd_tail).1 hb_mem
                    subst hys_nil hyb
                    obtain ⟨g', hbd', hmod', hbal'⟩ := res_flip_exists hxy₁ hbd₁
                    exact ⟨g', hbd', fun e => (hmod' e).trans (hmod₁ e), hbal'⟩
                  · obtain ⟨g₂, hbd₂, hmod₂, hbal₂, hag₂⟩ : ∃ g₂ : E → ℤ,
                        (∀ e, 0 < |g₂ e| ∧ |g₂ e| < 5) ∧
                        (∀ e, (g₂ e : ZMod 5) = f e) ∧
                        (∀ v, intBal tail head g₂ v =
                          intBal tail head g₁ v - (if v = x then 5 else 0) + (if v = y then 5 else 0)) ∧
                        (∀ e, (head e ∈ y :: ys ∧ tail e ∈ y :: ys) → g₂ e = g e) := by
                      rcases hxy₁ with ⟨e₀, hhe, hte, hpe⟩ | ⟨e₀, hte, hhe, hne⟩
                      · refine ⟨fun e => if e = e₀ then g₁ e₀ - 5 else g₁ e, ?_, ?_, ?_, ?_⟩
                        · intro e; by_cases he : e = e₀
                          · rw [he]; simp only [ite_true]; exact abs_sub_five_of_pos hpe (hbd₁ e₀).2
                          · simp only [he, ite_false]; exact hbd₁ e
                        · intro e; by_cases he : e = e₀
                          · rw [he]; simp only [ite_true, Int.cast_sub, Int.cast_ofNat]
                            have h5 : (5 : ZMod 5) = 0 := by decide
                            rw [hmod₁ e₀, h5, sub_zero]
                          · simp only [he, ite_false]; exact hmod₁ e
                        · intro v
                          have hsub : intBal tail head (fun e => if e = e₀ then g₁ e₀ - 5 else g₁ e) v -
                              intBal tail head g₁ v = -(if v = x then 5 else 0) + (if v = y then 5 else 0) := by
                            simp only [intBal, Finset.sum_filter]
                            have hrew : ∀ (p : E → V),
                                (∑ e : E, if p e = v then (if e = e₀ then g₁ e₀ - 5 else g₁ e) else 0) -
                                (∑ e : E, if p e = v then g₁ e else 0) = -(if p e₀ = v then (5 : ℤ) else 0) := by
                              intro p; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e₀]
                              · simp only [ite_true]; split_ifs <;> ring
                              · intro b _ hb; simp [hb]
                              · intro h; exact (h (Finset.mem_univ e₀)).elim
                            have hh' := hrew head; have ht' := hrew tail
                            rw [hhe] at hh'; rw [hte] at ht'
                            have hx' : (x = v) ↔ (v = x) := eq_comm
                            have hy' : (y = v) ↔ (v = y) := eq_comm
                            simp only [hx', hy'] at hh' ht'; linarith
                          linarith
                        · intro e ⟨hhe', hte'⟩
                          have hene : e ≠ e₀ := by rintro rfl; exact hx_not (hhe ▸ hhe')
                          simp only [hene, ite_false]
                          exact hag e ⟨List.mem_cons_of_mem _ hhe', List.mem_cons_of_mem _ hte'⟩
                      · refine ⟨fun e => if e = e₀ then g₁ e₀ + 5 else g₁ e, ?_, ?_, ?_, ?_⟩
                        · intro e; by_cases he : e = e₀
                          · rw [he]; simp only [ite_true]; exact abs_add_five_of_neg hne (hbd₁ e₀).2
                          · simp only [he, ite_false]; exact hbd₁ e
                        · intro e; by_cases he : e = e₀
                          · rw [he]; simp only [ite_true, Int.cast_add, Int.cast_ofNat]
                            have h5 : (5 : ZMod 5) = 0 := by decide
                            rw [hmod₁ e₀, h5, add_zero]
                          · simp only [he, ite_false]; exact hmod₁ e
                        · intro v
                          have hsub : intBal tail head (fun e => if e = e₀ then g₁ e₀ + 5 else g₁ e) v -
                              intBal tail head g₁ v = -(if v = x then 5 else 0) + (if v = y then 5 else 0) := by
                            simp only [intBal, Finset.sum_filter]
                            have hrew : ∀ (p : E → V),
                                (∑ e : E, if p e = v then (if e = e₀ then g₁ e₀ + 5 else g₁ e) else 0) -
                                (∑ e : E, if p e = v then g₁ e else 0) = (if p e₀ = v then (5 : ℤ) else 0) := by
                              intro p; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e₀]
                              · simp only [ite_true]; split_ifs <;> ring
                              · intro b _ hb; simp [hb]
                              · intro h; exact (h (Finset.mem_univ e₀)).elim
                            have hh' := hrew head; have ht' := hrew tail
                            rw [hhe] at hh'; rw [hte] at ht'
                            have hx' : (x = v) ↔ (v = x) := eq_comm
                            have hy' : (y = v) ↔ (v = y) := eq_comm
                            simp only [hx', hy'] at hh' ht'; linarith
                          linarith
                        · intro e ⟨hhe', hte'⟩
                          have hene : e ≠ e₀ := by rintro rfl; exact hx_not (hte ▸ hte')
                          simp only [hene, ite_false]
                          exact hag e ⟨List.mem_cons_of_mem _ hhe', List.mem_cons_of_mem _ hte'⟩
                    have hl' : (y :: ys).getLast? = some b := by simpa using hl
                    obtain ⟨g', hbd', hmod', hbal'⟩ :=
                      ihM y b hnd_tail hch_tail rfl hl' hyb g₂ hbd₂ hmod₂ hag₂
                    refine ⟨g', hbd', hmod', fun v => ?_⟩
                    rw [hbal' v, hbal₂ v]
                    ring
            have hv₀w : v₀ ≠ w := fun h => by subst h; omega
            obtain ⟨g', hbd', hmod', hbal'⟩ :=
              hchain_flip L v₀ w hnodup hchain hhead hlast hv₀w g hbd hmod (fun _ _ => rfl)
            have hw_le5 : intBal tail head g w ≤ -5 := by
              obtain ⟨k, hk⟩ := hmod5 g hmod w
              omega
            refine ⟨g', hbd', hmod', ?_⟩
            dsimp only [pot]
            have hle : ∀ v : V, (intBal tail head g' v).natAbs ≤ (intBal tail head g v).natAbs := by
              intro v
              rw [hbal' v]
              by_cases h1 : v = v₀
              · subst h1; simp only [ite_true, hv₀w, ite_false]; omega
              · by_cases h2 : v = w
                · subst h2; simp only [ite_true, h1, ite_false]; omega
                · simp [h1, h2]
            have hlt : (intBal tail head g' v₀).natAbs < (intBal tail head g v₀).natAbs := by
              rw [hbal' v₀]; simp only [ite_true, hv₀w, ite_false]; omega
            exact Finset.sum_lt_sum (fun v _ => hle v) ⟨v₀, Finset.mem_univ v₀, hlt⟩
          · obtain ⟨L', hlen', hhead', hlast', hchain'⟩ :=
              isResPath_shortcut L v₀ w hnodup hhead hlast hchain
            have hpos' : 1 ≤ L'.length := by
              cases L' with
              | nil => simp at hhead'
              | cons _ _ => simp
            exact ih (L'.length - 1) (by omega) L' (by omega) hhead' ⟨w, hlast', hw_neg⟩ hchain'
      obtain ⟨w, hwR, hw_neg⟩ := hneg_ex
      have hrtc := (Finset.mem_filter.mp hwR).2
      have hlist_of_rtc : ∀ u : V, Relation.ReflTransGen (ResStep tail head g) v₀ u →
          ∃ L : List V, L ≠ [] ∧ L.head? = some v₀ ∧ L.getLast? = some u ∧
            IsResPath tail head g L := by
        intro u hu
        induction hu with
        | refl => exact ⟨[v₀], by simp, rfl, rfl, trivial⟩
        | @tail a b _ hab ihu =>
          obtain ⟨L, hne, hhd, hlt, hch⟩ := ihu
          refine ⟨L ++ [b], by simp, by simp [List.head?_append_of_ne_nil _ hne, hhd], by simp,
            isResPath_append_singleton hch hlt hab⟩
      obtain ⟨L, hne, hhd, hlt, hch⟩ := hlist_of_rtc w hrtc
      have hLpos : 1 ≤ L.length := List.length_pos_of_ne_nil hne
      exact hpath (L.length - 1) L (by omega) hhd ⟨w, hlt, hw_neg⟩ hch
    · -- No `w ∈ R` has `intBal g w < 0` → sum over `R` is `≥ 5` yet `≤ 0`!
      push_neg at hneg_ex
      have hsum_ge : 5 ≤ ∑ w ∈ R, intBal tail head g w := by
        calc (5 : ℤ) ≤ intBal tail head g v₀ := hv₀_ge5
          _ ≤ intBal tail head g v₀ + ∑ w ∈ R.erase v₀, intBal tail head g w := by
            have hnn : 0 ≤ ∑ w ∈ R.erase v₀, intBal tail head g w :=
              Finset.sum_nonneg (fun w hw => hneg_ex w (Finset.mem_of_mem_erase hw))
            linarith
          _ = ∑ w ∈ R, intBal tail head g w :=
            Finset.add_sum_erase R (intBal tail head g) hv₀R
      have hsum_le : ∑ w ∈ R, intBal tail head g w ≤ 0 := by
        rw [sum_intBal_subset]
        refine Finset.sum_nonpos (fun e _ => ?_)
        by_cases hh : head e ∈ R <;> by_cases ht : tail e ∈ R
        · simp [hh, ht]
        · simp only [hh, ht, ite_true, ite_false, sub_zero]
          by_contra hgt
          push_neg at hgt
          have h1 := (Finset.mem_filter.mp hh).2
          have h2 : ResStep tail head g (head e) (tail e) := Or.inl ⟨e, rfl, rfl, hgt⟩
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.tail h2⟩)
        · simp only [hh, ht, ite_false, ite_true, zero_sub, neg_nonpos]
          by_contra hlt
          push_neg at hlt
          have h1 := (Finset.mem_filter.mp ht).2
          have h2 : ResStep tail head g (tail e) (head e) := Or.inr ⟨e, rfl, rfl, hlt⟩
          exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.tail h2⟩)
        · simp [hh, ht]
      linarith
  -- Strong induction on `pot g` starting from `g₀ e := ((f e).val : ℤ)`!
  have hstrong : ∀ p : ℕ, ∀ g : E → ℤ, pot g = p →
      (∀ e, 0 < |g e| ∧ |g e| < 5) → (∀ e, (g e : ZMod 5) = f e) →
      ∃ g' : E → ℤ, IsNowhereZeroFlow tail head 5 g' := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro g hp hbd hmod
      by_cases hp0 : p = 0
      · refine ⟨g, hbd, fun v => ?_⟩
        have hv0 : (intBal tail head g v).natAbs = 0 := by
          have hsum0 : ∑ u : V, (intBal tail head g u).natAbs = 0 := hp.trans hp0
          exact (Finset.sum_eq_zero_iff.mp hsum0) v (Finset.mem_univ v)
        exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hv0)
      · obtain ⟨g', hbd', hmod', hlt⟩ := hstep_drop g hbd hmod (by omega)
        exact ih (pot g') (by omega) g' rfl hbd' hmod'
  let g₀ : E → ℤ := fun e => ((f e).val : ℤ)
  refine hstrong (pot g₀) g₀ rfl ?_ ?_
  · intro e
    have hne0 : (f e).val ≠ 0 := by
      intro h0
      apply hf.1 e
      have := ZMod.natCast_zmod_val (f e)
      rw [h0, Nat.cast_zero] at this
      exact this.symm
    have hlt5 : (f e).val < 5 := ZMod.val_lt (f e)
    dsimp only [g₀]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    constructor <;> omega
  · intro e
    dsimp only [g₀]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### Section 3: Universal deletion-contraction theorem for `ZMod 5` port-flow counts -/

private def IsPortFlow {V E : Type} [Fintype E] [DecidableEq V] {k : ℕ}
    (tail head : E → V) (port : Fin k → V) (x : Fin k → ZMod 5) (f : E → ZMod 5) : Prop :=
  (∀ e : E, f e ≠ 0) ∧
  ∀ v : V, (∑ e : E, incSign tail head v e * f e) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin k => port i = v), x i

private noncomputable def flowCount {V E : Type} [Fintype E] [DecidableEq V] {k : ℕ}
    (tail head : E → V) (port : Fin k → V) (x : Fin k → ZMod 5) : ℤ :=
  ((Finset.univ.filter (fun f : E → ZMod 5 => IsPortFlow tail head port x f)).card : ℤ)

private lemma flowCount_nonneg {V E : Type} [Fintype E] [DecidableEq V] {k : ℕ}
    (tail head : E → V) (port : Fin k → V) (x : Fin k → ZMod 5) :
    0 ≤ flowCount tail head port x :=
  Nat.cast_nonneg _

private lemma flowCount_pos_iff {V E : Type} [Fintype E] [DecidableEq V] {k : ℕ}
    (tail head : E → V) (port : Fin k → V) (x : Fin k → ZMod 5) :
    0 < flowCount tail head port x ↔ ∃ f : E → ZMod 5, IsPortFlow tail head port x f := by
  simp only [flowCount, Nat.cast_pos, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and]

private noncomputable def baseInd {V : Type} [DecidableEq V] {k : ℕ} (port : Fin k → V)
    (x : Fin k → ZMod 5) : ℤ :=
  if ∀ v : V, (∑ i ∈ Finset.univ.filter (fun i : Fin k => port i = v), x i) = 0 then 1 else 0

private lemma flowCount_empty {V E : Type} [Fintype E] [DecidableEq V] {k : ℕ}
    (hE : IsEmpty E) (tail head : E → V) (port : Fin k → V) (x : Fin k → ZMod 5) :
    flowCount tail head port x = baseInd port x := by
  let f₀ : E → ZMod 5 := fun e => (hE.false e).elim
  have huniq : ∀ f : E → ZMod 5, f = f₀ := fun f => funext fun e => (hE.false e).elim
  have his : IsPortFlow tail head port x f₀ ↔
      ∀ v : V, (∑ i ∈ Finset.univ.filter (fun i : Fin k => port i = v), x i) = 0 := by
    simp only [IsPortFlow, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · intro ⟨_, h⟩ v; exact (h v).symm
    · intro h; exact ⟨fun e => (hE.false e).elim, fun v => (h v).symm⟩
  dsimp only [flowCount, baseInd]
  split_ifs with h
  · have hfilt : Finset.univ.filter (fun f : E → ZMod 5 => IsPortFlow tail head port x f) = {f₀} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [huniq f]; simp [his.mpr h]
    rw [hfilt, Finset.card_singleton]; rfl
  · have hfilt : Finset.univ.filter (fun f : E → ZMod 5 => IsPortFlow tail head port x f) = ∅ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [huniq f]; exact fun hf => h (his.mp hf)
    rw [hfilt, Finset.card_empty]; rfl

private lemma flowCount_loop {V E : Type} [Fintype E] [DecidableEq V] {k : ℕ}
    (tail head : E → V) (port : Fin k → V) (e₀ : E) (hloop : tail e₀ = head e₀)
    (x : Fin k → ZMod 5) :
    flowCount tail head port x =
      4 * flowCount (fun e : { e : E // e ≠ e₀ } => tail e.1)
        (fun e : { e : E // e ≠ e₀ } => head e.1) port x := by
  let E' := { e : E // e ≠ e₀ }
  let tail' : E' → V := fun e => tail e.1
  let head' : E' → V := fun e => head e.1
  let S := Finset.univ.filter (fun f : E → ZMod 5 => IsPortFlow tail head port x f)
  let S' := Finset.univ.filter (fun f' : E' → ZMod 5 => IsPortFlow tail' head' port x f')
  let NZ : Finset (ZMod 5) := Finset.univ.filter (fun c : ZMod 5 => c ≠ 0)
  have hNZ_card : NZ.card = 4 := by decide
  have hinc0 : ∀ v : V, incSign tail head v e₀ = 0 := by
    intro v; simp [incSign, hloop]
  have hcard : S.card = NZ.card * S'.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun f _ => (f e₀, fun e' : E' => f e'.1)) ?_ ?_ ?_
    · intro f hf
      have hpf := (Finset.mem_filter.mp hf).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpf.1 e₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' => hpf.1 e'.1, fun v => ?_⟩⟩
      have hsum : (∑ e' : E', incSign tail' head' v e' * f e'.1) =
          ∑ e : E, incSign tail head v e * f e := by
        rw [← Finset.add_sum_erase Finset.univ (fun e => incSign tail head v e * f e) (Finset.mem_univ e₀)]
        rw [hinc0 v, zero_mul, zero_add]
        refine Finset.sum_bij (fun (e' : E') _ => e'.1) ?_ ?_ ?_ ?_
        · intro e' _; exact Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro b hb; exact ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩
        · intro e' _; rfl
      rw [hsum, hpf.2 v]
    · intro f₁ _ f₂ _ heq
      ext e
      by_cases he : e = e₀
      · subst he; exact congrArg Prod.fst heq
      · exact congrFun (congrArg Prod.snd heq) ⟨e, he⟩
    · rintro ⟨c, f'⟩ hcf
      rcases Finset.mem_product.mp hcf with ⟨hc, hf'⟩
      have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
      have hpf' := (Finset.mem_filter.mp hf').2
      let f : E → ZMod 5 := fun e => if he : e = e₀ then c else f' ⟨e, he⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro e; dsimp only [f]; split_ifs with he
        · exact hc0
        · exact hpf'.1 ⟨e, he⟩
      · intro v
        rw [← Finset.add_sum_erase Finset.univ (fun e => incSign tail head v e * f e) (Finset.mem_univ e₀)]
        rw [hinc0 v, zero_mul, zero_add]
        have hsum : (∑ e ∈ Finset.univ.erase e₀, incSign tail head v e * f e) =
            ∑ e' : E', incSign tail' head' v e' * f' e' := by
          refine Finset.sum_bij (fun e he => (⟨e, (Finset.mem_erase.mp he).1⟩ : E')) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab; exact congrArg Subtype.val hab
          · intro e' _; exact ⟨e'.1, Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩, rfl⟩
          · intro e he; dsimp only [incSign, f, tail', head']; rw [dif_neg (Finset.mem_erase.mp he).1]
        rw [hsum, hpf'.2 v]
      · ext
        · dsimp only [f]; simp
        · rename_i e'; dsimp only [f]; rw [dif_neg e'.2]
  have hS : flowCount tail head port x = (S.card : ℤ) := rfl
  have hS' : flowCount (fun e : { e : E // e ≠ e₀ } => tail e.1)
      (fun e : { e : E // e ≠ e₀ } => head e.1) port x = (S'.card : ℤ) := by
    dsimp only [flowCount]
    congr 1
    refine Finset.card_bij (fun f _ => f) (fun f hf => ?_) (fun _ _ _ _ h => h) (fun f hf => ⟨f, ?_, rfl⟩)
    · simpa [S', E', tail', head'] using hf
    · simpa [S', E', tail', head'] using hf
  rw [hS, hS', hcard, hNZ_card]
  push_cast
  ring

private lemma flowCount_del_contract {V E : Type} [Fintype E] [DecidableEq V] {k : ℕ}
    (tail head : E → V) (port : Fin k → V) (e₀ : E) (hne : tail e₀ ≠ head e₀)
    (x : Fin k → ZMod 5) :
    let E' := { e : E // e ≠ e₀ }
    let r : V → V := fun z => if z = head e₀ then tail e₀ else z
    flowCount tail head port x +
      flowCount (fun e : E' => tail e.1) (fun e : E' => head e.1) port x =
      flowCount (fun e : E' => r (tail e.1)) (fun e : E' => r (head e.1)) (fun i => r (port i)) x := by
  intro E' r
  set u := tail e₀
  set w := head e₀
  have huw : u ≠ w := hne
  let tailD : E' → V := fun e => tail e.1
  let headD : E' → V := fun e => head e.1
  let tailC : E' → V := fun e => r (tail e.1)
  let headC : E' → V := fun e => r (head e.1)
  let portC : Fin k → V := fun i => r (port i)
  let S := Finset.univ.filter (fun f : E → ZMod 5 => IsPortFlow tail head port x f)
  let SD := Finset.univ.filter (fun f' : E' → ZMod 5 => IsPortFlow tailD headD port x f')
  let SC := Finset.univ.filter (fun f' : E' → ZMod 5 => IsPortFlow tailC headC portC x f')
  -- Auxiliary: for `f' : E' → ZMod 5`, define `balD v := ∑ e', incSign tailD headD v e' * f' e'`.
  -- Check `incSign tailC headC z e'`:
  --   if `z = w`: `0` (since `r` never outputs `w`)
  --   if `z = u`: `incSign tailD headD u e' + incSign tailD headD w e'`
  --   if `z ∉ {u, w}`: `incSign tailD headD z e'`.
  have hr_def : ∀ y : V, r y = if y = w then u else y := fun _ => rfl
  have hr_ne_w : ∀ y : V, r y ≠ w := by
    intro y; rw [hr_def]; split_ifs with h
    · exact huw
    · exact h
  have hr_eq_u : ∀ y : V, r y = u ↔ y = w ∨ y = u := by
    intro y; rw [hr_def]; split_ifs with h
    · simp [h]
    · simp [h]
  have hr_eq_other : ∀ y z : V, z ≠ w → z ≠ u → (r y = z ↔ y = z) := by
    intro y z hzw hzu; rw [hr_def]; split_ifs with h
    · simp [h, huw, hzu.symm, hzw.symm]
    · rfl
  have hincC : ∀ (z : V) (e' : E'),
      incSign tailC headC z e' =
        if z = w then 0
        else if z = u then incSign tailD headD u e' + incSign tailD headD w e'
        else incSign tailD headD z e' := by
    intro z e'
    dsimp only [incSign, tailC, headC, tailD, headD]
    by_cases hzw : z = w
    · subst hzw
      simp [hr_ne_w]
    · by_cases hzu : z = u
      · subst hzu
        simp only [hzw, ite_false, ite_true, hr_eq_u]
        by_cases hh1 : head e'.1 = w <;> by_cases hh2 : head e'.1 = u <;>
          by_cases ht1 : tail e'.1 = w <;> by_cases ht2 : tail e'.1 = u <;>
          simp [hh1, hh2, ht1, ht2, huw, huw.symm] <;> ring
      · simp only [hzw, hzu, ite_false, hr_eq_other _ z hzw hzu]
  have hportC : ∀ (z : V),
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => portC i = z), x i) =
        if z = w then 0
        else if z = u then
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => port i = u), x i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => port i = w), x i)
        else ∑ i ∈ Finset.univ.filter (fun i : Fin k => port i = z), x i := by
    intro z
    simp only [Finset.sum_filter]
    by_cases hzw : z = w
    · subst hzw
      simp only [ite_true]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp [portC, hr_ne_w]
    · by_cases hzu : z = u
      · subst hzu
        simp only [hzw, ite_false, ite_true, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [portC, hr_eq_u]
        by_cases h1 : port i = w <;> by_cases h2 : port i = u <;>
          simp [h1, h2, huw, huw.symm]
      · simp only [hzw, hzu, ite_false]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [portC, hr_eq_other _ z hzw hzu]
  -- Now partition `SC` into `SD` (`c = 0`) and `S` (`c ≠ 0`)!
  let cVal : (E' → ZMod 5) → ZMod 5 := fun f' =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin k => port i = w), x i) -
    (∑ e' : E', incSign tailD headD w e' * f' e')
  have hcard : S.card + SD.card = SC.card := by
    have hsplit : SC.card = (SC.filter (fun f' => cVal f' ≠ 0)).card +
        (SC.filter (fun f' => cVal f' = 0)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext f'; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro f' h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hsplit]
    congr 1
    · -- Bijection `S ↔ SC.filter (cVal ≠ 0)`
      refine Finset.card_bij (fun f _ => fun e' : E' => f e'.1) ?_ ?_ ?_
      · intro f hf
        have hpf := (Finset.mem_filter.mp hf).2
        have hsum_split : ∀ z : V, (∑ e : E, incSign tail head z e * f e) =
            incSign tail head z e₀ * f e₀ + ∑ e' : E', incSign tailD headD z e' * f e'.1 := by
          intro z
          rw [← Finset.add_sum_erase Finset.univ (fun e => incSign tail head z e * f e) (Finset.mem_univ e₀)]
          congr 1
          refine Finset.sum_bij (fun e he => (⟨e, (Finset.mem_erase.mp he).1⟩ : E')) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab; exact congrArg Subtype.val hab
          · intro e' _; exact ⟨e'.1, Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩, rfl⟩
          · intro _ _; rfl
        have hw_eq := hpf.2 w
        rw [hsum_split w] at hw_eq
        have hinc_w : incSign tail head w e₀ = 1 := by simp [incSign, u, w, huw]
        rw [hinc_w, one_mul] at hw_eq
        have hc_eq : cVal (fun e' : E' => f e'.1) = f e₀ := by
          dsimp only [cVal]; rw [← hw_eq]; ring
        have hu_eq := hpf.2 u
        rw [hsum_split u] at hu_eq
        have hinc_u : incSign tail head u e₀ = -1 := by simp [incSign, u, w, huw.symm]
        rw [hinc_u] at hu_eq
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun e' => hpf.1 e'.1, fun z => ?_⟩, by rw [hc_eq]; exact hpf.1 e₀⟩
        simp_rw [hincC z, hportC z]
        by_cases hzw : z = w
        · simp [hzw]
        · by_cases hzu : z = u
          · subst hzu
            simp only [hzw, ite_false, ite_true, add_mul, Finset.sum_add_distrib]
            rw [← hu_eq, ← hw_eq]
            ring
          · simp only [hzw, hzu, ite_false]
            have hz_eq := hpf.2 z
            rw [hsum_split z, incSign_eq_zero_of_ne (by exact Ne.symm hzu) (by exact Ne.symm hzw),
              zero_mul, zero_add] at hz_eq
            exact hz_eq
      · intro f₁ hf₁ f₂ hf₂ heq
        have hpf₁ := (Finset.mem_filter.mp hf₁).2
        have hpf₂ := (Finset.mem_filter.mp hf₂).2
        ext e
        by_cases he : e = e₀
        · rw [he]
          have hw₁ := hpf₁.2 w
          have hw₂ := hpf₂.2 w
          have hsum_w : ∀ f : E → ZMod 5, (∑ e : E, incSign tail head w e * f e) =
              f e₀ + ∑ e' : E', incSign tailD headD w e' * f e'.1 := by
            intro f
            rw [← Finset.add_sum_erase Finset.univ (fun e => incSign tail head w e * f e) (Finset.mem_univ e₀)]
            have hinc_w : incSign tail head w e₀ = 1 := by simp [incSign, u, w, huw]
            rw [hinc_w, one_mul]
            congr 1
            refine Finset.sum_bij (fun e he => (⟨e, (Finset.mem_erase.mp he).1⟩ : E')) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab; exact congrArg Subtype.val hab
            · intro e' _; exact ⟨e'.1, Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩, rfl⟩
            · intro _ _; rfl
          rw [hsum_w f₁] at hw₁
          rw [hsum_w f₂] at hw₂
          have hsame : (∑ e' : E', incSign tailD headD w e' * f₁ e'.1) =
              ∑ e' : E', incSign tailD headD w e' * f₂ e'.1 :=
            Finset.sum_congr rfl (fun e' _ => by rw [congrFun heq e'])
          rw [hsame] at hw₁
          have := hw₁.trans hw₂.symm
          exact add_right_cancel this
        · exact congrFun heq ⟨e, he⟩
      · intro f' hf'
        rcases Finset.mem_filter.mp hf' with ⟨hf'C, hc0⟩
        have hpf' := (Finset.mem_filter.mp hf'C).2
        let f : E → ZMod 5 := fun e => if he : e = e₀ then cVal f' else f' ⟨e, he⟩
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro e; dsimp only [f]; split_ifs with he
          · exact hc0
          · exact hpf'.1 ⟨e, he⟩
        · intro z
          have hsum_split : (∑ e : E, incSign tail head z e * f e) =
              incSign tail head z e₀ * cVal f' + ∑ e' : E', incSign tailD headD z e' * f' e' := by
            rw [← Finset.add_sum_erase Finset.univ (fun e => incSign tail head z e * f e) (Finset.mem_univ e₀)]
            have hf0 : f e₀ = cVal f' := by dsimp only [f]; simp
            rw [hf0]
            congr 1
            refine Finset.sum_bij (fun e he => (⟨e, (Finset.mem_erase.mp he).1⟩ : E')) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab; exact congrArg Subtype.val hab
            · intro e' _; exact ⟨e'.1, Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩, rfl⟩
            · intro e he; dsimp only [incSign, f, tailD, headD]; rw [dif_neg (Finset.mem_erase.mp he).1]
          rw [hsum_split]
          by_cases hzw : z = w
          · subst hzw
            have hinc_w : incSign tail head w e₀ = 1 := by simp [incSign, u, w, huw]
            rw [hinc_w, one_mul]; dsimp only [cVal]; ring
          · by_cases hzu : z = u
            · subst hzu
              have hinc_u : incSign tail head u e₀ = -1 := by simp [incSign, u, w, huw.symm]
              rw [hinc_u]
              have hCu := hpf'.2 u
              simp_rw [hincC u, hportC u] at hCu
              simp only [huw, ite_false, ite_true, add_mul, Finset.sum_add_distrib] at hCu
              dsimp only [cVal]
              linear_combination hCu
            · rw [incSign_eq_zero_of_ne (Ne.symm hzu) (Ne.symm hzw), zero_mul, zero_add]
              have hCz := hpf'.2 z
              simp_rw [hincC z, hportC z] at hCz
              simp only [hzw, hzu, ite_false] at hCz
              exact hCz
        · ext e'; dsimp only [f]; rw [dif_neg e'.2]
    · -- Equality `SD = SC.filter (cVal = 0)`
      congr 1
      ext f'
      simp only [SD, SC, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hpf'
        have hcw : cVal f' = 0 := by
          dsimp only [cVal]; rw [hpf'.2 w, sub_self]
        refine ⟨⟨hpf'.1, fun z => ?_⟩, hcw⟩
        simp_rw [hincC z, hportC z]
        by_cases hzw : z = w
        · simp [hzw]
        · by_cases hzu : z = u
          · subst hzu
            simp only [hzw, ite_false, ite_true, add_mul, Finset.sum_add_distrib]
            rw [hpf'.2 u, hpf'.2 w]
          · simp only [hzw, hzu, ite_false]
            exact hpf'.2 z
      · rintro ⟨hpf'C, hcw⟩
        refine ⟨hpf'C.1, fun z => ?_⟩
        by_cases hzw : z = w
        · subst hzw
          dsimp only [cVal] at hcw
          exact (sub_eq_zero.mp hcw).symm
        · by_cases hzu : z = u
          · subst hzu
            have hCu := hpf'C.2 u
            simp_rw [hincC u, hportC u] at hCu
            simp only [huw, ite_false, ite_true, add_mul, Finset.sum_add_distrib] at hCu
            dsimp only [cVal] at hcw
            linear_combination hCu + hcw
          · have hCz := hpf'C.2 z
            simp_rw [hincC z, hportC z] at hCz
            simp only [hzw, hzu, ite_false] at hCz
            exact hCz
  have hS : flowCount tail head port x = (S.card : ℤ) := rfl
  have hSD : flowCount (fun e : E' => tail e.1) (fun e : E' => head e.1) port x = (SD.card : ℤ) := by
    dsimp only [flowCount]
    congr 1
    refine Finset.card_bij (fun f _ => f) (fun f hf => ?_) (fun _ _ _ _ h => h) (fun f hf => ⟨f, ?_, rfl⟩)
    · simpa [SD, tailD, headD] using hf
    · simpa [SD, tailD, headD] using hf
  have hSC : flowCount (fun e : E' => r (tail e.1)) (fun e : E' => r (head e.1))
      (fun i => r (port i)) x = (SC.card : ℤ) := by
    dsimp only [flowCount]
    congr 1
    refine Finset.card_bij (fun f _ => f) (fun f hf => ?_) (fun _ _ _ _ h => h) (fun f hf => ⟨f, ?_, rfl⟩)
    · simpa [SC, tailC, headC, portC] using hf
    · simpa [SC, tailC, headC, portC] using hf
  rw [hS, hSD, hSC]
  exact_mod_cast hcard


/-! ### Section 4: `k = 3`, `k = 4`, and `k = 7` deletion-contraction identities -/

/-- General linear-functional version of deletion-contraction (avoids summing over `5^k`). -/
private lemma flowCount_lin_zero {k : ℕ} (L : ((Fin k → ZMod 5) → ℤ) → ℤ)
    (hL_smul : ∀ F, L (fun x => 4 * F x) = 4 * L F)
    (hL_sub : ∀ F G, L (fun x => F x - G x) = L F - L G)
    (hbase : ∀ (V : Type) [DecidableEq V] (port : Fin k → V), L (baseInd port) = 0) :
    ∀ (m : ℕ) (V E : Type) [Fintype E] [DecidableEq V] (tail head : E → V) (port : Fin k → V),
      Fintype.card E = m → L (flowCount tail head port) = 0 := by
  intro m
  induction m with
  | zero =>
    intro V E _ _ tail head port hcard
    have hE : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    have hfun : flowCount tail head port = baseInd port := funext (flowCount_empty hE tail head port)
    rw [hfun]
    exact hbase V port
  | succ m ih =>
    intro V E _ _ tail head port hcard
    obtain ⟨e₀⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    let E' := { e : E // e ≠ e₀ }
    have hcard' : Fintype.card E' = m := by
      have h1 := Fintype.card_subtype_compl (fun e : E => e = e₀)
      have h2 : Fintype.card { e : E // e = e₀ } = 1 := Fintype.card_subtype_eq e₀
      have h3 : Fintype.card E = m + 1 := hcard
      change Fintype.card { e : E // ¬ e = e₀ } = m
      omega
    by_cases hloop : tail e₀ = head e₀
    · have hfun : flowCount tail head port =
          fun x => 4 * flowCount (fun e : E' => tail e.1) (fun e : E' => head e.1) port x :=
        funext (flowCount_loop tail head port e₀ hloop)
      rw [hfun, hL_smul, ih V E' _ _ port hcard', mul_zero]
    · let r : V → V := fun z => if z = head e₀ then tail e₀ else z
      have hfun : flowCount tail head port =
          fun x => flowCount (fun e : E' => r (tail e.1)) (fun e : E' => r (head e.1))
            (fun i => r (port i)) x -
            flowCount (fun e : E' => tail e.1) (fun e : E' => head e.1) port x := by
        ext x
        have := flowCount_del_contract tail head port e₀ hloop x
        linarith
      rw [hfun, hL_sub, ih V E' _ _ (fun i => r (port i)) hcard', ih V E' _ _ port hcard', sub_self]

private lemma baseInd_eq_zero_of_singleton {V : Type} [DecidableEq V] {k : ℕ}
    {port : Fin k → V} {x : Fin k → ZMod 5} (hx : ∀ i, x i ≠ 0)
    (i₀ : Fin k) (hsing : ∀ j : Fin k, port j = port i₀ → j = i₀) :
    baseInd port x = 0 := by
  dsimp only [baseInd]
  rw [if_neg]
  intro h
  have hv := h (port i₀)
  have hfilt : Finset.univ.filter (fun i : Fin k => port i = port i₀) = {i₀} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hsing j, fun hj => hj ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton] at hv
  exact hx i₀ hv

/-- `k = 3`: the `ZMod 5` port-flow count is independent of the nonzero zero-sum triple. -/
private lemma flowCount_3_indep {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (port : Fin 3 → V) (a b : Fin 3 → ZMod 5)
    (ha : (∀ i, a i ≠ 0) ∧ a 0 + a 1 + a 2 = 0)
    (hb : (∀ i, b i ≠ 0) ∧ b 0 + b 1 + b 2 = 0) :
    flowCount tail head port a = flowCount tail head port b := by
  have hzero := flowCount_lin_zero (k := 3) (fun F => F a - F b)
    (fun F => by ring) (fun F G => by ring) (fun W _ p => ?_)
    (Fintype.card E) V E tail head port rfl
  · linarith
  · by_cases h01 : p 0 = p 1
    · by_cases h12 : p 1 = p 2
      · have h02 : p 0 = p 2 := h01.trans h12
        have hall : ∀ y : Fin 3 → ZMod 5, y 0 + y 1 + y 2 = 0 → baseInd p y = 1 := by
          intro y hy
          dsimp only [baseInd]
          rw [if_pos]
          intro v
          by_cases hv : v = p 0
          · subst hv
            have hfilt : Finset.univ.filter (fun i : Fin 3 => p i = p 0) = Finset.univ := by
              ext i; fin_cases i <;> simp [h01.symm, h02.symm]
            rw [hfilt, Fin.sum_univ_three]
            exact hy
          · have hfilt : Finset.univ.filter (fun i : Fin 3 => p i = v) = ∅ := by
              ext i; fin_cases i <;> simp [h01.symm, h02.symm, Ne.symm hv]
            rw [hfilt, Finset.sum_empty]
        rw [hall a ha.2, hall b hb.2, sub_self]
      · have hs : ∀ j : Fin 3, p j = p 2 → j = 2 := by
          intro j hj; fin_cases j
          · exfalso; exact h12 (h01.symm.trans hj)
          · exfalso; exact h12 hj
          · rfl
        rw [baseInd_eq_zero_of_singleton ha.1 2 hs, baseInd_eq_zero_of_singleton hb.1 2 hs, sub_self]
    · by_cases h02 : p 0 = p 2
      · have hs : ∀ j : Fin 3, p j = p 1 → j = 1 := by
          intro j hj; fin_cases j
          · exfalso; exact h01 hj
          · rfl
          · exfalso; exact h01 (h02.trans hj)
        rw [baseInd_eq_zero_of_singleton ha.1 1 hs, baseInd_eq_zero_of_singleton hb.1 1 hs, sub_self]
      · have hs : ∀ j : Fin 3, p j = p 0 → j = 0 := by
          intro j hj; fin_cases j
          · rfl
          · exfalso; exact h01 hj.symm
          · exfalso; exact h02 hj.symm
        rw [baseInd_eq_zero_of_singleton ha.1 0 hs, baseInd_eq_zero_of_singleton hb.1 0 hs, sub_self]

/-- `k = 4` canonical boundary vectors. -/
private def x4_0 : Fin 4 → ZMod 5 := ![1, 1, 1, 2]
private def x4_1 : Fin 4 → ZMod 5 := ![1, 4, 2, 3]
private def x4_2 : Fin 4 → ZMod 5 := ![1, 2, 4, 3]
private def x4_3 : Fin 4 → ZMod 5 := ![1, 2, 3, 4]

private lemma x4_nz : (∀ i, x4_0 i ≠ 0) ∧ (∀ i, x4_1 i ≠ 0) ∧ (∀ i, x4_2 i ≠ 0) ∧ (∀ i, x4_3 i ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> decide

private lemma x4_sum :
    (x4_0 0 + x4_0 1 + x4_0 2 + x4_0 3 = 0) ∧
    (x4_1 0 + x4_1 1 + x4_1 2 + x4_1 3 = 0) ∧
    (x4_2 0 + x4_2 1 + x4_2 2 + x4_2 3 = 0) ∧
    (x4_3 0 + x4_3 1 + x4_3 2 + x4_3 3 = 0) := by
  decide

/-- `k = 4`: exact decomposition of `flowCount` into the 4 canonical values. -/
private lemma flowCount_4_decomp {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (port : Fin 4 → V) (x : Fin 4 → ZMod 5)
    (hx_nz : ∀ i, x i ≠ 0) (hx_sum : x 0 + x 1 + x 2 + x 3 = 0) :
    let c1 : ℤ := if x 0 + x 1 = 0 then 1 else 0
    let c2 : ℤ := if x 0 + x 2 = 0 then 1 else 0
    let c3 : ℤ := if x 0 + x 3 = 0 then 1 else 0
    flowCount tail head port x =
      (1 - c1 - c2 - c3) * flowCount tail head port x4_0 +
      c1 * flowCount tail head port x4_1 +
      c2 * flowCount tail head port x4_2 +
      c3 * flowCount tail head port x4_3 := by
  intro c1 c2 c3
  let L : ((Fin 4 → ZMod 5) → ℤ) → ℤ := fun F =>
    F x - ((1 - c1 - c2 - c3) * F x4_0 + c1 * F x4_1 + c2 * F x4_2 + c3 * F x4_3)
  have hzero := flowCount_lin_zero (k := 4) L
    (fun F => by dsimp only [L]; ring) (fun F G => by dsimp only [L]; ring) (fun W _ p => ?_)
    (Fintype.card E) V E tail head port rfl
  · dsimp only [L] at hzero; linarith
  · dsimp only [L]
    -- Check if there is a singleton in `p`
    by_cases hsing : ∃ i₀ : Fin 4, ∀ j : Fin 4, p j = p i₀ → j = i₀
    · obtain ⟨i₀, hi₀⟩ := hsing
      rw [baseInd_eq_zero_of_singleton hx_nz i₀ hi₀,
        baseInd_eq_zero_of_singleton x4_nz.1 i₀ hi₀,
        baseInd_eq_zero_of_singleton x4_nz.2.1 i₀ hi₀,
        baseInd_eq_zero_of_singleton x4_nz.2.2.1 i₀ hi₀,
        baseInd_eq_zero_of_singleton x4_nz.2.2.2 i₀ hi₀]
      ring
    · push_neg at hsing
      -- No singleton! So every fiber has size ≥ 2; `p 0` equals at least one of `p 1, p 2, p 3`.
      have hpair_ind : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          p a = p b → p c = p d → p a ≠ p c →
          ∀ y : Fin 4 → ZMod 5, y 0 + y 1 + y 2 + y 3 = 0 →
            baseInd p y = if y a + y b = 0 then 1 else 0 := by
        intro a b c d hab hac had hbc hbd hcd hpab hpcd hpac y hysum
        have huniv4 : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
          refine Finset.eq_univ_of_card _ ?_
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd]),
            Finset.card_pair hcd]
          decide
        have hmem4 : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d := by
          intro i
          have : i ∈ ({a, b, c, d} : Finset (Fin 4)) := huniv4 ▸ Finset.mem_univ i
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        have htot : y a + y b + y c + y d = 0 := by
          have hs : (∑ i ∈ ({a, b, c, d} : Finset (Fin 4)), y i) = ∑ i : Fin 4, y i := by
            rw [huniv4]
          rw [Finset.sum_insert (by simp [hab, hac, had]),
            Finset.sum_insert (by simp [hbc, hbd]),
            Finset.sum_pair hcd, Fin.sum_univ_four] at hs
          linear_combination hs + hysum
        have hfa : Finset.univ.filter (fun i : Fin 4 => p i = p a) = {a, b} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rcases hmem4 i with rfl | rfl | rfl | rfl
          · simp
          · simp [hpab]
          · simp [hac.symm, hbc.symm, Ne.symm hpac]
          · simp [had.symm, hbd.symm, hpcd.symm, Ne.symm hpac]
        have hfc : Finset.univ.filter (fun i : Fin 4 => p i = p c) = {c, d} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rcases hmem4 i with rfl | rfl | rfl | rfl
          · simp [hac, had, hpac]
          · simp [hbc, hbd, hpab.symm, hpac]
          · simp
          · simp [hpcd]
        dsimp only [baseInd]
        congr 1
        refine propext ⟨fun h => ?_, fun hyab v => ?_⟩
        · have hv := h (p a)
          rw [hfa, Finset.sum_pair hab] at hv
          exact hv
        · by_cases hva : v = p a
          · subst hva; rw [hfa, Finset.sum_pair hab]; exact hyab
          · by_cases hvc : v = p c
            · subst hvc; rw [hfc, Finset.sum_pair hcd]
              linear_combination htot - hyab
            · have hf0 : Finset.univ.filter (fun i : Fin 4 => p i = v) = ∅ := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rcases hmem4 i with rfl | rfl | rfl | rfl
                · exact Ne.symm hva
                · rw [← hpab]; exact Ne.symm hva
                · exact Ne.symm hvc
                · rw [← hpcd]; exact Ne.symm hvc
              rw [hf0, Finset.sum_empty]
      -- Case split on which of `p 1, p 2, p 3` equal `p 0`
      by_cases h01 : p 0 = p 1
      · by_cases h02 : p 0 = p 2
        · -- `p 0 = p 1 = p 2`, so since `3` is not singleton, `p 3 = p 0` too!
          obtain ⟨j, hj, hjne⟩ := hsing 3
          have h03 : p 0 = p 3 := by
            fin_cases j <;> simp_all
          have hall : ∀ y : Fin 4 → ZMod 5, y 0 + y 1 + y 2 + y 3 = 0 → baseInd p y = 1 := by
            intro y hy; dsimp only [baseInd]; rw [if_pos]; intro v
            by_cases hv : v = p 0
            · subst hv
              have hfilt : Finset.univ.filter (fun i : Fin 4 => p i = p 0) = Finset.univ := by
                ext i; fin_cases i <;> simp [h01.symm, h02.symm, h03.symm]
              rw [hfilt, Fin.sum_univ_four]; exact hy
            · have hfilt : Finset.univ.filter (fun i : Fin 4 => p i = v) = ∅ := by
                ext i; fin_cases i <;> simp [h01.symm, h02.symm, h03.symm, Ne.symm hv]
              rw [hfilt, Finset.sum_empty]
          rw [hall x hx_sum, hall x4_0 x4_sum.1, hall x4_1 x4_sum.2.1, hall x4_2 x4_sum.2.2.1,
            hall x4_3 x4_sum.2.2.2]
          ring
        · -- `p 0 = p 1 ≠ p 2`, since `2` not singleton, `p 2 = p 3`!
          obtain ⟨j, hj, hjne⟩ := hsing 2
          have h23 : p 2 = p 3 := by
            fin_cases j <;> simp_all
          have hev := hpair_ind 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 h23 h02
          rw [hev x hx_sum, hev x4_0 x4_sum.1, hev x4_1 x4_sum.2.1, hev x4_2 x4_sum.2.2.1, hev x4_3 x4_sum.2.2.2]
          have h0 : ¬ x4_0 0 + x4_0 1 = 0 := by decide
          have h1 : x4_1 0 + x4_1 1 = 0 := by decide
          have h2 : ¬ x4_2 0 + x4_2 1 = 0 := by decide
          have h3 : ¬ x4_3 0 + x4_3 1 = 0 := by decide
          simp only [h0, h1, h2, h3, ite_false, ite_true]
          dsimp only [c1]; ring
      · by_cases h02 : p 0 = p 2
        · -- `p 0 = p 2 ≠ p 1`, since `1` not singleton, `p 1 = p 3`!
          obtain ⟨j, hj, hjne⟩ := hsing 1
          have h13 : p 1 = p 3 := by
            fin_cases j <;> simp_all
          have hev := hpair_ind 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02 h13 h01
          rw [hev x hx_sum, hev x4_0 x4_sum.1, hev x4_1 x4_sum.2.1, hev x4_2 x4_sum.2.2.1, hev x4_3 x4_sum.2.2.2]
          have h0 : ¬ x4_0 0 + x4_0 2 = 0 := by decide
          have h1 : ¬ x4_1 0 + x4_1 2 = 0 := by decide
          have h2 : x4_2 0 + x4_2 2 = 0 := by decide
          have h3 : ¬ x4_3 0 + x4_3 2 = 0 := by decide
          simp only [h0, h1, h2, h3, ite_false, ite_true]
          dsimp only [c2]; ring
        · -- `p 0 ≠ p 1`, `p 0 ≠ p 2`, so since `0` not singleton, `p 0 = p 3`, and since `1` not singleton, `p 1 = p 2`!
          obtain ⟨j0, hj0, hj0ne⟩ := hsing 0
          have h03 : p 0 = p 3 := by
            fin_cases j0 <;> simp_all
          obtain ⟨j1, hj1, hj1ne⟩ := hsing 1
          have h12 : p 1 = p 2 := by
            fin_cases j1 <;> simp_all
          have hev := hpair_ind 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03 h12 h01
          rw [hev x hx_sum, hev x4_0 x4_sum.1, hev x4_1 x4_sum.2.1, hev x4_2 x4_sum.2.2.1, hev x4_3 x4_sum.2.2.2]
          have h0 : ¬ x4_0 0 + x4_0 3 = 0 := by decide
          have h1 : ¬ x4_1 0 + x4_1 3 = 0 := by decide
          have h2 : ¬ x4_2 0 + x4_2 3 = 0 := by decide
          have h3 : x4_3 0 + x4_3 3 = 0 := by decide
          simp only [h0, h1, h2, h3, ite_false, ite_true]
          dsimp only [c3]; ring



private abbrev Term7 := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Int

private def certChunk0 : List Term7 := [
  (1, 1, 3, 3, 2, 4, 1, 2),
  (1, 1, 3, 4, 1, 3, 2, 2),
  (1, 2, 2, 2, 3, 4, 1, 2),
  (1, 2, 2, 4, 1, 2, 3, 2),
  (1, 3, 1, 2, 3, 3, 2, 2),
  (1, 3, 1, 3, 2, 2, 3, 2),
  (1, 1, 3, 1, 4, 1, 4, 23),
  (1, 1, 4, 1, 4, 1, 3, -9),
  (1, 2, 2, 3, 2, 3, 2, 8),
  (1, 2, 3, 2, 3, 2, 2, -21),
  (1, 3, 1, 1, 4, 1, 4, 13),
  (1, 3, 1, 4, 1, 1, 4, 2),
  (1, 3, 1, 4, 1, 4, 1, -12),
  (1, 4, 1, 1, 3, 1, 4, -17),
]
private def certChunk1 : List Term7 := [
  (1, 4, 1, 1, 4, 1, 3, 28),
  (1, 4, 1, 3, 1, 1, 4, 17),
  (1, 4, 1, 3, 1, 4, 1, 16),
  (1, 4, 1, 4, 1, 1, 3, 9),
  (1, 4, 1, 4, 1, 3, 1, -1),
  (1, 4, 1, 4, 2, 4, 4, 26),
  (1, 4, 1, 4, 4, 2, 4, -24),
  (1, 4, 2, 4, 1, 4, 4, -10),
  (1, 4, 2, 4, 4, 1, 4, -21),
  (1, 4, 4, 1, 4, 2, 4, -20),
  (1, 4, 4, 2, 4, 1, 4, -3),
  (1, 1, 3, 2, 3, 2, 3, 2),
  (1, 2, 2, 1, 4, 1, 4, -29),
  (1, 3, 2, 3, 2, 3, 1, 25),
]
private def certChunk2 : List Term7 := [
  (1, 4, 1, 2, 2, 1, 4, 25),
  (1, 4, 1, 4, 1, 2, 2, -1),
  (1, 4, 1, 4, 3, 3, 4, -28),
  (1, 4, 3, 3, 4, 1, 4, 2),
  (1, 1, 3, 2, 3, 1, 4, -4),
  (1, 1, 4, 1, 3, 2, 3, 6),
  (1, 2, 2, 3, 2, 1, 4, 10),
  (1, 2, 3, 2, 2, 1, 4, 6),
  (1, 3, 2, 3, 1, 1, 4, -6),
  (1, 3, 2, 3, 1, 4, 1, -6),
  (1, 4, 1, 1, 3, 2, 3, -20),
  (1, 4, 1, 2, 2, 3, 2, 20),
  (1, 4, 1, 2, 3, 2, 2, -20),
  (1, 4, 1, 3, 2, 3, 1, 20),
]
private def certChunk3 : List Term7 := [
  (1, 4, 2, 3, 2, 4, 4, 36),
  (1, 4, 3, 2, 3, 3, 4, -28),
  (1, 4, 3, 3, 2, 3, 4, 44),
  (1, 4, 4, 2, 3, 2, 4, -46),
  (1, 1, 1, 3, 4, 1, 4, 1),
  (1, 1, 1, 4, 1, 3, 4, -17),
  (1, 1, 1, 4, 1, 4, 3, 9),
  (1, 1, 1, 4, 3, 1, 4, 5),
  (1, 1, 3, 4, 1, 1, 4, 6),
  (1, 1, 3, 4, 1, 4, 1, -13),
  (1, 1, 4, 1, 1, 3, 4, -4),
  (1, 1, 4, 1, 1, 4, 3, 4),
  (1, 1, 4, 1, 3, 4, 1, -18),
  (1, 1, 4, 1, 4, 3, 1, 4),
]
private def certChunk4 : List Term7 := [
  (1, 1, 4, 3, 1, 1, 4, -14),
  (1, 1, 4, 3, 1, 4, 1, 17),
  (1, 2, 2, 2, 3, 2, 3, -15),
  (1, 2, 2, 3, 2, 2, 3, 14),
  (1, 2, 3, 2, 2, 2, 3, 1),
  (1, 2, 4, 1, 4, 4, 4, -6),
  (1, 2, 4, 4, 1, 4, 4, 16),
  (1, 2, 4, 4, 4, 1, 4, 8),
  (1, 3, 2, 2, 2, 3, 2, -2),
  (1, 3, 2, 2, 3, 2, 2, -8),
  (1, 3, 2, 3, 2, 2, 2, -6),
  (1, 3, 4, 1, 1, 1, 4, 1),
  (1, 3, 4, 1, 1, 4, 1, -2),
  (1, 3, 4, 1, 4, 1, 1, 27),
]
private def certChunk5 : List Term7 := [
  (1, 4, 1, 1, 1, 3, 4, 15),
  (1, 4, 1, 1, 1, 4, 3, 3),
  (1, 4, 1, 1, 3, 4, 1, -18),
  (1, 4, 1, 1, 4, 3, 1, 10),
  (1, 4, 1, 2, 4, 4, 4, -21),
  (1, 4, 1, 3, 4, 1, 1, 13),
  (1, 4, 1, 4, 3, 1, 1, 7),
  (1, 4, 1, 4, 4, 4, 2, 1),
  (1, 4, 2, 1, 4, 4, 4, 5),
  (1, 4, 3, 1, 1, 1, 4, -5),
  (1, 4, 3, 1, 4, 1, 1, -21),
  (1, 4, 4, 1, 2, 4, 4, 22),
  (1, 4, 4, 1, 4, 4, 2, -8),
  (1, 4, 4, 2, 1, 4, 4, -22),
]
private def certChunk6 : List Term7 := [
  (1, 4, 4, 4, 1, 2, 4, -6),
  (1, 4, 4, 4, 1, 4, 2, 9),
  (1, 1, 2, 2, 4, 1, 4, -26),
  (1, 1, 2, 3, 2, 3, 3, 6),
  (1, 1, 2, 3, 3, 2, 3, -4),
  (1, 1, 3, 2, 3, 3, 2, -4),
  (1, 1, 4, 1, 4, 2, 2, 24),
  (1, 1, 4, 2, 2, 1, 4, 18),
  (1, 2, 1, 2, 4, 1, 4, 10),
  (1, 2, 1, 4, 1, 2, 4, 13),
  (1, 2, 1, 4, 1, 4, 2, -32),
  (1, 2, 1, 4, 2, 1, 4, 15),
  (1, 2, 2, 4, 1, 1, 4, -22),
  (1, 2, 2, 4, 1, 4, 1, 4),
]
private def certChunk7 : List Term7 := [
  (1, 2, 3, 1, 3, 2, 3, -12),
  (1, 2, 3, 2, 3, 1, 3, -4),
  (1, 2, 3, 2, 3, 3, 1, -6),
  (1, 2, 3, 3, 2, 3, 1, -28),
  (1, 2, 4, 1, 2, 1, 4, -13),
  (1, 2, 4, 1, 4, 1, 2, -3),
  (1, 3, 1, 2, 3, 2, 3, 26),
  (1, 3, 1, 3, 2, 3, 2, -7),
  (1, 3, 2, 1, 3, 2, 3, -20),
  (1, 3, 2, 3, 1, 2, 3, -4),
  (1, 3, 2, 3, 1, 3, 2, 13),
  (1, 3, 2, 3, 2, 1, 3, -14),
  (1, 3, 2, 3, 3, 2, 1, 2),
  (1, 3, 3, 4, 1, 4, 4, 18),
]
private def certChunk8 : List Term7 := [
  (1, 3, 3, 4, 4, 1, 4, 22),
  (1, 3, 4, 1, 4, 3, 4, 14),
  (1, 4, 1, 1, 2, 2, 4, -6),
  (1, 4, 1, 1, 4, 2, 2, -6),
  (1, 4, 1, 2, 1, 2, 4, 25),
  (1, 4, 1, 2, 2, 4, 1, -2),
  (1, 4, 1, 2, 4, 1, 2, -10),
  (1, 4, 1, 3, 3, 4, 4, -2),
  (1, 4, 1, 3, 4, 3, 4, -10),
  (1, 4, 1, 4, 2, 1, 2, 9),
  (1, 4, 1, 4, 2, 2, 1, -2),
  (1, 4, 2, 1, 4, 1, 2, 12),
  (1, 4, 2, 2, 1, 1, 4, 2),
  (1, 4, 2, 2, 1, 4, 1, 4),
]
private def certChunk9 : List Term7 := [
  (1, 4, 3, 3, 1, 4, 4, -2),
  (1, 4, 4, 1, 3, 3, 4, 2),
  (1, 1, 1, 4, 3, 2, 3, 2),
  (1, 1, 2, 2, 3, 2, 4, 14),
  (1, 1, 2, 3, 2, 2, 4, -4),
  (1, 1, 2, 3, 3, 1, 4, 2),
  (1, 1, 3, 2, 3, 4, 1, -14),
  (1, 1, 4, 1, 2, 3, 3, -2),
  (1, 2, 1, 2, 3, 2, 4, -12),
  (1, 4, 1, 1, 2, 3, 3, 4),
  (1, 4, 2, 2, 3, 4, 4, -6),
  (1, 1, 4, 4, 1, 3, 1, 4),
  (1, 1, 1, 2, 3, 3, 4, -4),
]

private def certAllChunks : List (List Term7) := [certChunk0, certChunk1, certChunk2, certChunk3, certChunk4, certChunk5, certChunk6, certChunk7, certChunk8, certChunk9]

private def get7 (x : Term7) : Fin 7 → Nat
  | ⟨0, _⟩ => x.1
  | ⟨1, _⟩ => x.2.1
  | ⟨2, _⟩ => x.2.2.1
  | ⟨3, _⟩ => x.2.2.2.1
  | ⟨4, _⟩ => x.2.2.2.2.1
  | ⟨5, _⟩ => x.2.2.2.2.2.1
  | ⟨6, _⟩ => x.2.2.2.2.2.2.1

private def sumTerms (P : Term7 → Bool) (l : List Term7) : Int :=
  match l with
  | [] => 0
  | t :: ts => (if P t then t.2.2.2.2.2.2.2 else 0) + sumTerms P ts

private def evalPred (P : Term7 → Bool) : Int :=
  sumTerms P certChunk0 + sumTerms P certChunk1 + sumTerms P certChunk2 + sumTerms P certChunk3 +
  sumTerms P certChunk4 + sumTerms P certChunk5 + sumTerms P certChunk6 + sumTerms P certChunk7 +
  sumTerms P certChunk8 + sumTerms P certChunk9

private theorem cert_case1 : evalPred (fun _ => true) = 0 := by decide

private theorem cert_case2 : ∀ a b : Fin 7, a < b →
    evalPred (fun t => get7 t a + get7 t b == 5) = 0 := by decide

private theorem cert_case3 : ∀ a b c : Fin 7, a < b → b < c →
    evalPred (fun t => (get7 t a + get7 t b + get7 t c) % 5 == 0) = 0 := by decide

private theorem cert_case4 : ∀ a b c d : Fin 7,
    a < b → c < d → a < c → b ≠ c → b ≠ d →
    evalPred (fun t => get7 t a + get7 t b == 5 && get7 t c + get7 t d == 5) = 0 := by decide


private def isValidTerm7 (t : Term7) : Bool :=
  (1 <= get7 t 0 && get7 t 0 <= 4) &&
  (1 <= get7 t 1 && get7 t 1 <= 4) &&
  (1 <= get7 t 2 && get7 t 2 <= 4) &&
  (1 <= get7 t 3 && get7 t 3 <= 4) &&
  (1 <= get7 t 4 && get7 t 4 <= 4) &&
  (1 <= get7 t 5 && get7 t 5 <= 4) &&
  (1 <= get7 t 6 && get7 t 6 <= 4) &&
  ((get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3 + get7 t 4 + get7 t 5 + get7 t 6) % 5 == 0)

private def isExt7Bool (t : Term7) : Bool :=
  let s0 : Nat := 0
  let s1 : Nat := get7 t 0 % 5
  let s2 : Nat := (get7 t 0 + get7 t 1) % 5
  let s3 : Nat := (get7 t 0 + get7 t 1 + get7 t 2) % 5
  let s4 : Nat := (get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3) % 5
  let s5 : Nat := (get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3 + get7 t 4) % 5
  let s6 : Nat := (get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3 + get7 t 4 + get7 t 5) % 5
  [0, 1, 2, 3, 4].any (fun r => r != s0 && r != s1 && r != s2 && r != s3 && r != s4 && r != s5 && r != s6)

private def vecOfTerm7 (t : Term7) : Fin 7 → ZMod 5 :=
  fun i => (get7 t i : ZMod 5)

private def psum7 (x : Fin 7 → ZMod 5) : Fin 7 → ZMod 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => x 0 + x 1
  | ⟨3, _⟩ => x 0 + x 1 + x 2
  | ⟨4, _⟩ => x 0 + x 1 + x 2 + x 3
  | ⟨5, _⟩ => x 0 + x 1 + x 2 + x 3 + x 4
  | ⟨6, _⟩ => x 0 + x 1 + x 2 + x 3 + x 4 + x 5

private def IsExt7 (x : Fin 7 → ZMod 5) : Prop :=
  ∃ r : ZMod 5, ∀ j : Fin 7, psum7 x j ≠ r

private def sumTermsF (F : (Fin 7 → ZMod 5) → ℤ) (l : List Term7) : ℤ :=
  match l with
  | [] => 0
  | t :: ts => t.2.2.2.2.2.2.2 * F (vecOfTerm7 t) + sumTermsF F ts

private def evalCert7 (F : (Fin 7 → ZMod 5) → ℤ) : ℤ :=
  sumTermsF F certChunk0 + sumTermsF F certChunk1 + sumTermsF F certChunk2 + sumTermsF F certChunk3 +
  sumTermsF F certChunk4 + sumTermsF F certChunk5 + sumTermsF F certChunk6 + sumTermsF F certChunk7 +
  sumTermsF F certChunk8 + sumTermsF F certChunk9

private lemma sumTermsF_smul (F : (Fin 7 → ZMod 5) → ℤ) (l : List Term7) :
    sumTermsF (fun x => 4 * F x) l = 4 * sumTermsF F l := by
  induction l with
  | nil => simp [sumTermsF]
  | cons t ts ih => simp only [sumTermsF, ih]; ring

private lemma sumTermsF_sub (F G : (Fin 7 → ZMod 5) → ℤ) (l : List Term7) :
    sumTermsF (fun x => F x - G x) l = sumTermsF F l - sumTermsF G l := by
  induction l with
  | nil => simp [sumTermsF]
  | cons t ts ih => simp only [sumTermsF, ih]; ring

private lemma sumTermsF_eq_zero (F : (Fin 7 → ZMod 5) → ℤ) (l : List Term7)
    (h : ∀ t ∈ l, F (vecOfTerm7 t) = 0) : sumTermsF F l = 0 := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [sumTermsF, h t List.mem_cons_self, mul_zero, zero_add]
    exact ih (fun s hs => h s (List.mem_cons_of_mem _ hs))

private lemma sumTermsF_eq_sumTerms (F : (Fin 7 → ZMod 5) → ℤ) (P : Term7 → Bool) (l : List Term7)
    (h : ∀ t ∈ l, F (vecOfTerm7 t) = if P t then 1 else 0) :
    sumTermsF F l = sumTerms P l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [sumTermsF, sumTerms, h t List.mem_cons_self]
    rw [ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    cases P t <;> simp

private lemma evalCert7_smul (F : (Fin 7 → ZMod 5) → ℤ) :
    evalCert7 (fun x => 4 * F x) = 4 * evalCert7 F := by
  dsimp only [evalCert7]
  simp only [sumTermsF_smul]
  ring

private lemma evalCert7_sub (F G : (Fin 7 → ZMod 5) → ℤ) :
    evalCert7 (fun x => F x - G x) = evalCert7 F - evalCert7 G := by
  dsimp only [evalCert7]
  simp only [sumTermsF_sub]
  ring

private lemma cert_valid_all :
    certChunk0.all isValidTerm7 = true ∧ certChunk1.all isValidTerm7 = true ∧
    certChunk2.all isValidTerm7 = true ∧ certChunk3.all isValidTerm7 = true ∧
    certChunk4.all isValidTerm7 = true ∧ certChunk5.all isValidTerm7 = true ∧
    certChunk6.all isValidTerm7 = true ∧ certChunk7.all isValidTerm7 = true ∧
    certChunk8.all isValidTerm7 = true ∧ certChunk9.all isValidTerm7 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

private lemma cert_good_ext :
    (certChunk0.drop 6).all isExt7Bool = true ∧ certChunk1.all isExt7Bool = true ∧
    certChunk2.all isExt7Bool = true ∧ certChunk3.all isExt7Bool = true ∧
    certChunk4.all isExt7Bool = true ∧ certChunk5.all isExt7Bool = true ∧
    certChunk6.all isExt7Bool = true ∧ certChunk7.all isExt7Bool = true ∧
    certChunk8.all isExt7Bool = true ∧ certChunk9.all isExt7Bool = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

private lemma validTerm7_bounds {t : Term7} (hv : isValidTerm7 t = true) (i : Fin 7) :
    1 ≤ get7 t i ∧ get7 t i ≤ 4 := by
  simp only [isValidTerm7, Bool.and_eq_true, decide_eq_true_eq] at hv
  fin_cases i <;> dsimp only [get7] at hv ⊢ <;> omega

private lemma validTerm7_nz {t : Term7} (hv : isValidTerm7 t = true) (i : Fin 7) :
    vecOfTerm7 t i ≠ 0 := by
  have ⟨h1, h4⟩ := validTerm7_bounds hv i
  dsimp only [vecOfTerm7]
  intro h0
  have hdvd : 5 ∣ get7 t i := (ZMod.natCast_eq_zero_iff (get7 t i) 5).mp h0
  omega

private lemma validTerm7_sum {t : Term7} (hv : isValidTerm7 t = true) :
    (∑ i : Fin 7, vecOfTerm7 t i) = 0 := by
  simp only [isValidTerm7, Bool.and_eq_true, beq_iff_eq] at hv
  have hmod : (get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3 + get7 t 4 + get7 t 5 + get7 t 6) % 5 = 0 :=
    hv.2
  have hsum : (∑ i : Fin 7, vecOfTerm7 t i) =
      ((get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3 + get7 t 4 + get7 t 5 + get7 t 6 : ℕ) : ZMod 5) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, vecOfTerm7]
    push_cast
    ring
  rw [hsum]
  exact (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero hmod)

private lemma validTerm7_pair_zero {t : Term7} (hv : isValidTerm7 t = true) (a b : Fin 7) :
    vecOfTerm7 t a + vecOfTerm7 t b = 0 ↔ (get7 t a + get7 t b == 5) = true := by
  have ha := validTerm7_bounds hv a
  have hb := validTerm7_bounds hv b
  have hcast : vecOfTerm7 t a + vecOfTerm7 t b = ((get7 t a + get7 t b : ℕ) : ZMod 5) := by
    simp [vecOfTerm7]
  rw [hcast, ZMod.natCast_eq_zero_iff, beq_iff_eq]
  constructor <;> intro h <;> omega

private lemma validTerm7_triple_zero {t : Term7} (hv : isValidTerm7 t = true) (a b c : Fin 7) :
    vecOfTerm7 t a + vecOfTerm7 t b + vecOfTerm7 t c = 0 ↔
      ((get7 t a + get7 t b + get7 t c) % 5 == 0) = true := by
  have hcast : vecOfTerm7 t a + vecOfTerm7 t b + vecOfTerm7 t c =
      ((get7 t a + get7 t b + get7 t c : ℕ) : ZMod 5) := by
    simp [vecOfTerm7]
  rw [hcast, ZMod.natCast_eq_zero_iff, beq_iff_eq]
  exact Nat.dvd_iff_mod_eq_zero

private lemma isExt7_of_isExt7Bool {t : Term7} (hext : isExt7Bool t = true) :
    IsExt7 (vecOfTerm7 t) := by
  simp only [isExt7Bool, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hext
  rcases hext with ⟨r, hr_mem, ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩
  have hr5 : r < 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem; omega
  refine ⟨(r : ZMod 5), fun j heq => ?_⟩
  have hmod_eq : ∀ n : ℕ, ((n : ℕ) : ZMod 5) = (r : ZMod 5) → r = n % 5 := by
    intro n hn
    have h1' := (ZMod.natCast_eq_natCast_iff' n r 5).mp hn
    rw [Nat.mod_eq_of_lt hr5] at h1'
    exact h1'.symm
  fin_cases j
  · exact h0 (hmod_eq 0 (by simpa [psum7] using heq))
  · exact h1 (hmod_eq (get7 t 0) (by simpa [psum7, vecOfTerm7] using heq))
  · exact h2 (hmod_eq (get7 t 0 + get7 t 1) (by simpa [psum7, vecOfTerm7] using heq))
  · exact h3 (hmod_eq (get7 t 0 + get7 t 1 + get7 t 2) (by simpa [psum7, vecOfTerm7] using heq))
  · exact h4 (hmod_eq (get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3) (by simpa [psum7, vecOfTerm7] using heq))
  · exact h5 (hmod_eq (get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3 + get7 t 4)
      (by simpa [psum7, vecOfTerm7] using heq))
  · exact h6 (hmod_eq (get7 t 0 + get7 t 1 + get7 t 2 + get7 t 3 + get7 t 4 + get7 t 5)
      (by simpa [psum7, vecOfTerm7] using heq))

private lemma card_eq_two_ordered {A : Finset (Fin 7)} (hA : A.card = 2) :
    ∃ a b : Fin 7, a < b ∧ A = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hA
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x, y, hlt, rfl⟩
  · exact ⟨y, x, hgt, Finset.pair_comm x y⟩

private lemma card_eq_three_ordered {A : Finset (Fin 7)} (hA : A.card = 3) :
    ∃ a b c : Fin 7, a < b ∧ b < c ∧ A = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hA
  have h1 : ∀ u v w : Fin 7, u < v → v < w → ({u, v, w} : Finset (Fin 7)) = {u, v, w} :=
    fun _ _ _ _ _ => rfl
  rcases lt_or_gt_of_ne hxy with hxy' | hxy'
  · rcases lt_or_gt_of_ne hyz with hyz' | hyz'
    · exact ⟨x, y, z, hxy', hyz', rfl⟩
    · rcases lt_or_gt_of_ne hxz with hxz' | hxz'
      · exact ⟨x, z, y, hxz', hyz', by ext i; simp [or_comm, or_left_comm]⟩
      · exact ⟨z, x, y, hxz', hxy', by ext i; simp [or_comm, or_left_comm]⟩
  · rcases lt_or_gt_of_ne hxz with hxz' | hxz'
    · exact ⟨y, x, z, hxy', hxz', by ext i; simp [or_comm, or_left_comm]⟩
    · rcases lt_or_gt_of_ne hyz with hyz' | hyz'
      · exact ⟨y, z, x, hyz', hxz', by ext i; simp [or_comm, or_left_comm]⟩
      · exact ⟨z, y, x, hyz', hxy', by ext i; simp [or_comm, or_left_comm]⟩

private lemma evalCert7_eq_evalPred_of_valid (F : (Fin 7 → ZMod 5) → ℤ) (P : Term7 → Bool)
    (h : ∀ t : Term7, isValidTerm7 t = true → F (vecOfTerm7 t) = if P t then 1 else 0) :
    evalCert7 F = evalPred P := by
  have hv := cert_valid_all
  have hchunk : ∀ l : List Term7, l.all isValidTerm7 = true → sumTermsF F l = sumTerms P l := by
    intro l hl
    refine sumTermsF_eq_sumTerms F P l (fun t ht => h t (List.all_eq_true.mp hl t ht))
  dsimp only [evalCert7, evalPred]
  rw [hchunk _ hv.1, hchunk _ hv.2.1, hchunk _ hv.2.2.1, hchunk _ hv.2.2.2.1,
    hchunk _ hv.2.2.2.2.1, hchunk _ hv.2.2.2.2.2.1, hchunk _ hv.2.2.2.2.2.2.1,
    hchunk _ hv.2.2.2.2.2.2.2.1, hchunk _ hv.2.2.2.2.2.2.2.2.1, hchunk _ hv.2.2.2.2.2.2.2.2.2]

private lemma evalCert7_baseInd_zero (W : Type) [DecidableEq W] (p : Fin 7 → W) :
    evalCert7 (baseInd p) = 0 := by
  by_cases hsing : ∃ i₀ : Fin 7, ∀ j : Fin 7, p j = p i₀ → j = i₀
  · obtain ⟨i₀, hi₀⟩ := hsing
    have hv := cert_valid_all
    have hchunk : ∀ l : List Term7, l.all isValidTerm7 = true → sumTermsF (baseInd p) l = 0 := by
      intro l hl
      refine sumTermsF_eq_zero (baseInd p) l (fun t ht => ?_)
      exact baseInd_eq_zero_of_singleton (validTerm7_nz (List.all_eq_true.mp hl t ht)) i₀ hi₀
    dsimp only [evalCert7]
    rw [hchunk _ hv.1, hchunk _ hv.2.1, hchunk _ hv.2.2.1, hchunk _ hv.2.2.2.1,
      hchunk _ hv.2.2.2.2.1, hchunk _ hv.2.2.2.2.2.1, hchunk _ hv.2.2.2.2.2.2.1,
      hchunk _ hv.2.2.2.2.2.2.2.1, hchunk _ hv.2.2.2.2.2.2.2.2.1, hchunk _ hv.2.2.2.2.2.2.2.2.2]
    ring
  · push_neg at hsing
    let imgs : Finset W := Finset.univ.image p
    let fib : W → Finset (Fin 7) := fun w => Finset.univ.filter (fun i : Fin 7 => p i = w)
    have hfib_ge2 : ∀ w ∈ imgs, 2 ≤ (fib w).card := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      obtain ⟨j, hj, hjne⟩ := hsing i
      have hsub : ({i, j} : Finset (Fin 7)) ⊆ fib (p i) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hk with rfl | rfl
        · rfl
        · exact hj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hjne.symm] at hcard
      exact hcard
    have hsum_fib : (∑ w ∈ imgs, (fib w).card) = 7 := by
      have h1 : (∑ w ∈ imgs, (fib w).card) = (Finset.univ : Finset (Fin 7)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := p) (t := imgs) (fun i _ => Finset.mem_image_of_mem p (Finset.mem_univ i))]
      simpa using h1
    have himgs_pos : 1 ≤ imgs.card := by
      exact Finset.card_pos.mpr ⟨p 0, Finset.mem_image_of_mem p (Finset.mem_univ 0)⟩
    have himgs_le3 : imgs.card ≤ 3 := by
      have hle : 2 * imgs.card ≤ ∑ w ∈ imgs, (fib w).card := by
        calc 2 * imgs.card = ∑ _w ∈ imgs, 2 := by simp [mul_comm]
          _ ≤ ∑ w ∈ imgs, (fib w).card := Finset.sum_le_sum (fun w hw => hfib_ge2 w hw)
      omega
    have hfib_sum_all : ∀ y : Fin 7 → ZMod 5,
        (∑ w ∈ imgs, ∑ i ∈ fib w, y i) = ∑ i : Fin 7, y i := by
      intro y
      exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem p (Finset.mem_univ i)) y
    have hfib_empty : ∀ w : W, w ∉ imgs → fib w = ∅ := by
      intro w hw
      ext i
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hpi
      exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hpi⟩)
    have hbase_imgs : ∀ y : Fin 7 → ZMod 5,
        (∀ v : W, (∑ i ∈ fib v, y i) = 0) ↔ ∀ w ∈ imgs, (∑ i ∈ fib w, y i) = 0 := by
      intro y
      constructor
      · intro h w _; exact h w
      · intro h v
        by_cases hv : v ∈ imgs
        · exact h v hv
        · rw [hfib_empty v hv, Finset.sum_empty]
    have hcard_cases : imgs.card = 1 ∨ imgs.card = 2 ∨ imgs.card = 3 := by omega
    rcases hcard_cases with h1 | h2 | h3
    · -- Case 1: `imgs.card = 1`
      obtain ⟨w₁, hw₁⟩ := Finset.card_eq_one.mp h1
      rw [evalCert7_eq_evalPred_of_valid (baseInd p) (fun _ => true)]
      · exact cert_case1
      · intro t hv
        have hsum0 := validTerm7_sum hv
        dsimp only [baseInd]
        rw [if_pos, if_pos rfl]
        rw [hbase_imgs]
        intro w hw
        rw [hw₁, Finset.mem_singleton] at hw
        subst hw
        have htot := hfib_sum_all (vecOfTerm7 t)
        rw [hw₁, Finset.sum_singleton] at htot
        exact htot.trans hsum0
    · -- Case 2: `imgs.card = 2`
      obtain ⟨w₁, w₂, hw12, hw_eq⟩ := Finset.card_eq_two.mp h2
      have htot_card : (fib w₁).card + (fib w₂).card = 7 := by
        rw [hw_eq, Finset.sum_pair hw12] at hsum_fib
        exact hsum_fib
      have hg1 : 2 ≤ (fib w₁).card := hfib_ge2 w₁ (hw_eq ▸ Finset.mem_insert_self _ _)
      have hg2 : 2 ≤ (fib w₂).card := hfib_ge2 w₂ (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      -- Pick the smaller of `{w₁, w₂}`, whose fiber has size 2 or 3!
      have hsmall : ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ imgs = {u₁, u₂} ∧ ((fib u₁).card = 2 ∨ (fib u₁).card = 3) := by
        by_cases hle : (fib w₁).card ≤ 3
        · exact ⟨w₁, w₂, hw12, hw_eq, by omega⟩
        · exact ⟨w₂, w₁, hw12.symm, by rw [hw_eq, Finset.pair_comm], by omega⟩
      obtain ⟨u₁, u₂, hu12, hu_eq, hsz⟩ := hsmall
      have hbase_u1 : ∀ t : Term7, isValidTerm7 t = true →
          baseInd p (vecOfTerm7 t) = if (∑ i ∈ fib u₁, vecOfTerm7 t i) = 0 then 1 else 0 := by
        intro t hv
        have hsum0 := validTerm7_sum hv
        have htot := hfib_sum_all (vecOfTerm7 t)
        rw [hu_eq, Finset.sum_pair hu12] at htot
        dsimp only [baseInd]
        congr 1
        rw [hbase_imgs, hu_eq]
        refine propext ⟨fun h => h u₁ (Finset.mem_insert_self _ _), fun h1 w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · exact h1
        · rw [Finset.mem_singleton.mp hw2]
          linear_combination htot.trans hsum0 - h1
      rcases hsz with hsz2 | hsz3
      · obtain ⟨a, b, hab, hfib_eq⟩ := card_eq_two_ordered hsz2
        rw [evalCert7_eq_evalPred_of_valid (baseInd p) (fun t => get7 t a + get7 t b == 5)]
        · exact cert_case2 a b hab
        · intro t hv
          rw [hbase_u1 t hv, hfib_eq, Finset.sum_pair (ne_of_lt hab)]
          simp only [validTerm7_pair_zero hv a b]
      · obtain ⟨a, b, c, hab, hbc, hfib_eq⟩ := card_eq_three_ordered hsz3
        have hac : a < c := lt_trans hab hbc
        rw [evalCert7_eq_evalPred_of_valid (baseInd p) (fun t => (get7 t a + get7 t b + get7 t c) % 5 == 0)]
        · exact cert_case3 a b c hab hbc
        · intro t hv
          rw [hbase_u1 t hv, hfib_eq]
          have hsum3 : (∑ i ∈ ({a, b, c} : Finset (Fin 7)), vecOfTerm7 t i) =
              vecOfTerm7 t a + vecOfTerm7 t b + vecOfTerm7 t c := by
            rw [Finset.sum_insert (by simp [ne_of_lt hab, ne_of_lt hac]),
              Finset.sum_pair (ne_of_lt hbc), add_assoc]
          rw [hsum3]
          simp only [validTerm7_triple_zero hv a b c]
    · -- Case 3: `imgs.card = 3`
      obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hw_eq⟩ := Finset.card_eq_three.mp h3
      have htot_card : (fib w₁).card + (fib w₂).card + (fib w₃).card = 7 := by
        rw [hw_eq, Finset.sum_insert (by simp [hw12, hw13]), Finset.sum_pair hw23, ← add_assoc] at hsum_fib
        exact hsum_fib
      have hg1 : 2 ≤ (fib w₁).card := hfib_ge2 w₁ (hw_eq ▸ Finset.mem_insert_self _ _)
      have hg2 : 2 ≤ (fib w₂).card := hfib_ge2 w₂ (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hg3 : 2 ≤ (fib w₃).card := hfib_ge2 w₃ (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have htwo2 : ∃ u₁ u₂ u₃ : W, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ imgs = {u₁, u₂, u₃} ∧
          (fib u₁).card = 2 ∧ (fib u₂).card = 2 := by
        by_cases h1_3 : (fib w₁).card = 3
        · exact ⟨w₂, w₃, w₁, hw23, hw12.symm, hw13.symm,
            by rw [hw_eq]; ext z; simp [or_comm, or_left_comm], by omega, by omega⟩
        · by_cases h2_3 : (fib w₂).card = 3
          · exact ⟨w₁, w₃, w₂, hw13, hw12, hw23.symm,
              by rw [hw_eq]; ext z; simp [or_comm, or_left_comm], by omega, by omega⟩
          · exact ⟨w₁, w₂, w₃, hw12, hw13, hw23, hw_eq, by omega, by omega⟩
      obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hu_eq, hsz1, hsz2⟩ := htwo2
      obtain ⟨a₀, b₀, ha0b0, hfib1⟩ := card_eq_two_ordered hsz1
      obtain ⟨c₀, d₀, hc0d0, hfib2⟩ := card_eq_two_ordered hsz2
      have hdisj : Disjoint (fib u₁) (fib u₂) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact hu12 ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
      have ha0_ne_c0 : a₀ ≠ c₀ := by
        intro heq; subst heq
        exact Finset.disjoint_left.mp hdisj (hfib1 ▸ Finset.mem_insert_self _ _) (hfib2 ▸ Finset.mem_insert_self _ _)
      have hord : ∃ v₁ v₂ a b c d : _, v₁ ≠ v₂ ∧ v₁ ≠ u₃ ∧ v₂ ≠ u₃ ∧ imgs = {v₁, v₂, u₃} ∧
          a < b ∧ c < d ∧ a < c ∧ b ≠ c ∧ b ≠ d ∧ fib v₁ = {a, b} ∧ fib v₂ = {c, d} := by
        have hdisj_elts : ∀ x ∈ ({a₀, b₀} : Finset (Fin 7)), ∀ y ∈ ({c₀, d₀} : Finset (Fin 7)), x ≠ y := by
          intro x hx y hy hxy; subst hxy
          exact Finset.disjoint_left.mp hdisj (hfib1 ▸ hx) (hfib2 ▸ hy)
        rcases lt_or_gt_of_ne ha0_ne_c0 with hlt | hgt
        · exact ⟨u₁, u₂, a₀, b₀, c₀, d₀, hu12, hu13, hu23, hu_eq, ha0b0, hc0d0, hlt,
            hdisj_elts b₀ (by simp) c₀ (by simp), hdisj_elts b₀ (by simp) d₀ (by simp), hfib1, hfib2⟩
        · exact ⟨u₂, u₁, c₀, d₀, a₀, b₀, hu12.symm, hu23, hu13,
            by rw [hu_eq]; ext z; simp [or_comm, or_left_comm], hc0d0, ha0b0, hgt,
            (hdisj_elts a₀ (by simp) d₀ (by simp)).symm, (hdisj_elts b₀ (by simp) d₀ (by simp)).symm, hfib2, hfib1⟩
      obtain ⟨v₁, v₂, a, b, c, d, hv12, hv13, hv23, hv_eq, hab, hcd, hac, hbc, hbd, hfv1, hfv2⟩ := hord
      rw [evalCert7_eq_evalPred_of_valid (baseInd p)
        (fun t => get7 t a + get7 t b == 5 && get7 t c + get7 t d == 5)]
      · exact cert_case4 a b c d hab hcd hac hbc hbd
      · intro t hv
        have hsum0 := validTerm7_sum hv
        have htot := hfib_sum_all (vecOfTerm7 t)
        rw [hv_eq, Finset.sum_insert (by simp [hv12, hv13]), Finset.sum_pair hv23] at htot
        dsimp only [baseInd]
        congr 1
        rw [hbase_imgs, hv_eq, Bool.and_eq_true, ← validTerm7_pair_zero hv a b,
          ← validTerm7_pair_zero hv c d]
        refine propext ⟨fun h => ?_, fun ⟨h1, h2⟩ w hw => ?_⟩
        · have hv1 := h v₁ (Finset.mem_insert_self _ _)
          have hv2 := h v₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          rw [hfv1, Finset.sum_pair (ne_of_lt hab)] at hv1
          rw [hfv2, Finset.sum_pair (ne_of_lt hcd)] at hv2
          exact ⟨hv1, hv2⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · rw [hfv1, Finset.sum_pair (ne_of_lt hab)]; exact h1
          · rcases Finset.mem_insert.mp hw' with rfl | hw''
            · rw [hfv2, Finset.sum_pair (ne_of_lt hcd)]; exact h2
            · rw [Finset.mem_singleton.mp hw'']
              rw [hfv1, Finset.sum_pair (ne_of_lt hab), hfv2, Finset.sum_pair (ne_of_lt hcd)] at htot
              linear_combination htot.trans hsum0 - h1 - h2

private lemma flowCount_7_cert_zero {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (port : Fin 7 → V) :
    evalCert7 (flowCount tail head port) = 0 :=
  flowCount_lin_zero (k := 7) evalCert7 evalCert7_smul evalCert7_sub evalCert7_baseInd_zero
    (Fintype.card E) V E tail head port rfl

private lemma bad7_of_nonext_223 (x : Fin 7 → ZMod 5) (hx0 : x 0 = 1)
    (hx_nz : ∀ i, x i ≠ 0) (h012 : x 0 + x 1 + x 2 = 0)
    (h34 : x 3 + x 4 = 0) (h56 : x 5 + x 6 = 0) (hnonext : ¬ IsExt7 x) :
    x = vecOfTerm7 (1, 1, 3, 3, 2, 4, 1, 2) ∨
    x = vecOfTerm7 (1, 1, 3, 4, 1, 3, 2, 2) ∨
    x = vecOfTerm7 (1, 2, 2, 2, 3, 4, 1, 2) ∨
    x = vecOfTerm7 (1, 2, 2, 4, 1, 2, 3, 2) ∨
    x = vecOfTerm7 (1, 3, 1, 2, 3, 3, 2, 2) ∨
    x = vecOfTerm7 (1, 3, 1, 3, 2, 2, 3, 2) := by
  have hx2 : x 2 = -(1 + x 1) := by linear_combination h012 - hx0
  have hx4 : x 4 = -x 3 := by linear_combination h34
  have hx6 : x 6 = -x 5 := by linear_combination h56
  have hcover : ∀ r : ZMod 5, ∃ j : Fin 7, psum7 x j = r := by
    intro r; by_contra hno; push_neg at hno; exact hnonext ⟨r, hno⟩
  -- For `x` of this shape, `psum7 x` takes values `0, 1, 1 + x 1, 0, x 3, 0, x 5`.
  have hval : ∀ r : ZMod 5, r = 0 ∨ r = 1 ∨ r = 1 + x 1 ∨ r = x 3 ∨ r = x 5 := by
    intro r
    obtain ⟨j, hj⟩ := hcover r
    fin_cases j
    · left; simpa [psum7] using hj.symm
    · right; left; simpa [psum7, hx0] using hj.symm
    · right; right; left; simpa [psum7, hx0] using hj.symm
    · left; rw [← hj]; simp only [psum7]; exact h012
    · right; right; right; left; rw [← hj]; simp only [psum7]; linear_combination h012
    · left; rw [← hj]; simp only [psum7]; linear_combination h012 + h34
    · right; right; right; right; rw [← hj]; simp only [psum7]; linear_combination h012 + h34
  have htriple : ∀ a b c : ZMod 5,
      a ≠ 0 → -(1 + a) ≠ 0 → b ≠ 0 → c ≠ 0 →
      (∀ r : ZMod 5, r = 0 ∨ r = 1 ∨ r = 1 + a ∨ r = b ∨ r = c) →
      (a = 1 ∧ b = 3 ∧ c = 4) ∨ (a = 1 ∧ b = 4 ∧ c = 3) ∨
      (a = 2 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 2) ∨
      (a = 3 ∧ b = 2 ∧ c = 3) ∨ (a = 3 ∧ b = 3 ∧ c = 2) := by
    decide
  have hres := htriple (x 1) (x 3) (x 5) (hx_nz 1) (hx2 ▸ hx_nz 2) (hx_nz 3) (hx_nz 5) hval
  rcases hres with ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩
  · left; ext i; fin_cases i <;> simp [hx0, hx2, hx4, hx6, h1, h3, h5, vecOfTerm7, get7] <;> decide
  · right; left; ext i; fin_cases i <;> simp [hx0, hx2, hx4, hx6, h1, h3, h5, vecOfTerm7, get7] <;> decide
  · right; right; left; ext i; fin_cases i <;> simp [hx0, hx2, hx4, hx6, h1, h3, h5, vecOfTerm7, get7] <;> decide
  · right; right; right; left; ext i; fin_cases i <;> simp [hx0, hx2, hx4, hx6, h1, h3, h5, vecOfTerm7, get7] <;> decide
  · right; right; right; right; left; ext i; fin_cases i <;> simp [hx0, hx2, hx4, hx6, h1, h3, h5, vecOfTerm7, get7] <;> decide
  · right; right; right; right; right; ext i; fin_cases i <;> simp [hx0, hx2, hx4, hx6, h1, h3, h5, vecOfTerm7, get7] <;> decide

private lemma flowCount_7_no_223_nonext {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (port : Fin 7 → V)
    (hno_ext : ∀ x : Fin 7 → ZMod 5, (∀ i, x i ≠ 0) →
      (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 = 0) → IsExt7 x →
      flowCount tail head port x = 0)
    (x : Fin 7 → ZMod 5) (hx0 : x 0 = 1) (hx_nz : ∀ i, x i ≠ 0)
    (h012 : x 0 + x 1 + x 2 = 0) (h34 : x 3 + x 4 = 0) (h56 : x 5 + x 6 = 0) :
    flowCount tail head port x = 0 := by
  by_cases hext : IsExt7 x
  · exact hno_ext x hx_nz (by linear_combination h012 + h34 + h56) hext
  · have hcert0 := flowCount_7_cert_zero tail head port
    have hv := cert_valid_all
    have hg := cert_good_ext
    have hzero_list : ∀ l : List Term7, l.all isValidTerm7 = true → l.all isExt7Bool = true →
        sumTermsF (flowCount tail head port) l = 0 := by
      intro l hvl hgl
      refine sumTermsF_eq_zero _ l (fun t ht => ?_)
      have hvt := List.all_eq_true.mp hvl t ht
      have hgt := List.all_eq_true.mp hgl t ht
      have hsum7 : vecOfTerm7 t 0 + vecOfTerm7 t 1 + vecOfTerm7 t 2 + vecOfTerm7 t 3 +
          vecOfTerm7 t 4 + vecOfTerm7 t 5 + vecOfTerm7 t 6 = 0 := by
        have hs := validTerm7_sum hvt
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
        change vecOfTerm7 t 0 + (vecOfTerm7 t 1 + (vecOfTerm7 t 2 + (vecOfTerm7 t 3 +
          (vecOfTerm7 t 4 + (vecOfTerm7 t 5 + vecOfTerm7 t 6))))) = 0 at hs
        linear_combination hs
      exact hno_ext (vecOfTerm7 t) (validTerm7_nz hvt) hsum7 (isExt7_of_isExt7Bool hgt)
    have hdrop_valid : (certChunk0.drop 6).all isValidTerm7 = true := by
      rw [List.all_eq_true]
      intro t ht
      exact List.all_eq_true.mp hv.1 t (List.mem_of_mem_drop ht)
    have hdrop0 : sumTermsF (flowCount tail head port) (certChunk0.drop 6) = 0 :=
      hzero_list (certChunk0.drop 6) hdrop_valid hg.1
    have hchunk0_eq : sumTermsF (flowCount tail head port) certChunk0 =
        2 * flowCount tail head port (vecOfTerm7 (1, 1, 3, 3, 2, 4, 1, 2)) +
        2 * flowCount tail head port (vecOfTerm7 (1, 1, 3, 4, 1, 3, 2, 2)) +
        2 * flowCount tail head port (vecOfTerm7 (1, 2, 2, 2, 3, 4, 1, 2)) +
        2 * flowCount tail head port (vecOfTerm7 (1, 2, 2, 4, 1, 2, 3, 2)) +
        2 * flowCount tail head port (vecOfTerm7 (1, 3, 1, 2, 3, 3, 2, 2)) +
        2 * flowCount tail head port (vecOfTerm7 (1, 3, 1, 3, 2, 2, 3, 2)) +
        sumTermsF (flowCount tail head port) (certChunk0.drop 6) := by
      simp only [certChunk0, List.drop, sumTermsF]
      ring
    dsimp only [evalCert7] at hcert0
    rw [hchunk0_eq, hdrop0,
      hzero_list _ hv.2.1 hg.2.1, hzero_list _ hv.2.2.1 hg.2.2.1,
      hzero_list _ hv.2.2.2.1 hg.2.2.2.1, hzero_list _ hv.2.2.2.2.1 hg.2.2.2.2.1,
      hzero_list _ hv.2.2.2.2.2.1 hg.2.2.2.2.2.1, hzero_list _ hv.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.1,
      hzero_list _ hv.2.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.1,
      hzero_list _ hv.2.2.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.2.2.1,
      hzero_list _ hv.2.2.2.2.2.2.2.2.2 hg.2.2.2.2.2.2.2.2.2] at hcert0
    have hn1 := flowCount_nonneg tail head port (vecOfTerm7 (1, 1, 3, 3, 2, 4, 1, 2))
    have hn2 := flowCount_nonneg tail head port (vecOfTerm7 (1, 1, 3, 4, 1, 3, 2, 2))
    have hn3 := flowCount_nonneg tail head port (vecOfTerm7 (1, 2, 2, 2, 3, 4, 1, 2))
    have hn4 := flowCount_nonneg tail head port (vecOfTerm7 (1, 2, 2, 4, 1, 2, 3, 2))
    have hn5 := flowCount_nonneg tail head port (vecOfTerm7 (1, 3, 1, 2, 3, 3, 2, 2))
    have hn6 := flowCount_nonneg tail head port (vecOfTerm7 (1, 3, 1, 3, 2, 2, 3, 2))
    rcases bad7_of_nonext_223 x hx0 hx_nz h012 h34 h56 hext with rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith


/-! ### Section 5: Minimal counterexample reductions -/

private def HasFlowUpTo (n m : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (Fintype.card V < n ∨ (Fintype.card V = n ∧ Fintype.card E < m)) →
    Bridgeless tail head →
    (∀ v : V, deg tail head v ≤ 3) →
    ∃ f : E → ZMod 5, IsNZFlow5 tail head f

private def inEnd {V E : Type} [DecidableEq V] (tail head : E → V) (S : Finset V) (e : E) : V :=
  if tail e ∈ S then tail e else head e

private def outEnd {V E : Type} [DecidableEq V] (tail head : E → V) (S : Finset V) (e : E) : V :=
  if tail e ∈ S then head e else tail e

private lemma cut_ends_spec {V E : Type} [Fintype E] [DecidableEq V]
    {tail head : E → V} {S : Finset V} {e : E} (he : e ∈ cutEdges tail head S) :
    inEnd tail head S e ∈ S ∧ outEnd tail head S e ∉ S ∧ tail e ≠ head e ∧
    ((tail e = inEnd tail head S e ∧ head e = outEnd tail head S e) ∨
     (tail e = outEnd tail head S e ∧ head e = inEnd tail head S e)) := by
  have h := (Finset.mem_filter.mp he).2
  dsimp only [inEnd, outEnd]
  rcases h with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · refine ⟨by simp [ht], by simp [ht, hh], fun heq => hh (heq ▸ ht), Or.inl ⟨by simp [ht], by simp [ht]⟩⟩
  · refine ⟨by simp [ht, hh], by simp [ht], fun heq => ht (heq.symm ▸ hh), Or.inr ⟨by simp [ht], by simp [ht]⟩⟩

private lemma inEnd_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {S : Finset V} {e : E} (he : e ∈ cutEdges tail head S) :
    inEnd tail head Sᶜ e = outEnd tail head S e := by
  have h := (Finset.mem_filter.mp he).2
  dsimp only [inEnd, outEnd]
  rcases h with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [ht, hh]

private lemma outEnd_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {S : Finset V} {e : E} (he : e ∈ cutEdges tail head S) :
    outEnd tail head Sᶜ e = inEnd tail head S e := by
  have h := (Finset.mem_filter.mp he).2
  dsimp only [inEnd, outEnd]
  rcases h with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [ht, hh]

private lemma glue_cut_portFlows {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {k : ℕ}
    {tail head : E → V} (S : Finset V) (ce : Fin k → E)
    (hce_inj : Function.Injective ce)
    (hce_eq : cutEdges tail head S = Finset.univ.image ce)
    (x : Fin k → ZMod 5) (hx_nz : ∀ i, x i ≠ 0)
    (fA : ↥(innerEdges tail head S) → ZMod 5)
    (hfA : IsPortFlow (fun e : ↥(innerEdges tail head S) => tail e.1)
      (fun e : ↥(innerEdges tail head S) => head e.1) (fun i => inEnd tail head S (ce i)) x fA)
    (fB : ↥(innerEdges tail head Sᶜ) → ZMod 5)
    (hfB : IsPortFlow (fun e : ↥(innerEdges tail head Sᶜ) => tail e.1)
      (fun e : ↥(innerEdges tail head Sᶜ) => head e.1) (fun i => outEnd tail head S (ce i))
      (fun i => -x i) fB) :
    ∃ f : E → ZMod 5, IsNZFlow5 tail head f := by
  let A := innerEdges tail head S
  let B := innerEdges tail head Sᶜ
  let C := cutEdges tail head S
  have hce_mem : ∀ i : Fin k, ce i ∈ C := fun i => by
    change ce i ∈ cutEdges tail head S
    rw [hce_eq]
    exact Finset.mem_image_of_mem ce (Finset.mem_univ i)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
  have hdisjAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩
    · exact hhn hh
    · exact htn ht
  have hdisjBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
    have htn : tail e ∉ S := Finset.mem_compl.mp ht
    have hhn : head e ∉ S := Finset.mem_compl.mp hh
    rcases (Finset.mem_filter.mp h2).2 with ⟨ht', _⟩ | ⟨hh', _⟩
    · exact htn ht'
    · exact hhn hh'
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext e
    simp only [A, B, C, innerEdges, cutEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl, iff_true]
    by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> tauto
  let f : E → ZMod 5 := fun e =>
    if hA : e ∈ A then fA ⟨e, hA⟩
    else if hB : e ∈ B then fB ⟨e, hB⟩
    else if hC : ∃ i : Fin k, ce i = e then
      -(incSign tail head (inEnd tail head S (ce (Classical.choose hC))) (ce (Classical.choose hC))) *
        x (Classical.choose hC)
    else 1
  have hf_A : ∀ e (hA : e ∈ A), f e = fA ⟨e, hA⟩ := fun e hA => by dsimp only [f]; rw [dif_pos hA]
  have hf_B : ∀ e (hB : e ∈ B), f e = fB ⟨e, hB⟩ := fun e hB => by
    have hnA : e ∉ A := Finset.disjoint_right.mp hdisjAB hB
    dsimp only [f]; rw [dif_neg hnA, dif_pos hB]
  have hf_C : ∀ i : Fin k, f (ce i) = -(incSign tail head (inEnd tail head S (ce i)) (ce i)) * x i := by
    intro i
    have hmemC : ce i ∈ C := hce_mem i
    have hnA : ce i ∉ A := Finset.disjoint_right.mp hdisjAC hmemC
    have hnB : ce i ∉ B := Finset.disjoint_right.mp hdisjBC hmemC
    have hex : ∃ j : Fin k, ce j = ce i := ⟨i, rfl⟩
    dsimp only [f]
    rw [dif_neg hnA, dif_neg hnB, dif_pos hex]
    have hch : Classical.choose hex = i := hce_inj (Classical.choose_spec hex)
    rw [hch]
  refine ⟨f, (isNZFlow5_iff_incSign tail head f).mpr ⟨?_, ?_⟩⟩
  · intro e
    by_cases hA : e ∈ A
    · rw [hf_A e hA]; exact hfA.1 ⟨e, hA⟩
    · by_cases hB : e ∈ B
      · rw [hf_B e hB]; exact hfB.1 ⟨e, hB⟩
      · have hC : e ∈ cutEdges tail head S := by
          have : e ∈ A ∪ B ∪ C := hunion ▸ Finset.mem_univ e
          simp only [Finset.mem_union] at this
          tauto
        rw [hce_eq] at hC
        rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
        rw [hf_C i]
        have ⟨_, _, hne, hend⟩ := cut_ends_spec (hce_mem i)
        have hinc : incSign tail head (inEnd tail head S (ce i)) (ce i) ≠ 0 :=
          incSign_ne_zero_of_end hne hend
        exact zmod5_mul_ne_zero (neg_ne_zero.mpr hinc) (hx_nz i)
  · intro v
    have hsplit : (∑ e : E, incSign tail head v e * f e) =
        (∑ e ∈ A, incSign tail head v e * f e) +
        (∑ e ∈ B, incSign tail head v e * f e) +
        (∑ e ∈ C, incSign tail head v e * f e) := by
      rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
        Finset.sum_union hdisjAB]
    rw [hsplit]
    have hsumA : (∑ e ∈ A, incSign tail head v e * f e) =
        ∑ e : ↥A, incSign (fun d : ↥A => tail d.1) (fun d : ↥A => head d.1) v e * fA e := by
      rw [← Finset.sum_coe_sort A (fun e => incSign tail head v e * f e)]
      refine Finset.sum_congr rfl (fun e _ => by rw [hf_A e.1 e.2]; rfl)
    have hsumB : (∑ e ∈ B, incSign tail head v e * f e) =
        ∑ e : ↥B, incSign (fun d : ↥B => tail d.1) (fun d : ↥B => head d.1) v e * fB e := by
      rw [← Finset.sum_coe_sort B (fun e => incSign tail head v e * f e)]
      refine Finset.sum_congr rfl (fun e _ => by rw [hf_B e.1 e.2]; rfl)
    have hsumC : (∑ e ∈ C, incSign tail head v e * f e) =
        ∑ i : Fin k, incSign tail head v (ce i) * f (ce i) := by
      rw [show C = cutEdges tail head S from rfl, hce_eq, Finset.sum_image (fun i _ j _ hij => hce_inj hij)]
    by_cases hv : v ∈ S
    · have hB0 : (∑ e ∈ B, incSign tail head v e * f e) = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩
        have htn : tail e ≠ v := fun h => (Finset.mem_compl.mp ht) (h ▸ hv)
        have hhn : head e ≠ v := fun h => (Finset.mem_compl.mp hh) (h ▸ hv)
        rw [incSign_eq_zero_of_ne htn hhn, zero_mul]
      have hC_val : (∑ e ∈ C, incSign tail head v e * f e) =
          -(∑ i ∈ Finset.univ.filter (fun i : Fin k => inEnd tail head S (ce i) = v), x i) := by
        rw [hsumC, ← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have ⟨hin, hout, hne, hend⟩ := cut_ends_spec (hce_mem i)
        by_cases hvi : inEnd tail head S (ce i) = v
        · rw [if_pos hvi, hf_C i, hvi]
          have hsq := incSign_self_sq hne (hvi ▸ hend)
          linear_combination -x i * hsq
        · rw [if_neg hvi]
          have hvo : outEnd tail head S (ce i) ≠ v := fun h => hout (h ▸ hv)
          have htn : tail (ce i) ≠ v := by rcases hend with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht] <;> assumption
          have hhn : head (ce i) ≠ v := by rcases hend with ⟨_, hh⟩ | ⟨_, hh⟩ <;> rw [hh] <;> assumption
          rw [incSign_eq_zero_of_ne htn hhn, zero_mul]
      rw [hsumA, hfA.2 v, hB0, add_zero, hC_val, add_neg_cancel]
    · have hA0 : (∑ e ∈ A, incSign tail head v e * f e) = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩
        have htn : tail e ≠ v := fun h => hv (h ▸ ht)
        have hhn : head e ≠ v := fun h => hv (h ▸ hh)
        rw [incSign_eq_zero_of_ne htn hhn, zero_mul]
      have hC_val : (∑ e ∈ C, incSign tail head v e * f e) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => outEnd tail head S (ce i) = v), x i := by
        rw [hsumC, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have ⟨hin, hout, hne, hend⟩ := cut_ends_spec (hce_mem i)
        by_cases hvo : outEnd tail head S (ce i) = v
        · rw [if_pos hvo, hf_C i]
          have hoth := incSign_other_end hne hend
          rw [hvo] at hoth
          rw [hoth]
          have hsq := incSign_self_sq hne hend
          linear_combination x i * hsq
        · rw [if_neg hvo]
          have hvi : inEnd tail head S (ce i) ≠ v := fun h => hv (h ▸ hin)
          have htn : tail (ce i) ≠ v := by rcases hend with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht] <;> assumption
          have hhn : head (ce i) ≠ v := by rcases hend with ⟨_, hh⟩ | ⟨_, hh⟩ <;> rw [hh] <;> assumption
          rw [incSign_eq_zero_of_ne htn hhn, zero_mul]
      rw [hA0, zero_add, hsumB, hfB.2 v, hC_val, Finset.sum_neg_distrib, neg_add_cancel]

private lemma min_nonempty {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    Nonempty V := by
  by_contra h
  have hV : IsEmpty V := not_nonempty_iff.mp h
  have hE : IsEmpty E := ⟨fun e => hV.false (tail e)⟩
  exact hno ⟨fun e => (hE.false e).elim, fun e => (hE.false e).elim, fun v => (hV.false v).elim⟩

private lemma min_loopless {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hdeg : ∀ v, deg tail head v ≤ 3)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ∀ e : E, tail e ≠ head e := by
  intro e₀ hloop
  let E' := { e : E // e ≠ e₀ }
  let tail' : E' → V := fun e => tail e.1
  let head' : E' → V := fun e => head e.1
  have hcardE' : Fintype.card E' < Fintype.card E := by
    have h1 := Fintype.card_subtype_compl (fun e : E => e = e₀)
    have h2 : Fintype.card { e : E // e = e₀ } = 1 := Fintype.card_subtype_eq e₀
    have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
    change Fintype.card { e : E // ¬ e = e₀ } < Fintype.card E
    omega
  have hbr' : Bridgeless tail' head' := by
    rw [bridgeless_iff_no_cut1] at hbr ⊢
    intro S hcard1
    have hbij : (cutEdges tail' head' S).card = (cutEdges tail head S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simpa [cutEdges, tail', head'] using he
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        have hne : e ≠ e₀ := by
          rintro rfl
          rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
          · exact hh (hloop ▸ ht)
          · exact ht (hloop.symm ▸ hh)
        exact ⟨⟨e, hne⟩, by simpa [cutEdges, tail', head'] using he, rfl⟩
    exact hbr S (hbij.symm.trans hcard1)
  have hdeg' : ∀ v : V, deg tail' head' v ≤ 3 := by
    intro v
    have h1 : (Finset.univ.filter (fun e : E' => head' e = v)).card ≤
        (Finset.univ.filter (fun e : E => head e = v)).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card (fun e he => by
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩)
    have h2 : (Finset.univ.filter (fun e : E' => tail' e = v)).card ≤
        (Finset.univ.filter (fun e : E => tail e = v)).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card (fun e he => by
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩)
    have hd := hdeg v
    unfold deg at hd ⊢
    omega
  obtain ⟨f', hf'⟩ := hmin V E' tail' head' (Or.inr ⟨rfl, hcardE'⟩) hbr' hdeg'
  rw [isNZFlow5_iff_incSign] at hf'
  let f : E → ZMod 5 := fun e => if h : e = e₀ then 1 else f' ⟨e, h⟩
  refine hno ⟨f, (isNZFlow5_iff_incSign tail head f).mpr ⟨?_, ?_⟩⟩
  · intro e; dsimp only [f]; split_ifs with h
    · decide
    · exact hf'.1 ⟨e, h⟩
  · intro v
    rw [← Finset.add_sum_erase Finset.univ (fun e => incSign tail head v e * f e) (Finset.mem_univ e₀)]
    have hinc0 : incSign tail head v e₀ = 0 := by simp [incSign, hloop]
    rw [hinc0, zero_mul, zero_add]
    have hsum : (∑ e ∈ Finset.univ.erase e₀, incSign tail head v e * f e) =
        ∑ e' : E', incSign tail' head' v e' * f' e' := by
      refine Finset.sum_bij (fun e he => (⟨e, (Finset.mem_erase.mp he).1⟩ : E')) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro e' _; exact ⟨e'.1, Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩, rfl⟩
      · intro e he; dsimp only [incSign, f, tail', head']; rw [dif_neg (Finset.mem_erase.mp he).1]
    rw [hsum, hf'.2 v]

private lemma two_cut_side_portFlow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hdeg : ∀ v, deg tail head v ≤ 3)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (T : Finset V) (hT_lt : T.card < Fintype.card V)
    (e₁ e₂ : E) (he12 : e₁ ≠ e₂) (hcut_eq : cutEdges tail head T = {e₁, e₂}) :
    ∃ fT : ↥(innerEdges tail head T) → ZMod 5,
      IsPortFlow (fun e : ↥(innerEdges tail head T) => tail e.1)
        (fun e : ↥(innerEdges tail head T) => head e.1)
        (fun i : Fin 2 => inEnd tail head T (![e₁, e₂] i)) ![1, -1] fT := by
  have he1_mem : e₁ ∈ cutEdges tail head T := hcut_eq ▸ Finset.mem_insert_self _ _
  have he2_mem : e₂ ∈ cutEdges tail head T :=
    hcut_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ⟨hin1, hout1, hne1, hend1⟩ := cut_ends_spec he1_mem
  have ⟨hin2, hout2, hne2, hend2⟩ := cut_ends_spec he2_mem
  let a₁ : V := inEnd tail head T e₁
  let a₂ : V := inEnd tail head T e₂
  let IT := innerEdges tail head T
  let tailT : Option ↥IT → ↥T := fun e => match e with
    | none => ⟨a₁, hin1⟩
    | some d => ⟨tail d.1, (Finset.mem_filter.mp d.2).2.1⟩
  let headT : Option ↥IT → ↥T := fun e => match e with
    | none => ⟨a₂, hin2⟩
    | some d => ⟨head d.1, (Finset.mem_filter.mp d.2).2.2⟩
  have hcardVT : Fintype.card ↥T < Fintype.card V := by
    rw [Fintype.card_coe]; exact hT_lt
  have hbrT : Bridgeless tailT headT := by
    rw [bridgeless_iff_no_cut1] at hbr ⊢
    intro S' hcard1
    let A : Finset V := S'.image Subtype.val
    have hAT : A ⊆ T := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hmemA : ∀ x : ↥T, x ∈ S' ↔ x.1 ∈ A := by
      intro x; simp only [A, Finset.mem_image]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy⟩
    let m : ℕ := ∑ d : ↥IT, if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0
    have hcard_T : (cutEdges tailT headT S').card =
        (if (a₁ ∈ A ∧ a₂ ∉ A) ∨ (a₂ ∈ A ∧ a₁ ∉ A) then 1 else 0) + m := by
      simp only [cutEdges, Finset.card_filter, Fintype.sum_option, tailT, headT, hmemA, m]
    have hdisjIT_C : Disjoint IT (cutEdges tail head T) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩ <;> tauto
    have hcutA : (cutEdges tail head A).card = m + (if a₁ ∈ A then 1 else 0) + (if a₂ ∈ A then 1 else 0) := by
      simp only [cutEdges, Finset.card_filter]
      have hsub : (∑ e : E, if (tail e ∈ A ∧ head e ∉ A) ∨ (head e ∈ A ∧ tail e ∉ A) then (1 : ℕ) else 0) =
          ∑ e ∈ IT ∪ cutEdges tail head T,
            if (tail e ∈ A ∧ head e ∉ A) ∨ (head e ∈ A ∧ tail e ∉ A) then 1 else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ _) (fun e _ hnot => ?_)).symm
        have hnt : tail e ∉ T := by
          intro ht; by_cases hh : head e ∈ T
          · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩))
          · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩))
        have hnh : head e ∉ T := fun hh =>
          hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh, hnt⟩⟩))
        have h1 : tail e ∉ A := fun h => hnt (hAT h)
        have h2 : head e ∉ A := fun h => hnh (hAT h)
        simp [h1, h2]
      rw [hsub, Finset.sum_union hdisjIT_C, hcut_eq, Finset.sum_pair he12, ← Finset.sum_coe_sort IT]
      have ho1 : outEnd tail head T e₁ ∉ A := fun h => hout1 (hAT h)
      have ho2 : outEnd tail head T e₂ ∉ A := fun h => hout2 (hAT h)
      have he1_val : (if (tail e₁ ∈ A ∧ head e₁ ∉ A) ∨ (head e₁ ∈ A ∧ tail e₁ ∉ A) then (1 : ℕ) else 0) =
          if a₁ ∈ A then 1 else 0 := by
        rcases hend1 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [a₁, ht, hh, ho1]
      have he2_val : (if (tail e₂ ∈ A ∧ head e₂ ∉ A) ∨ (head e₂ ∈ A ∧ tail e₂ ∉ A) then (1 : ℕ) else 0) =
          if a₂ ∈ A then 1 else 0 := by
        rcases hend2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [a₂, ht, hh, ho2]
      rw [he1_val, he2_val]; dsimp only [m]; omega
    have hcutU : (cutEdges tail head (A ∪ Tᶜ)).card =
        m + (if a₁ ∉ A then 1 else 0) + (if a₂ ∉ A then 1 else 0) := by
      simp only [cutEdges, Finset.card_filter]
      have hsub : (∑ e : E, if (tail e ∈ A ∪ Tᶜ ∧ head e ∉ A ∪ Tᶜ) ∨ (head e ∈ A ∪ Tᶜ ∧ tail e ∉ A ∪ Tᶜ) then (1 : ℕ) else 0) =
          ∑ e ∈ IT ∪ cutEdges tail head T,
            if (tail e ∈ A ∪ Tᶜ ∧ head e ∉ A ∪ Tᶜ) ∨ (head e ∈ A ∪ Tᶜ ∧ tail e ∉ A ∪ Tᶜ) then 1 else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ _) (fun e _ hnot => ?_)).symm
        have hnt : tail e ∉ T := by
          intro ht; by_cases hh : head e ∈ T
          · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩))
          · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩))
        have hnh : head e ∉ T := fun hh =>
          hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh, hnt⟩⟩))
        simp [hnt, hnh]
      rw [hsub, Finset.sum_union hdisjIT_C, hcut_eq, Finset.sum_pair he12, ← Finset.sum_coe_sort IT]
      have hIT_m : (∑ d : ↥IT, if (tail d.1 ∈ A ∪ Tᶜ ∧ head d.1 ∉ A ∪ Tᶜ) ∨
          (head d.1 ∈ A ∪ Tᶜ ∧ tail d.1 ∉ A ∪ Tᶜ) then (1 : ℕ) else 0) = m := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        have htT : tail d.1 ∈ T := (Finset.mem_filter.mp d.2).2.1
        have hhT : head d.1 ∈ T := (Finset.mem_filter.mp d.2).2.2
        simp [htT, hhT]
      have he1_val : (if (tail e₁ ∈ A ∪ Tᶜ ∧ head e₁ ∉ A ∪ Tᶜ) ∨ (head e₁ ∈ A ∪ Tᶜ ∧ tail e₁ ∉ A ∪ Tᶜ) then (1 : ℕ) else 0) =
          if a₁ ∉ A then 1 else 0 := by
        rcases hend1 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [a₁, ht, hh, hin1, hout1]
      have he2_val : (if (tail e₂ ∈ A ∪ Tᶜ ∧ head e₂ ∉ A ∪ Tᶜ) ∨ (head e₂ ∈ A ∪ Tᶜ ∧ tail e₂ ∉ A ∪ Tᶜ) then (1 : ℕ) else 0) =
          if a₂ ∉ A then 1 else 0 := by
        rcases hend2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [a₂, ht, hh, hin2, hout2]
      rw [hIT_m, he1_val, he2_val]; omega
    by_cases h1 : a₁ ∈ A <;> by_cases h2 : a₂ ∈ A
    · exact hbr (A ∪ Tᶜ) (by simp [h1, h2] at hcard_T hcutU ⊢; omega)
    · exact hbr A (by simp [h1, h2] at hcard_T hcutA ⊢; omega)
    · exact hbr A (by simp [h1, h2] at hcard_T hcutA ⊢; omega)
    · exact hbr A (by simp [h1, h2] at hcard_T hcutA ⊢; omega)
  have hdegT : ∀ x : ↥T, deg tailT headT x ≤ 3 := by
    intro x
    have hdeg_eq : deg tailT headT x = deg tail head x.1 := by
      have hsum_deg : ∀ {W F : Type} [Fintype F] [DecidableEq W] (t h : F → W) (z : W),
          deg t h z = ∑ e : F, ((if h e = z then 1 else 0) + (if t e = z then 1 else 0)) := by
        intro W F _ _ t h z; unfold deg; simp only [Finset.card_filter, Finset.sum_add_distrib]
      rw [hsum_deg, hsum_deg, Fintype.sum_option]
      have hsplit_univ : (∑ e : E, ((if head e = x.1 then (1 : ℕ) else 0) + (if tail e = x.1 then 1 else 0))) =
          (∑ e ∈ IT, ((if head e = x.1 then 1 else 0) + (if tail e = x.1 then 1 else 0))) +
          (∑ e ∈ cutEdges tail head T, ((if head e = x.1 then 1 else 0) + (if tail e = x.1 then 1 else 0))) := by
        have hdisj : Disjoint IT (cutEdges tail head T) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩ <;> tauto
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) (fun e _ hnot => ?_)).symm
        have hnt : tail e ∉ T := by
          intro ht
          by_cases hh : head e ∈ T
          · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩))
          · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩))
        have hnh : head e ∉ T := by
          intro hh
          exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh, hnt⟩⟩))
        have h1 : head e ≠ x.1 := fun h => hnh (h ▸ x.2)
        have h2 : tail e ≠ x.1 := fun h => hnt (h ▸ x.2)
        simp [h1, h2]
      rw [hsplit_univ, hcut_eq, Finset.sum_pair he12]
      have hIT_eq : (∑ d : ↥IT, ((if headT (some d) = x then (1 : ℕ) else 0) +
          (if tailT (some d) = x then 1 else 0))) =
          ∑ e ∈ IT, ((if head e = x.1 then 1 else 0) + (if tail e = x.1 then 1 else 0)) := by
        rw [← Finset.sum_coe_sort IT]; refine Finset.sum_congr rfl (fun d _ => by
          simp [tailT, headT, Subtype.ext_iff])
      rw [hIT_eq]
      have hnone_eq : ((if headT none = x then (1 : ℕ) else 0) + (if tailT none = x then 1 else 0)) =
          ((if head e₁ = x.1 then 1 else 0) + (if tail e₁ = x.1 then 1 else 0)) +
          ((if head e₂ = x.1 then 1 else 0) + (if tail e₂ = x.1 then 1 else 0)) := by
        have ho1 : outEnd tail head T e₁ ≠ x.1 := fun h => hout1 (h ▸ x.2)
        have ho2 : outEnd tail head T e₂ ≠ x.1 := fun h => hout2 (h ▸ x.2)
        simp only [tailT, headT, Subtype.ext_iff]
        rcases hend1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;>
          rcases hend2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
          simp [a₁, a₂, ht1, hh1, ht2, hh2, ho1, ho2] <;> omega
      omega
    rw [hdeg_eq]; exact hdeg x.1
  obtain ⟨f₀, hf₀⟩ := hmin ↥T (Option ↥IT) tailT headT (Or.inl hcardVT) hbrT hdegT
  have hc0 : f₀ none ≠ 0 := hf₀.1 none
  have hinv0 : zmod5Inv (f₀ none) ≠ 0 := zmod5Inv_ne_zero hc0
  have hf1 := isNZFlow5_smul hf₀ hinv0
  rw [isNZFlow5_iff_incSign] at hf1
  let fT : ↥IT → ZMod 5 := fun d => zmod5Inv (f₀ none) * f₀ (some d)
  refine ⟨fT, fun d => hf1.1 (some d), fun v => ?_⟩
  by_cases hv : v ∈ T
  · have hbal := hf1.2 ⟨v, hv⟩
    rw [Fintype.sum_option] at hbal
    have hnone_val : zmod5Inv (f₀ none) * f₀ none = 1 := zmod5Inv_mul hc0
    rw [hnone_val, mul_one] at hbal
    have hsum_IT : (∑ d : ↥IT, incSign (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1) v d * fT d) =
        ∑ d : ↥IT, incSign tailT headT ⟨v, hv⟩ (some d) * (zmod5Inv (f₀ none) * f₀ (some d)) := by
      refine Finset.sum_congr rfl (fun d _ => by simp [incSign, tailT, headT, fT, Subtype.ext_iff])
    rw [hsum_IT]
    have hport_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => inEnd tail head T (![e₁, e₂] i) = v),
        (![1, -1] : Fin 2 → ZMod 5) i) = -incSign tailT headT ⟨v, hv⟩ none := by
      rw [Finset.sum_filter, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, incSign, tailT, headT, Subtype.ext_iff]
      change (if a₁ = v then (1 : ZMod 5) else 0) + (if a₂ = v then -1 else 0) =
        -((if a₂ = v then (1 : ZMod 5) else 0) - (if a₁ = v then 1 else 0))
      by_cases h1 : a₁ = v <;> by_cases h2 : a₂ = v <;> simp [h1, h2]
    rw [hport_eq]
    linear_combination hbal
  · have hlhs : (∑ d : ↥IT, incSign (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1) v d * fT d) = 0 := by
      refine Finset.sum_eq_zero (fun d _ => ?_)
      have ht : tail d.1 ≠ v := fun h => hv (h ▸ (Finset.mem_filter.mp d.2).2.1)
      have hh : head d.1 ≠ v := fun h => hv (h ▸ (Finset.mem_filter.mp d.2).2.2)
      have h0 : incSign (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1) v d = 0 :=
        incSign_eq_zero_of_ne ht hh
      rw [h0, zero_mul]
    have hrhs : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => inEnd tail head T (![e₁, e₂] i) = v),
        (![1, -1] : Fin 2 → ZMod 5) i) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      exfalso
      have heq := (Finset.mem_filter.mp hi).2
      fin_cases i
      · exact hv (heq ▸ hin1)
      · exact hv (heq ▸ hin2)
    rw [hlhs, hrhs]

private lemma min_three_regular {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hloop : ∀ e, tail e ≠ head e)
    (hdeg : ∀ v, deg tail head v ≤ 3)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ∀ v : V, deg tail head v = 3 := by
  intro v
  have hd_le := hdeg v
  have hcut_v : (cutEdges tail head {v}).card = deg tail head v := (deg_eq_cut_singleton hloop v).symm
  by_cases hd0 : deg tail head v = 0
  · exfalso
    have hno_inc : ∀ e : E, tail e ≠ v ∧ head e ≠ v := by
      intro e
      have h0 : (Finset.univ.filter (fun d => head d = v)).card = 0 ∧
          (Finset.univ.filter (fun d => tail d = v)).card = 0 := by
        unfold deg at hd0; omega
      refine ⟨fun ht => ?_, fun hh => ?_⟩
      · have hpos : 0 < (Finset.univ.filter (fun d : E => tail d = v)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
        omega
      · have hpos : 0 < (Finset.univ.filter (fun d : E => head d = v)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
        omega
    let tail' : E → { x : V // x ≠ v } := fun e => ⟨tail e, (hno_inc e).1⟩
    let head' : E → { x : V // x ≠ v } := fun e => ⟨head e, (hno_inc e).2⟩
    have hcardV' : Fintype.card { x : V // x ≠ v } < Fintype.card V := by
      have h1 := Fintype.card_subtype_compl (fun x : V => x = v)
      have h2 : Fintype.card { x : V // x = v } = 1 := Fintype.card_subtype_eq v
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      change Fintype.card { x : V // ¬ x = v } < Fintype.card V
      omega
    have hbr' : Bridgeless tail' head' := by
      rw [bridgeless_iff_no_cut1] at hbr ⊢
      intro S'
      have hmemS : ∀ x : { x : V // x ≠ v }, x ∈ S' ↔ x.1 ∈ S'.image Subtype.val := by
        intro x; simp only [Finset.mem_image]
        exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy⟩
      have heq : cutEdges tail' head' S' = cutEdges tail head (S'.image Subtype.val) := by
        ext e
        simp only [cutEdges, tail', head', Finset.mem_filter, Finset.mem_univ, true_and, hmemS]
      rw [heq]; exact hbr _
    have hdeg' : ∀ x : { x : V // x ≠ v }, deg tail' head' x ≤ 3 := by
      intro x
      have heq : deg tail' head' x = deg tail head x.1 := by
        unfold deg
        congr 1 <;> congr 1 <;> ext e <;> simp [tail', head', Subtype.ext_iff]
      rw [heq]; exact hdeg x.1
    obtain ⟨f', hf'⟩ := hmin { x : V // x ≠ v } E tail' head' (Or.inl hcardV') hbr' hdeg'
    rw [isNZFlow5_iff_incSign] at hf'
    refine hno ⟨f', (isNZFlow5_iff_incSign tail head f').mpr ⟨hf'.1, fun u => ?_⟩⟩
    by_cases huv : u = v
    · subst huv
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [incSign_eq_zero_of_ne (hno_inc e).1 (hno_inc e).2, zero_mul]
    · have hsum : (∑ e : E, incSign tail head u e * f' e) =
          ∑ e : E, incSign tail' head' ⟨u, huv⟩ e * f' e := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        simp [incSign, tail', head', Subtype.mk.injEq]
      rw [hsum, hf'.2 ⟨u, huv⟩]
  · by_cases hd1 : deg tail head v = 1
    · exfalso
      rw [bridgeless_iff_no_cut1] at hbr
      exact hbr {v} (hcut_v.trans hd1)
    · by_cases hd2 : deg tail head v = 2
      · exfalso
        have hcard2 : (cutEdges tail head {v}).card = 2 := hcut_v.trans hd2
        obtain ⟨e₁, e₂, he12, hcut_eq⟩ := Finset.card_eq_two.mp hcard2
        let T : Finset V := ({v} : Finset V)ᶜ
        have hT_lt : T.card < Fintype.card V := by
          have := Finset.card_add_card_compl ({v} : Finset V)
          simp only [Finset.card_singleton] at this
          dsimp only [T]; omega
        have hcutT : cutEdges tail head T = {e₁, e₂} := by
          dsimp only [T]; rw [cutEdges_compl]; exact hcut_eq
        obtain ⟨fT, hfT⟩ := two_cut_side_portFlow hbr hdeg hmin T hT_lt e₁ e₂ he12 hcutT
        have hin_empty : innerEdges tail head {v} = ∅ := by
          ext e
          simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          intro ht hh; exact hloop e (ht.trans hh.symm)
        have hce_inj : Function.Injective (![e₁, e₂] : Fin 2 → E) := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
        have hce_eq : cutEdges tail head {v} = Finset.univ.image (![e₁, e₂] : Fin 2 → E) := by
          rw [hcut_eq]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact ⟨fun h => by rcases h with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩,
            fun ⟨i, hi⟩ => by fin_cases i <;> simp_all⟩
        have hfA : IsPortFlow (fun e : ↥(innerEdges tail head {v}) => tail e.1)
            (fun e : ↥(innerEdges tail head {v}) => head e.1)
            (fun i : Fin 2 => inEnd tail head {v} (![e₁, e₂] i)) ![-1, 1]
            (fun e => (Finset.notMem_empty e.1 (hin_empty ▸ e.2)).elim) := by
          refine ⟨fun e => (Finset.notMem_empty e.1 (hin_empty ▸ e.2)).elim, fun z => ?_⟩
          have hlhs : (∑ e : ↥(innerEdges tail head {v}),
              incSign (fun d : ↥(innerEdges tail head {v}) => tail d.1)
                (fun d : ↥(innerEdges tail head {v}) => head d.1) z e *
                (Finset.notMem_empty e.1 (hin_empty ▸ e.2)).elim) = 0 :=
            Finset.sum_eq_zero (fun e _ => (Finset.notMem_empty e.1 (hin_empty ▸ e.2)).elim)
          rw [hlhs, Finset.sum_filter, Fin.sum_univ_two]
          have h1 : inEnd tail head {v} e₁ = v :=
            Finset.mem_singleton.mp (cut_ends_spec (hcut_eq ▸ Finset.mem_insert_self _ _)).1
          have h2 : inEnd tail head {v} e₂ = v :=
            Finset.mem_singleton.mp (cut_ends_spec (hcut_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2]
          by_cases hvz : v = z <;> simp [hvz]
        have hfB : IsPortFlow (fun e : ↥(innerEdges tail head ({v} : Finset V)ᶜ) => tail e.1)
            (fun e : ↥(innerEdges tail head ({v} : Finset V)ᶜ) => head e.1)
            (fun i : Fin 2 => outEnd tail head {v} (![e₁, e₂] i))
            (fun i => -(![-1, 1] : Fin 2 → ZMod 5) i) fT := by
          refine ⟨hfT.1, fun z => ?_⟩
          have h2 := hfT.2 z
          change (∑ e : ↥(innerEdges tail head ({v} : Finset V)ᶜ), _) = _ at h2
          rw [h2]
          refine Finset.sum_congr ?_ (fun i _ => by fin_cases i <;> decide)
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have him : (![e₁, e₂] i) ∈ cutEdges tail head {v} := by fin_cases i <;> rw [hcut_eq] <;> simp
          exact iff_of_eq (congrArg (· = z) (inEnd_compl him))
        exact hno (glue_cut_portFlows {v} ![e₁, e₂] hce_inj hce_eq ![-1, 1]
          (fun i => by fin_cases i <;> decide) _ hfA fT hfB)
      · omega


private lemma flowCount_neg {V E : Type} [Fintype E] [DecidableEq V] {k : ℕ}
    (tail head : E → V) (port : Fin k → V) (x : Fin k → ZMod 5) :
    flowCount tail head port (fun i => -x i) = flowCount tail head port x := by
  dsimp only [flowCount]
  congr 1
  refine Finset.card_bij (fun f _ => fun e => -f e) ?_ ?_ ?_
  · intro f hf
    have hpf := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => neg_ne_zero.mpr (hpf.1 e), fun v => ?_⟩
    have h1 : (∑ e : E, incSign tail head v e * (-f e)) = -(∑ e : E, incSign tail head v e * f e) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun e _ => by ring)
    rw [h1, hpf.2 v, Finset.sum_neg_distrib, neg_neg]
  · intro f₁ _ f₂ _ h; ext e
    have := congrFun h e
    exact neg_inj.mp this
  · intro f hf
    have hpf := (Finset.mem_filter.mp hf).2
    refine ⟨fun e => -f e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun e => neg_ne_zero.mpr (hpf.1 e), fun v => ?_⟩, by ext e; simp⟩
    have h1 : (∑ e : E, incSign tail head v e * (-f e)) = -(∑ e : E, incSign tail head v e * f e) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun e _ => by ring)
    rw [h1, hpf.2 v, Finset.sum_neg_distrib]

private lemma min_no_two_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ∀ S : Finset V, (cutEdges tail head S).card ≠ 2 := by
  intro S hcard2
  have hdeg : ∀ v, deg tail head v ≤ 3 := fun v => (hreg v).le
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt
    have hcases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
      have hce : cutEdges tail head S = ∅ := by ext e; simp [cutEdges, hSe]
      rw [hce, Finset.card_empty] at hcard2; omega
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have := deg_eq_cut_singleton hloop v
      rw [hreg v, hcard2] at this; omega
  have hSc_ge2 : 2 ≤ Sᶜ.card := by
    have hcard2' : (cutEdges tail head Sᶜ).card = 2 := by rw [cutEdges_compl]; exact hcard2
    by_contra hlt
    have hcases : Sᶜ.card = 0 ∨ Sᶜ.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hSe : Sᶜ = ∅ := Finset.card_eq_zero.mp h0
      have hce : cutEdges tail head Sᶜ = ∅ := by ext e; simp [cutEdges, hSe]
      rw [hce, Finset.card_empty] at hcard2'; omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      rw [hv] at hcard2'
      have := deg_eq_cut_singleton hloop v
      rw [hreg v, hcard2'] at this; omega
  have hS_lt : S.card < Fintype.card V := by
    have := Finset.card_add_card_compl S; omega
  have hSc_lt : Sᶜ.card < Fintype.card V := by
    have := Finset.card_add_card_compl S; omega
  obtain ⟨e₁, e₂, he12, hcut_eq⟩ := Finset.card_eq_two.mp hcard2
  obtain ⟨fA, hfA⟩ := two_cut_side_portFlow hbr hdeg hmin S hS_lt e₁ e₂ he12 hcut_eq
  obtain ⟨fB0, hfB0⟩ := two_cut_side_portFlow hbr hdeg hmin Sᶜ hSc_lt e₁ e₂ he12
    (by rw [cutEdges_compl]; exact hcut_eq)
  have hfB_neg : IsPortFlow (fun e : ↥(innerEdges tail head Sᶜ) => tail e.1)
      (fun e : ↥(innerEdges tail head Sᶜ) => head e.1)
      (fun i : Fin 2 => outEnd tail head S (![e₁, e₂] i)) (fun i => -(![1, -1] : Fin 2 → ZMod 5) i)
      (fun e => -fB0 e) := by
    refine ⟨fun e => neg_ne_zero.mpr (hfB0.1 e), fun v => ?_⟩
    have h1 : (∑ e : ↥(innerEdges tail head Sᶜ), incSign (fun d : ↥(innerEdges tail head Sᶜ) => tail d.1)
        (fun d : ↥(innerEdges tail head Sᶜ) => head d.1) v e * (-fB0 e)) =
        -(∑ e : ↥(innerEdges tail head Sᶜ), incSign (fun d : ↥(innerEdges tail head Sᶜ) => tail d.1)
          (fun d : ↥(innerEdges tail head Sᶜ) => head d.1) v e * fB0 e) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun e _ => by ring)
    rw [h1, hfB0.2 v, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr (by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have him : (![e₁, e₂] i) ∈ cutEdges tail head S := by
        fin_cases i <;> rw [hcut_eq] <;> simp
      rw [inEnd_compl him]) (fun _ _ => rfl)
  have hce_inj : Function.Injective (![e₁, e₂] : Fin 2 → E) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hce_eq : cutEdges tail head S = Finset.univ.image (![e₁, e₂] : Fin 2 → E) := by
    rw [hcut_eq]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun h => by rcases h with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩,
      fun ⟨i, hi⟩ => by fin_cases i <;> simp_all⟩
  exact hno (glue_cut_portFlows S ![e₁, e₂] hce_inj hce_eq ![1, -1]
    (fun i => by fin_cases i <;> decide) fA hfA (fun e => -fB0 e) hfB_neg)

private lemma min_simple {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3) (hno2 : ∀ S : Finset V, (cutEdges tail head S).card ≠ 2)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂ := by
  intro e₁ e₂ hpar
  by_contra he12
  set u := tail e₁
  set v := head e₁
  have huv : u ≠ v := hloop e₁
  let S : Finset V := {u, v}
  have hsum := sum_deg_eq_two_inner_add_cut tail head S
  rw [Finset.sum_pair huv, hreg u, hreg v] at hsum
  have he1_in : e₁ ∈ innerEdges tail head S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have he2_in : e₂ ∈ innerEdges tail head S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨by rw [← ht]; exact Finset.mem_insert_self _ _,
        by rw [← hh]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact ⟨by rw [← hh]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        by rw [← ht]; exact Finset.mem_insert_self _ _⟩
  have hge2 : 2 ≤ (innerEdges tail head S).card := by
    have hsub : ({e₁, e₂} : Finset E) ⊆ innerEdges tail head S :=
      Finset.insert_subset_iff.mpr ⟨he1_in, Finset.singleton_subset_iff.mpr he2_in⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair he12] at this
    exact this
  have hne2 := hno2 S
  have hcut0 : (cutEdges tail head S).card = 0 := by omega
  have hin3 : (innerEdges tail head S).card = 3 := by omega
  have hcut_empty : cutEdges tail head S = ∅ := Finset.card_eq_zero.mp hcut0
  obtain ⟨d₁, d₂, d₃, hd12, hd13, hd23, hin_eq⟩ := Finset.card_eq_three.mp hin3
  -- Every edge in `innerEdges S` connects `u` and `v` (since loopless).
  have hdin_uv : ∀ e ∈ innerEdges tail head S, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht hh
    rcases ht with ht | ht <;> rcases hh with hh | hh
    · exact (hloop e (ht.trans hh.symm)).elim
    · exact Or.inl ⟨ht, hh⟩
    · exact Or.inr ⟨ht, hh⟩
    · exact (hloop e (ht.trans hh.symm)).elim
  -- Build `G' = G \ S` on `V' = ↥Sᶜ`, `E' = ↥(innerEdges Sᶜ)`.
  let V' := ↥Sᶜ
  let E' := ↥(innerEdges tail head Sᶜ)
  let tail' : E' → V' := fun e => ⟨tail e.1, (Finset.mem_filter.mp e.2).2.1⟩
  let head' : E' → V' := fun e => ⟨head e.1, (Finset.mem_filter.mp e.2).2.2⟩
  have hcardV' : Fintype.card V' < Fintype.card V := by
    rw [Fintype.card_coe]
    have h1 := Finset.card_add_card_compl S
    have h2 : S.card = 2 := Finset.card_pair huv
    omega
  have hbr' : Bridgeless tail' head' := by
    rw [bridgeless_iff_no_cut1] at hbr ⊢
    intro A' hcard1
    let A : Finset V := A'.image Subtype.val
    have hASc : A ⊆ Sᶜ := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hmemA : ∀ x : V', x ∈ A' ↔ x.1 ∈ A := by
      intro x; simp only [A, Finset.mem_image]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy⟩
    have hbij : (cutEdges tail' head' A').card = (cutEdges tail head A).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simpa [cutEdges, tail', head', hmemA] using he
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        have he_Sc : e ∈ innerEdges tail head Sᶜ := by
          have hnC : e ∉ cutEdges tail head S := by rw [hcut_empty]; exact Finset.notMem_empty e
          have hA_notS : ∀ z ∈ A, z ∉ S := fun z hz => Finset.mem_compl.mp (hASc hz)
          rcases (Finset.mem_filter.mp he).2 with ⟨ht, _⟩ | ⟨hh, _⟩
          · have htnS : tail e ∉ S := hA_notS _ ht
            have hhnS : head e ∉ S := fun hhS => hnC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hhS, htnS⟩⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr htnS, Finset.mem_compl.mpr hhnS⟩
          · have hhnS : head e ∉ S := hA_notS _ hh
            have htnS : tail e ∉ S := fun htS => hnC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨htS, hhnS⟩⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr htnS, Finset.mem_compl.mpr hhnS⟩
        exact ⟨⟨e, he_Sc⟩, by simpa [cutEdges, tail', head', hmemA] using he, rfl⟩
    exact hbr A (hbij.symm.trans hcard1)
  have hdeg' : ∀ x : V', deg tail' head' x ≤ 3 := by
    intro x
    have h1 : (Finset.univ.filter (fun e : E' => head' e = x)).card ≤
        (Finset.univ.filter (fun e : E => head e = x.1)).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card (fun e he => by
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp he').2⟩)
    have h2 : (Finset.univ.filter (fun e : E' => tail' e = x)).card ≤
        (Finset.univ.filter (fun e : E => tail e = x.1)).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card (fun e he => by
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp he').2⟩)
    have hd := hreg x.1; unfold deg at hd ⊢; omega
  obtain ⟨f', hf'⟩ := hmin V' E' tail' head' (Or.inl hcardV') hbr' hdeg'
  rw [isNZFlow5_iff_incSign] at hf'
  let f : E → ZMod 5 := fun e =>
    if h : e ∈ innerEdges tail head Sᶜ then f' ⟨e, h⟩
    else if e = d₁ then incSign tail head u d₁ * 1
    else if e = d₂ then incSign tail head u d₂ * 1
    else incSign tail head u d₃ * 3
  have hd1_in : d₁ ∈ innerEdges tail head S := hin_eq ▸ Finset.mem_insert_self _ _
  have hd2_in : d₂ ∈ innerEdges tail head S := hin_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hd3_in : d₃ ∈ innerEdges tail head S :=
    hin_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hdisj : Disjoint (innerEdges tail head S) (innerEdges tail head Sᶜ) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
  have hunion : innerEdges tail head S ∪ innerEdges tail head Sᶜ = Finset.univ := by
    ext e
    simp only [Finset.mem_union, innerEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, iff_true]
    by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S
    · exact Or.inl ⟨ht, hh⟩
    · exfalso; have : e ∈ cutEdges tail head S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩
      rw [hcut_empty] at this; exact Finset.notMem_empty e this
    · exfalso; have : e ∈ cutEdges tail head S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh, ht⟩⟩
      rw [hcut_empty] at this; exact Finset.notMem_empty e this
    · exact Or.inr ⟨ht, hh⟩
  refine hno ⟨f, (isNZFlow5_iff_incSign tail head f).mpr ⟨?_, ?_⟩⟩
  · intro e; dsimp only [f]
    split_ifs with hSc h1 h2
    · exact hf'.1 ⟨e, hSc⟩
    · exact zmod5_mul_ne_zero (incSign_ne_zero_of_end (hloop d₁) (hdin_uv d₁ hd1_in)) (by decide)
    · exact zmod5_mul_ne_zero (incSign_ne_zero_of_end (hloop d₂) (hdin_uv d₂ hd2_in)) (by decide)
    · exact zmod5_mul_ne_zero (incSign_ne_zero_of_end (hloop d₃) (hdin_uv d₃ hd3_in)) (by decide)
  · intro z
    rw [← hunion, Finset.sum_union hdisj]
    have hfd1 : f d₁ = incSign tail head u d₁ * 1 := by
      dsimp only [f]; rw [dif_neg (Finset.disjoint_left.mp hdisj hd1_in), if_pos rfl]
    have hfd2 : f d₂ = incSign tail head u d₂ * 1 := by
      dsimp only [f]; rw [dif_neg (Finset.disjoint_left.mp hdisj hd2_in), if_neg hd12.symm, if_pos rfl]
    have hfd3 : f d₃ = incSign tail head u d₃ * 3 := by
      dsimp only [f]; rw [dif_neg (Finset.disjoint_left.mp hdisj hd3_in), if_neg hd13.symm, if_neg hd23.symm]
    by_cases hz : z ∈ S
    · have hSc0 : (∑ e ∈ innerEdges tail head Sᶜ, incSign tail head z e * f e) = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        have ht : tail e ≠ z := fun h => (Finset.mem_compl.mp (Finset.mem_filter.mp he).2.1) (h ▸ hz)
        have hh : head e ≠ z := fun h => (Finset.mem_compl.mp (Finset.mem_filter.mp he).2.2) (h ▸ hz)
        rw [incSign_eq_zero_of_ne ht hh, zero_mul]
      rw [hSc0, add_zero, hin_eq, Finset.sum_insert (by simp [hd12, hd13]), Finset.sum_pair hd23,
        hfd1, hfd2, hfd3]
      have hs1 := incSign_self_sq (hloop d₁) (hdin_uv d₁ hd1_in)
      have hs2 := incSign_self_sq (hloop d₂) (hdin_uv d₂ hd2_in)
      have hs3 := incSign_self_sq (hloop d₃) (hdin_uv d₃ hd3_in)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · have h135 : (1 : ZMod 5) + 1 + 3 = 0 := by decide
        linear_combination hs1 + hs2 + 3 * hs3 + h135
      · have ho1 := incSign_other_end (hloop d₁) (hdin_uv d₁ hd1_in)
        have ho2 := incSign_other_end (hloop d₂) (hdin_uv d₂ hd2_in)
        have ho3 := incSign_other_end (hloop d₃) (hdin_uv d₃ hd3_in)
        rw [ho1, ho2, ho3]
        have h135 : (1 : ZMod 5) + 1 + 3 = 0 := by decide
        linear_combination -hs1 - hs2 - 3 * hs3 - h135
    · have hS0 : (∑ e ∈ innerEdges tail head S, incSign tail head z e * f e) = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        have ht : tail e ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp he).2.1)
        have hh : head e ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp he).2.2)
        rw [incSign_eq_zero_of_ne ht hh, zero_mul]
      rw [hS0, zero_add, ← Finset.sum_coe_sort (innerEdges tail head Sᶜ)]
      have hsum' : (∑ e : E', incSign tail head z e.1 * f e.1) =
          ∑ e : E', incSign tail' head' ⟨z, Finset.mem_compl.mpr hz⟩ e * f' e := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hfe : f e.1 = f' e := by dsimp only [f]; rw [dif_pos e.2]
        rw [hfe]
        congr 1
        dsimp only [incSign, tail', head']
        have h1 : (⟨head e.1, (Finset.mem_filter.mp e.2).2.2⟩ : ↥Sᶜ) = ⟨z, Finset.mem_compl.mpr hz⟩ ↔ head e.1 = z :=
          iff_of_eq (Subtype.mk.injEq _ _ _ _)
        have h2 : (⟨tail e.1, (Finset.mem_filter.mp e.2).2.1⟩ : ↥Sᶜ) = ⟨z, Finset.mem_compl.mpr hz⟩ ↔ tail e.1 = z :=
          iff_of_eq (Subtype.mk.injEq _ _ _ _)
        simp only [h1, h2]
      rw [hsum', hf'.2 ⟨z, Finset.mem_compl.mpr hz⟩]

private lemma three_cut_side_portFlow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hdeg : ∀ v, deg tail head v ≤ 3)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (T : Finset V) (hTc_ge2 : 2 ≤ Tᶜ.card)
    (ce : Fin 3 → E) (hce_inj : Function.Injective ce)
    (hce_eq : cutEdges tail head T = Finset.univ.image ce)
    (y : Fin 3 → ZMod 5) (hy_nz : ∀ i, y i ≠ 0) (hy_sum : y 0 + y 1 + y 2 = 0) :
    ∃ fT : ↥(innerEdges tail head T) → ZMod 5,
      IsPortFlow (fun e : ↥(innerEdges tail head T) => tail e.1)
        (fun e : ↥(innerEdges tail head T) => head e.1)
        (fun i : Fin 3 => inEnd tail head T (ce i)) y fT := by
  have hce_mem : ∀ i : Fin 3, ce i ∈ cutEdges tail head T :=
    fun i => hce_eq ▸ Finset.mem_image_of_mem ce (Finset.mem_univ i)
  let IT := innerEdges tail head T
  let tailT : Sum (Fin 3) ↥IT → Option ↥T := fun e => match e with
    | Sum.inl _ => none
    | Sum.inr d => some ⟨tail d.1, (Finset.mem_filter.mp d.2).2.1⟩
  let headT : Sum (Fin 3) ↥IT → Option ↥T := fun e => match e with
    | Sum.inl i => some ⟨inEnd tail head T (ce i), (cut_ends_spec (hce_mem i)).1⟩
    | Sum.inr d => some ⟨head d.1, (Finset.mem_filter.mp d.2).2.2⟩
  have hcardVT : Fintype.card (Option ↥T) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]
    have := Finset.card_add_card_compl T
    omega
  have hbrT : Bridgeless tailT headT := by
    rw [bridgeless_iff_no_cut1] at hbr ⊢
    intro U hcard1
    have hno_none : ∀ W : Finset (Option ↥T), (none : Option ↥T) ∉ W → (cutEdges tailT headT W).card ≠ 1 := by
      intro W hnoneW hW1
      let A : Finset V := T.filter (fun v => ∃ h : v ∈ T, (some ⟨v, h⟩ : Option ↥T) ∈ W)
      have hAT : A ⊆ T := Finset.filter_subset _ _
      have hmemA : ∀ x : ↥T, (some x : Option ↥T) ∈ W ↔ x.1 ∈ A := by
        intro x; simp only [A, Finset.mem_filter]
        exact ⟨fun h => ⟨x.2, x.2, h⟩, fun ⟨_, _, h⟩ => h⟩
      have hcard_eq : (cutEdges tailT headT W).card = (cutEdges tail head A).card := by
        have hdisj : Disjoint IT (cutEdges tail head T) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩ <;> tauto
        simp only [cutEdges, Finset.card_filter, Fintype.sum_sum_type, tailT, headT, hmemA, hnoneW,
          false_and, and_true, false_or]
        have hsub : (∑ e : E, if (tail e ∈ A ∧ head e ∉ A) ∨ (head e ∈ A ∧ tail e ∉ A) then (1 : ℕ) else 0) =
            ∑ e ∈ IT ∪ cutEdges tail head T,
              if (tail e ∈ A ∧ head e ∉ A) ∨ (head e ∈ A ∧ tail e ∉ A) then 1 else 0 := by
          refine (Finset.sum_subset (Finset.subset_univ _) (fun e _ hnot => ?_)).symm
          have hnt : tail e ∉ T := by
            intro ht; by_cases hh : head e ∈ T
            · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩))
            · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩))
          have hnh : head e ∉ T := fun hh =>
            hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh, hnt⟩⟩))
          simp [show tail e ∉ A from fun h => hnt (hAT h), show head e ∉ A from fun h => hnh (hAT h)]
        rw [hsub, Finset.sum_union hdisj, hce_eq, Finset.sum_image (fun i _ j _ h => hce_inj h),
          ← Finset.sum_coe_sort IT, add_comm]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hspec := cut_ends_spec (hce_mem i)
        have hoA : outEnd tail head T (ce i) ∉ A := fun h => hspec.2.1 (hAT h)
        rcases hspec.2.2.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hoA]
      exact hbr A (hcard_eq.symm.trans hW1)
    by_cases hnone : (none : Option ↥T) ∈ U
    · exact hno_none Uᶜ (by simp [hnone]) (by rw [cutEdges_compl]; exact hcard1)
    · exact hno_none U hnone hcard1
  have hdegT : ∀ x : Option ↥T, deg tailT headT x ≤ 3 := by
    intro x
    have hsum_deg : ∀ {W F : Type} [Fintype F] [DecidableEq W] (t h : F → W) (z : W),
        deg t h z = ∑ e : F, ((if h e = z then 1 else 0) + (if t e = z then 1 else 0)) := by
      intro W F _ _ t h z; unfold deg; simp only [Finset.card_filter, Finset.sum_add_distrib]
    rw [hsum_deg, Fintype.sum_sum_type]
    cases x with
    | none =>
      have h1 : (∑ i : Fin 3, ((if headT (Sum.inl i) = none then (1 : ℕ) else 0) +
          (if tailT (Sum.inl i) = none then 1 else 0))) = 3 := by
        simp [tailT, headT]
      have h2 : (∑ d : ↥IT, ((if headT (Sum.inr d) = none then (1 : ℕ) else 0) +
          (if tailT (Sum.inr d) = none then 1 else 0))) = 0 := by
        simp [tailT, headT]
      omega
    | some v =>
      have heq : (∑ i : Fin 3, ((if headT (Sum.inl i) = some v then (1 : ℕ) else 0) +
            (if tailT (Sum.inl i) = some v then 1 else 0))) +
          (∑ d : ↥IT, ((if headT (Sum.inr d) = some v then 1 else 0) +
            (if tailT (Sum.inr d) = some v then 1 else 0))) = deg tail head v.1 := by
        rw [hsum_deg]
        have hsplit : (∑ e : E, ((if head e = v.1 then (1 : ℕ) else 0) + (if tail e = v.1 then 1 else 0))) =
            (∑ e ∈ IT, ((if head e = v.1 then 1 else 0) + (if tail e = v.1 then 1 else 0))) +
            (∑ e ∈ cutEdges tail head T, ((if head e = v.1 then 1 else 0) + (if tail e = v.1 then 1 else 0))) := by
          have hdisj : Disjoint IT (cutEdges tail head T) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
            rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩ <;> tauto
          rw [← Finset.sum_union hdisj]
          refine (Finset.sum_subset (Finset.subset_univ _) (fun e _ hnot => ?_)).symm
          have hnt : tail e ∉ T := by
            intro ht
            by_cases hh : head e ∈ T
            · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩))
            · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩))
          have hnh : head e ∉ T := fun hh =>
            hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh, hnt⟩⟩))
          simp [show head e ≠ v.1 from fun h => hnh (h ▸ v.2), show tail e ≠ v.1 from fun h => hnt (h ▸ v.2)]
        rw [hsplit, hce_eq, Finset.sum_image (fun i _ j _ hij => hce_inj hij), ← Finset.sum_coe_sort IT]
        have hcut_sum : (∑ i : Fin 3, ((if headT (Sum.inl i) = some v then (1 : ℕ) else 0) +
              (if tailT (Sum.inl i) = some v then 1 else 0))) =
            ∑ i : Fin 3, ((if head (ce i) = v.1 then 1 else 0) + (if tail (ce i) = v.1 then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hspec := cut_ends_spec (hce_mem i)
          have ho : outEnd tail head T (ce i) ≠ v.1 := fun h => hspec.2.1 (h ▸ v.2)
          simp only [tailT, headT, Option.some.injEq, Subtype.ext_iff, reduceCtorEq, ite_false, add_zero]
          rcases hspec.2.2.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, ho]
        have hIT_sum : (∑ d : ↥IT, ((if headT (Sum.inr d) = some v then (1 : ℕ) else 0) +
              (if tailT (Sum.inr d) = some v then 1 else 0))) =
            ∑ d : ↥IT, ((if head d.1 = v.1 then 1 else 0) + (if tail d.1 = v.1 then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun d _ => by simp [tailT, headT, Option.some.injEq, Subtype.ext_iff])
        rw [hcut_sum, hIT_sum, add_comm]
      rw [heq]; exact hdeg v.1
  obtain ⟨f₀, hf₀⟩ := hmin (Option ↥T) (Sum (Fin 3) ↥IT) tailT headT (Or.inl hcardVT) hbrT hdegT
  rw [isNZFlow5_iff_incSign] at hf₀
  let x : Fin 3 → ZMod 5 := fun i => -f₀ (Sum.inl i)
  have hx_nz : ∀ i : Fin 3, x i ≠ 0 := fun i => neg_ne_zero.mpr (hf₀.1 (Sum.inl i))
  have hx_sum : x 0 + x 1 + x 2 = 0 := by
    have hnone := hf₀.2 none
    rw [Fintype.sum_sum_type] at hnone
    have h2 : (∑ d : ↥IT, incSign tailT headT none (Sum.inr d) * f₀ (Sum.inr d)) = 0 := by
      refine Finset.sum_eq_zero (fun d _ => by simp [incSign, tailT, headT])
    have h1 : (∑ i : Fin 3, incSign tailT headT none (Sum.inl i) * f₀ (Sum.inl i)) =
        x 0 + x 1 + x 2 := by
      rw [Fin.sum_univ_three]
      simp [incSign, tailT, headT, x]
    rw [h1, h2, add_zero] at hnone
    exact hnone
  have hpf_x : IsPortFlow (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1)
      (fun i : Fin 3 => inEnd tail head T (ce i)) x (fun d => f₀ (Sum.inr d)) := by
    refine ⟨fun d => hf₀.1 (Sum.inr d), fun v => ?_⟩
    by_cases hv : v ∈ T
    · have hv_bal := hf₀.2 (some ⟨v, hv⟩)
      rw [Fintype.sum_sum_type] at hv_bal
      have h1 : (∑ d : ↥IT, incSign (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1) v d * f₀ (Sum.inr d)) =
          ∑ d : ↥IT, incSign tailT headT (some ⟨v, hv⟩) (Sum.inr d) * f₀ (Sum.inr d) := by
        refine Finset.sum_congr rfl (fun d _ => by
          simp [incSign, tailT, headT, Option.some.injEq, Subtype.mk.injEq])
      have h2 : (∑ i : Fin 3, incSign tailT headT (some ⟨v, hv⟩) (Sum.inl i) * f₀ (Sum.inl i)) =
          -(∑ i ∈ Finset.univ.filter (fun i : Fin 3 => inEnd tail head T (ce i) = v), x i) := by
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hne_none : (none : Option ↥T) ≠ some ⟨v, hv⟩ := fun h => by cases h
        simp only [incSign, tailT, headT, Option.some.injEq, Subtype.mk.injEq, hne_none, ite_false,
          sub_zero, x]
        by_cases hi : inEnd tail head T (ce i) = v <;> simp [hi]
      rw [h1]; linear_combination hv_bal - h2
    · have hlhs : (∑ d : ↥IT, incSign (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1) v d * f₀ (Sum.inr d)) = 0 := by
        refine Finset.sum_eq_zero (fun d _ => ?_)
        have ht : tail d.1 ≠ v := fun h => hv (h ▸ (Finset.mem_filter.mp d.2).2.1)
        have hh : head d.1 ≠ v := fun h => hv (h ▸ (Finset.mem_filter.mp d.2).2.2)
        have h0 : incSign (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1) v d = 0 :=
          incSign_eq_zero_of_ne ht hh
        rw [h0, zero_mul]
      have hrhs : (∑ i ∈ Finset.univ.filter (fun i : Fin 3 => inEnd tail head T (ce i) = v), x i) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => (hv ((Finset.mem_filter.mp hi).2 ▸ (cut_ends_spec (hce_mem i)).1)).elim)
      rw [hlhs, hrhs]
  have hpos_x : 0 < flowCount (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1)
      (fun i : Fin 3 => inEnd tail head T (ce i)) x :=
    (flowCount_pos_iff _ _ _ _).mpr ⟨_, hpf_x⟩
  have heq_y := flowCount_3_indep (fun e : ↥IT => tail e.1) (fun e : ↥IT => head e.1)
      (fun i : Fin 3 => inEnd tail head T (ce i)) x y ⟨hx_nz, hx_sum⟩ ⟨hy_nz, hy_sum⟩
  exact (flowCount_pos_iff _ _ _ _).mp (heq_y ▸ hpos_x)

private lemma min_no_nontrivial_three_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hdeg : ∀ v, deg tail head v ≤ 3)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges tail head S).card ≠ 3 := by
  intro S hS2 hSc2 hcard3
  obtain ⟨e₀, e₁, e₂, h01, h02, h12, hcut_eq⟩ := Finset.card_eq_three.mp hcard3
  let ce : Fin 3 → E := ![e₀, e₁, e₂]
  have hce_inj : Function.Injective ce := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ce]
  have hce_eq : cutEdges tail head S = Finset.univ.image ce := by
    rw [hcut_eq]; ext e
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, ce]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  have hce_eq_c : cutEdges tail head Sᶜ = Finset.univ.image ce := by
    rw [cutEdges_compl]; exact hce_eq
  let y : Fin 3 → ZMod 5 := ![1, 1, 3]
  have hy_nz : ∀ i, y i ≠ 0 := fun i => by fin_cases i <;> decide
  have hy_sum : y 0 + y 1 + y 2 = 0 := by decide
  obtain ⟨fA, hfA⟩ := three_cut_side_portFlow hbr hdeg hmin S hSc2 ce hce_inj hce_eq y hy_nz hy_sum
  obtain ⟨fB, hfB⟩ := three_cut_side_portFlow hbr hdeg hmin Sᶜ (by rw [compl_compl]; exact hS2)
    ce hce_inj hce_eq_c (fun i => -y i) (fun i => neg_ne_zero.mpr (hy_nz i)) (by decide)
  have hfB' : IsPortFlow (fun e : ↥(innerEdges tail head Sᶜ) => tail e.1)
      (fun e : ↥(innerEdges tail head Sᶜ) => head e.1)
      (fun i : Fin 3 => outEnd tail head S (ce i)) (fun i => -y i) fB := by
    refine ⟨hfB.1, fun v => ?_⟩
    rw [hfB.2 v]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inEnd_compl (hce_eq ▸ Finset.mem_image_of_mem ce (Finset.mem_univ i))]
  exact hno (glue_cut_portFlows S ce hce_inj hce_eq y hy_nz fA hfA fB hfB')


/-! ### Section 6: Short-cycle elimination (`K_4` and girth `≥ 8`) -/

private def Adj {V E : Type} (tail head : E → V) (u v : V) : Prop :=
  ∃ e : E, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)

private lemma adj_symm {V E : Type} {tail head : E → V} {u v : V}
    (h : Adj tail head u v) : Adj tail head v u := by
  rcases h with ⟨e, h1 | h2⟩
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

private def nextMod {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

private def prevMod {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩

private lemma nextMod_prevMod {k : ℕ} (hk : 0 < k) (i : Fin k) :
    nextMod hk (prevMod hk i) = i := by
  ext
  simp only [nextMod, prevMod]
  have hi : i.val < k := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add]
    have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self]
  · have h1 : (i.val + k - 1) % k = i.val - 1 := by
      have : i.val + k - 1 = (i.val - 1) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma nat_mod_add_one_eq {k : ℕ} (a : ℕ) (ha : a < k) :
    (a + 1) % k = if a + 1 = k then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma nat_mod_sub_one_eq {k : ℕ} (a : ℕ) (ha : a < k) :
    (a + k - 1) % k = if a = 0 then k - 1 else a - 1 := by
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · have h1 : a + k - 1 = (a - 1) + k := by omega
    rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

private lemma nat_mod_diff_eq {k : ℕ} (a b : ℕ) (ha : a < k) (hb : b < k) :
    (b + k - a) % k = if a ≤ b then b - a else b + k - a := by
  split_ifs with h
  · have h1 : b + k - a = (b - a) + k := by omega
    rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

private lemma nat_mod_add_eq {k : ℕ} (a r : ℕ) (ha : a < k) (hr : r < k) :
    (a + r) % k = if a + r < k then a + r else a + r - k := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : a + r = (a + r - k) + k := by omega
    conv_lhs => rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma prevMod_nextMod {k : ℕ} (hk : 0 < k) (i : Fin k) :
    prevMod hk (nextMod hk i) = i := by
  ext
  simp only [nextMod, prevMod]
  have hi : i.val < k := i.isLt
  rw [nat_mod_add_one_eq i.val hi]
  split_ifs with hlast
  · rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : i.val + 1 + k - 1 = i.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma nextMod_injective {k : ℕ} (hk : 0 < k) : Function.Injective (nextMod hk) := by
  intro i j hij
  have := congrArg (prevMod hk) hij
  rwa [prevMod_nextMod, prevMod_nextMod] at this

private def IsCycle {V E : Type} (tail head : E → V) (k : ℕ) (hk : 0 < k) (v : Fin k → V) : Prop :=
  Function.Injective v ∧ ∀ i : Fin k, Adj tail head (v i) (v (nextMod hk i))

/-- Explicit nowhere-zero `ZMod 5`-flow on `K_4`. -/
private def valK4 : Fin 4 → Fin 4 → ZMod 5
  | 0, 1 => 1 | 1, 0 => 4
  | 0, 2 => 2 | 2, 0 => 3
  | 0, 3 => 2 | 3, 0 => 3
  | 1, 2 => 4 | 2, 1 => 1
  | 1, 3 => 2 | 3, 1 => 3
  | 2, 3 => 1 | 3, 2 => 4
  | _, _ => 0

private lemma valK4_spec :
    (∀ i j : Fin 4, i ≠ j → valK4 i j ≠ 0) ∧
    (∀ i j : Fin 4, valK4 j i = -valK4 i j) ∧
    (∀ i : Fin 4, (∑ j : Fin 4, valK4 j i) = 0) ∧
    (∀ i : Fin 4, valK4 i i = 0) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private lemma k4_has_flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hcard4 : Fintype.card V = 4)
    (hloop : ∀ e, tail e ≠ head e) (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂) :
    ∃ f : E → ZMod 5, IsNZFlow5 tail head f := by
  let eV : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard4
  let f : E → ZMod 5 := fun e => valK4 (eV (tail e)) (eV (head e))
  refine ⟨f, (isNZFlow5_iff_incSign tail head f).mpr ⟨?_, ?_⟩⟩
  · intro e
    exact valK4_spec.1 _ _ (fun h => hloop e (eV.injective h))
  · intro v
    have hcut_card : (cutEdges tail head {v}).card = 3 := by
      rw [← deg_eq_cut_singleton hloop v, hreg v]
    have hsum_cut : (∑ e : E, incSign tail head v e * f e) =
        ∑ e ∈ cutEdges tail head {v}, incSign tail head v e * f e := by
      refine (Finset.sum_subset (Finset.subset_univ _) (fun e _ hnot => ?_)).symm
      simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hnot
      have ht : tail e ≠ v := fun ht => hnot (Or.inl ⟨ht, fun hh => hloop e (ht.trans hh.symm)⟩)
      have hh : head e ≠ v := fun hh => hnot (Or.inr ⟨hh, fun ht => hloop e (ht.trans hh.symm)⟩)
      rw [incSign_eq_zero_of_ne ht hh, zero_mul]
    rw [hsum_cut]
    -- Map `e ∈ cutEdges {v}` bijectively to `Finset.univ.erase (eV v)` via `e ↦ eV (outEnd {v} e)`.
    let φ : E → Fin 4 := fun e => eV (outEnd tail head {v} e)
    have hφ_mem : ∀ e ∈ cutEdges tail head {v}, φ e ∈ Finset.univ.erase (eV v) := by
      intro e he
      have hspec := cut_ends_spec he
      have hne : outEnd tail head {v} e ≠ v := Finset.notMem_singleton.mp hspec.2.1
      exact Finset.mem_erase.mpr ⟨fun h => hne (eV.injective h), Finset.mem_univ _⟩
    have hφ_inj : ∀ e₁ ∈ cutEdges tail head {v}, ∀ e₂ ∈ cutEdges tail head {v},
        φ e₁ = φ e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hfeq
      have h1 := cut_ends_spec he₁
      have h2 := cut_ends_spec he₂
      have hin1 : inEnd tail head {v} e₁ = v := Finset.mem_singleton.mp h1.1
      have hin2 : inEnd tail head {v} e₂ = v := Finset.mem_singleton.mp h2.1
      have hout : outEnd tail head {v} e₁ = outEnd tail head {v} e₂ := eV.injective hfeq
      apply hsimp
      rcases h1.2.2.2 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;>
        rcases h2.2.2.2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
      · exact Or.inl ⟨ht1.trans (hin1.trans (hin2.symm.trans ht2.symm)), hh1.trans (hout.trans hh2.symm)⟩
      · exact Or.inr ⟨ht1.trans (hin1.trans (hin2.symm.trans hh2.symm)), hh1.trans (hout.trans ht2.symm)⟩
      · exact Or.inr ⟨ht1.trans (hout.trans hh2.symm), hh1.trans (hin1.trans (hin2.symm.trans ht2.symm))⟩
      · exact Or.inl ⟨ht1.trans (hout.trans ht2.symm), hh1.trans (hin1.trans (hin2.symm.trans hh2.symm))⟩
    have himg_eq : (cutEdges tail head {v}).image φ = Finset.univ.erase (eV v) := by
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
      · rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩; exact hφ_mem e he
      · rw [Finset.card_image_of_injOn (fun e₁ h1 e₂ h2 h => hφ_inj e₁ h1 e₂ h2 h), hcut_card,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hterm : ∀ e ∈ cutEdges tail head {v}, incSign tail head v e * f e = valK4 (φ e) (eV v) := by
      intro e he
      have hspec := cut_ends_spec he
      have hin : inEnd tail head {v} e = v := Finset.mem_singleton.mp hspec.1
      have hne : tail e ≠ head e := hloop e
      rcases hspec.2.2.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have htv : tail e = v := ht.trans hin
        have hhv : head e ≠ v := by rw [← htv]; exact hne.symm
        have hinc : incSign tail head v e = -1 := by simp [incSign, htv, hhv]
        rw [hinc]; dsimp only [f, φ]
        rw [htv, hh, valK4_spec.2.1 (eV v) (eV (outEnd tail head {v} e))]
        ring
      · have hhv : head e = v := hh.trans hin
        have htv : tail e ≠ v := by rw [← hhv]; exact hne
        have hinc : incSign tail head v e = 1 := by simp [incSign, htv, hhv]
        rw [hinc, one_mul]; dsimp only [f, φ]
        rw [ht, hhv]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_image (f := fun j => valK4 j (eV v)) (g := φ) (fun e₁ h1 e₂ h2 h => hφ_inj e₁ h1 e₂ h2 h), himg_eq]
    have hall := valK4_spec.2.2.1 (eV v)
    rw [← Finset.add_sum_erase Finset.univ (fun j => valK4 j (eV v)) (Finset.mem_univ (eV v)),
      valK4_spec.2.2.2 (eV v), zero_add] at hall
    exact hall

private lemma cycle_chordless_structure {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂)
    {k : ℕ} (hk : 3 ≤ k) (v : Fin k → V) (hv : IsCycle tail head k (by omega) v)
    (hshort : ∀ m : ℕ, (hm3 : 3 ≤ m) → m < k → ¬ ∃ w : Fin m → V, IsCycle tail head m (by omega) w) :
    let C : Finset V := Finset.univ.image v
    C.card = k ∧
    ∃ (ce pe : Fin k → E) (u : Fin k → V),
      Function.Injective ce ∧
      innerEdges tail head C = Finset.univ.image ce ∧
      (∀ i : Fin k,
        (tail (ce i) = v i ∧ head (ce i) = v (nextMod (by omega) i)) ∨
        (tail (ce i) = v (nextMod (by omega) i) ∧ head (ce i) = v i)) ∧
      Function.Injective pe ∧
      cutEdges tail head C = Finset.univ.image pe ∧
      (∀ i : Fin k, inEnd tail head C (pe i) = v i ∧ outEnd tail head C (pe i) = u i ∧ u i ∉ C) ∧
      (∀ i j : Fin k, i ≠ j →
        min ((j.val + k - i.val) % k) ((i.val + k - j.val) % k) + 2 < k → u i ≠ u j) := by
  have hk0 : 0 < k := by omega
  intro C
  have hC_card : C.card = k := by
    dsimp only [C]
    rw [Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin]
  have hvC : ∀ i : Fin k, v i ∈ C := fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)
  let ce : Fin k → E := fun i => Classical.choose (hv.2 i)
  have hce_spec : ∀ i : Fin k,
      (tail (ce i) = v i ∧ head (ce i) = v (nextMod hk0 i)) ∨
      (tail (ce i) = v (nextMod hk0 i) ∧ head (ce i) = v i) :=
    fun i => Classical.choose_spec (hv.2 i)
  have hce_inj : Function.Injective ce := by
    intro i j hij
    have hi := hce_spec i
    have hj := hce_spec j
    rw [hij] at hi
    by_cases h1 : i = j
    · exact h1
    · exfalso
      have hpair : (v i = v j ∧ v (nextMod hk0 i) = v (nextMod hk0 j)) ∨
          (v i = v (nextMod hk0 j) ∧ v (nextMod hk0 i) = v j) := by
        rcases hi with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hj with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
        · exact Or.inl ⟨ht1.symm.trans ht2, hh1.symm.trans hh2⟩
        · exact Or.inr ⟨ht1.symm.trans ht2, hh1.symm.trans hh2⟩
        · exact Or.inr ⟨hh1.symm.trans hh2, ht1.symm.trans ht2⟩
        · exact Or.inl ⟨hh1.symm.trans hh2, ht1.symm.trans ht2⟩
      rcases hpair with ⟨hvi, _⟩ | ⟨hvi, hvni⟩
      · exact h1 (hv.1 hvi)
      · have h1' : i = nextMod hk0 j := hv.1 hvi
        have h2' : nextMod hk0 i = j := hv.1 hvni
        have hval1 : i.val = (j.val + 1) % k := congrArg Fin.val h1'
        have hval2 : j.val = (i.val + 1) % k := (congrArg Fin.val h2').symm
        rw [nat_mod_add_one_eq j.val j.isLt] at hval1
        rw [nat_mod_add_one_eq i.val i.isLt] at hval2
        split_ifs at hval1 hval2 <;> omega
  have hinner_eq : innerEdges tail head C = Finset.univ.image ce := by
    ext e
    simp only [innerEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨htC, hhC⟩
      rcases Finset.mem_image.mp htC with ⟨i, _, hti⟩
      rcases Finset.mem_image.mp hhC with ⟨j, _, hhj⟩
      have hij : i ≠ j := fun h => hloop e (hti.symm.trans (by rw [h]; exact hhj))
      let d : ℕ := (j.val + k - i.val) % k
      have hd_eq : d = if i.val ≤ j.val then j.val - i.val else j.val + k - i.val :=
        nat_mod_diff_eq i.val j.val i.isLt j.isLt
      have hd_pos : 1 ≤ d := by
        have hi_lt := i.isLt; have hj_lt := j.isLt
        have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [hd_eq]; split_ifs <;> omega
      have hd_lt : d < k := Nat.mod_lt _ hk0
      by_cases hd1 : d = 1
      · refine ⟨i, hsimp (ce i) e ?_⟩
        have hj_eq : j = nextMod hk0 i := by
          ext; dsimp only [nextMod]; have hi_lt := i.isLt; have hj_lt := j.isLt
          rw [nat_mod_add_one_eq i.val hi_lt]
          rw [hd_eq] at hd1; split_ifs at hd1 ⊢ <;> omega
        rw [hj_eq] at hhj
        rcases hce_spec i with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩
        · exact Or.inl ⟨ht1.trans hti, hh1.trans hhj⟩
        · exact Or.inr ⟨ht1.trans hhj, hh1.trans hti⟩
      · by_cases hdk : d = k - 1
        · refine ⟨j, hsimp (ce j) e ?_⟩
          have hi_eq : i = nextMod hk0 j := by
            ext; dsimp only [nextMod]; have hi_lt := i.isLt; have hj_lt := j.isLt
            rw [nat_mod_add_one_eq j.val hj_lt]
            rw [hd_eq] at hdk; split_ifs at hdk ⊢ <;> omega
          rw [hi_eq] at hti
          rcases hce_spec j with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩
          · exact Or.inr ⟨ht1.trans hhj, hh1.trans hti⟩
          · exact Or.inl ⟨ht1.trans hti, hh1.trans hhj⟩
        · exfalso
          let m : ℕ := d + 1
          have hm3 : 3 ≤ m := by omega
          have hmk : m < k := by omega
          have hm0 : 0 < m := by omega
          let w : Fin m → V := fun r => v ⟨(i.val + r.val) % k, Nat.mod_lt _ hk0⟩
          refine hshort m hm3 hmk ⟨w, ?_, ?_⟩
          · intro r₁ r₂ hweq
            have hidx := congrArg Fin.val (hv.1 hweq)
            simp only at hidx
            have hr1 : r₁.val < k := by have := r₁.isLt; omega
            have hr2 : r₂.val < k := by have := r₂.isLt; omega
            rw [nat_mod_add_eq i.val r₁.val i.isLt hr1, nat_mod_add_eq i.val r₂.val i.isLt hr2] at hidx
            split_ifs at hidx <;> exact Fin.ext (by omega)
          · intro r
            by_cases hrlast : r.val = d
            · have hnext0 : nextMod hm0 r = ⟨0, hm0⟩ := by
                ext; simp only [nextMod, hrlast, m]; exact Nat.mod_self _
              rw [hnext0]
              have hwr : w r = v j := by
                dsimp only [w]; congr 1; ext; simp only [hrlast]
                rw [nat_mod_add_eq i.val d i.isLt hd_lt, hd_eq]
                have := i.isLt; have := j.isLt; split_ifs <;> omega
              have hw0 : w ⟨0, hm0⟩ = v i := by
                dsimp only [w]; congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]
              rw [hwr, hw0]
              exact ⟨e, Or.inr ⟨hti.symm, hhj.symm⟩⟩
            · have hnext : (nextMod hm0 r).val = r.val + 1 := by
                dsimp only [nextMod]; exact Nat.mod_eq_of_lt (by have := r.isLt; omega)
              have hwnext : w (nextMod hm0 r) = v (nextMod hk0 ⟨(i.val + r.val) % k, Nat.mod_lt _ hk0⟩) := by
                dsimp only [w]; congr 1; ext; rw [hnext]; dsimp only [nextMod]
                rw [← add_assoc]
                exact (Nat.mod_add_mod (i.val + r.val) k 1).symm
              rw [hwnext]
              exact hv.2 ⟨(i.val + r.val) % k, Nat.mod_lt _ hk0⟩
    · rintro ⟨i, rfl⟩
      rcases hce_spec i with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact ⟨ht ▸ hvC i, hh ▸ hvC (nextMod hk0 i)⟩
      · exact ⟨ht ▸ hvC (nextMod hk0 i), hh ▸ hvC i⟩
  have hinner_card : (innerEdges tail head C).card = k := by
    rw [hinner_eq, Finset.card_image_of_injective _ hce_inj, Finset.card_univ, Fintype.card_fin]
  have hcut_card : (cutEdges tail head C).card = k := by
    have hsum := sum_deg_eq_two_inner_add_cut tail head C
    have h3k : (∑ x ∈ C, deg tail head x) = 3 * k := by
      rw [Finset.sum_congr rfl (fun x _ => hreg x), Finset.sum_const, smul_eq_mul, hC_card, mul_comm]
    omega
  -- For each `i : Fin k`, find the unique cut edge `pe i` incident to `v i`.
  have hex_pe : ∀ i : Fin k, ∃ e ∈ cutEdges tail head C, inEnd tail head C e = v i := by
    intro i
    -- The two cycle edges `ce i` and `ce (prevMod hk0 i)` are in `cutEdges {v i}`.
    have he_next : ce i ∈ cutEdges tail head {v i} := by
      rcases hce_spec i with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨by simp [ht], fun h => ?_⟩⟩
        have heq := hv.1 (hh.symm.trans (Finset.mem_singleton.mp h))
        have hval := congrArg Fin.val heq
        simp only [nextMod] at hval; rw [nat_mod_add_one_eq i.val i.isLt] at hval
        split_ifs at hval <;> omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by simp [hh], fun h => ?_⟩⟩
        have heq := hv.1 (ht.symm.trans (Finset.mem_singleton.mp h))
        have hval := congrArg Fin.val heq
        simp only [nextMod] at hval; rw [nat_mod_add_one_eq i.val i.isLt] at hval
        split_ifs at hval <;> omega
    have he_prev : ce (prevMod hk0 i) ∈ cutEdges tail head {v i} := by
      have hnp := nextMod_prevMod hk0 i
      rcases hce_spec (prevMod hk0 i) with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rw [hnp] at hh
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by simp [hh], fun h => ?_⟩⟩
        have heq := hv.1 (ht.symm.trans (Finset.mem_singleton.mp h))
        have hval := congrArg Fin.val heq
        simp only [prevMod] at hval; rw [nat_mod_sub_one_eq i.val i.isLt] at hval
        split_ifs at hval <;> omega
      · rw [hnp] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨by simp [ht], fun h => ?_⟩⟩
        have heq := hv.1 (hh.symm.trans (Finset.mem_singleton.mp h))
        have hval := congrArg Fin.val heq
        simp only [prevMod] at hval; rw [nat_mod_sub_one_eq i.val i.isLt] at hval
        split_ifs at hval <;> omega
    have hne_ce : ce i ≠ ce (prevMod hk0 i) := by
      intro h
      have heq := hce_inj h
      have hval := congrArg Fin.val heq
      simp only [prevMod] at hval; rw [nat_mod_sub_one_eq i.val i.isLt] at hval
      split_ifs at hval <;> omega
    have hcard_vi : (cutEdges tail head {v i}).card = 3 := by
      rw [← deg_eq_cut_singleton hloop (v i), hreg (v i)]
    have hpair_card : ({ce i, ce (prevMod hk0 i)} : Finset E).card = 2 := Finset.card_pair hne_ce
    have hsub : ({ce i, ce (prevMod hk0 i)} : Finset E) ⊆ cutEdges tail head {v i} :=
      Finset.insert_subset_iff.mpr ⟨he_next, Finset.singleton_subset_iff.mpr he_prev⟩
    have hsdiff_pos : 0 < (cutEdges tail head {v i} \ {ce i, ce (prevMod hk0 i)}).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨e, he_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
    rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_vi, he_not_ce⟩
    have hnot_inC : e ∉ innerEdges tail head C := by
      intro hinC
      rw [hinner_eq] at hinC
      rcases Finset.mem_image.mp hinC with ⟨j, _, rfl⟩
      have htouch : tail (ce j) = v i ∨ head (ce j) = v i := by
        rcases (Finset.mem_filter.mp he_vi).2 with ⟨ht, _⟩ | ⟨hh, _⟩
        · exact Or.inl (Finset.mem_singleton.mp ht)
        · exact Or.inr (Finset.mem_singleton.mp hh)
      have hj_cases : j = i ∨ j = prevMod hk0 i := by
        rcases hce_spec j with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases htouch with htv | hhv
        · exact Or.inl (hv.1 (ht.symm.trans htv))
        · exact Or.inr (by rw [← prevMod_nextMod hk0 j, hv.1 (hh.symm.trans hhv)])
        · exact Or.inr (by rw [← prevMod_nextMod hk0 j, hv.1 (ht.symm.trans htv)])
        · exact Or.inl (hv.1 (hh.symm.trans hhv))
      rcases hj_cases with rfl | rfl <;> simp at he_not_ce
    have he_cutC : e ∈ cutEdges tail head C := by
      rcases (Finset.mem_filter.mp he_vi).2 with ⟨ht, _⟩ | ⟨hh, _⟩
      · have htv : tail e = v i := Finset.mem_singleton.mp ht
        have htC : tail e ∈ C := htv ▸ hvC i
        have hhC : head e ∉ C := fun h => hnot_inC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htC, h⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨htC, hhC⟩⟩
      · have hhv : head e = v i := Finset.mem_singleton.mp hh
        have hhC : head e ∈ C := hhv ▸ hvC i
        have htC : tail e ∉ C := fun h => hnot_inC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hhC⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hhC, htC⟩⟩
    have hin_eq : inEnd tail head C e = v i := by
      have hspec := cut_ends_spec he_cutC
      rcases (Finset.mem_filter.mp he_vi).2 with ⟨ht, _⟩ | ⟨hh, _⟩
      · have htv : tail e = v i := Finset.mem_singleton.mp ht
        dsimp only [inEnd]; rw [if_pos (htv ▸ hvC i), htv]
      · have hhv : head e = v i := Finset.mem_singleton.mp hh
        have htnC : tail e ∉ C := fun h => hnot_inC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hhv ▸ hvC i⟩)
        dsimp only [inEnd]; rw [if_neg htnC, hhv]
    exact ⟨e, he_cutC, hin_eq⟩
  let pe : Fin k → E := fun i => Classical.choose (hex_pe i)
  have hpe_mem : ∀ i : Fin k, pe i ∈ cutEdges tail head C := fun i => (Classical.choose_spec (hex_pe i)).1
  have hpe_in : ∀ i : Fin k, inEnd tail head C (pe i) = v i := fun i => (Classical.choose_spec (hex_pe i)).2
  let u : Fin k → V := fun i => outEnd tail head C (pe i)
  have hpe_inj : Function.Injective pe := by
    intro i j hij
    have := congrArg (inEnd tail head C) hij
    rw [hpe_in i, hpe_in j] at this
    exact hv.1 this
  have hcut_eq : cutEdges tail head C = Finset.univ.image pe := by
    refine (Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_).symm
    · rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hpe_mem i
    · rw [Finset.card_image_of_injective _ hpe_inj, Finset.card_univ, Fintype.card_fin, hcut_card]
  have hu_notC : ∀ i : Fin k, u i ∉ C := fun i => (cut_ends_spec (hpe_mem i)).2.1
  have hpe_adj : ∀ i : Fin k, Adj tail head (v i) (u i) := by
    intro i
    have hspec := cut_ends_spec (hpe_mem i)
    rw [hpe_in i] at hspec
    exact ⟨pe i, hspec.2.2.2⟩
  have hu_dist : ∀ i j : Fin k, i ≠ j →
      min ((j.val + k - i.val) % k) ((i.val + k - j.val) % k) + 2 < k → u i ≠ u j := by
    have hdir : ∀ i j : Fin k, i ≠ j → (j.val + k - i.val) % k + 2 < k → u i ≠ u j := by
      intro i j hij hd_lt hu_eq
      let d : ℕ := (j.val + k - i.val) % k
      have hd_eq : d = if i.val ≤ j.val then j.val - i.val else j.val + k - i.val :=
        nat_mod_diff_eq i.val j.val i.isLt j.isLt
      have hd_pos : 1 ≤ d := by
        have hi_lt := i.isLt; have hj_lt := j.isLt
        have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [hd_eq]; split_ifs <;> omega
      have hd_lt : d < k := Nat.mod_lt _ hk0
      let m : ℕ := d + 2
      have hm3 : 3 ≤ m := by omega
      have hmk : m < k := by dsimp only [m, d]; omega
      have hm0 : 0 < m := by omega
      let w : Fin m → V := fun r =>
        if r.val ≤ d then v ⟨(i.val + r.val) % k, Nat.mod_lt _ hk0⟩ else u i
      refine hshort m hm3 hmk ⟨w, ?_, ?_⟩
      · intro r₁ r₂ hweq
        dsimp only [w] at hweq
        split_ifs at hweq with h1 h2 h2
        · have hidx := congrArg Fin.val (hv.1 hweq)
          simp only at hidx
          have hr1 : r₁.val < k := by have := r₁.isLt; omega
          have hr2 : r₂.val < k := by have := r₂.isLt; omega
          rw [nat_mod_add_eq i.val r₁.val i.isLt hr1, nat_mod_add_eq i.val r₂.val i.isLt hr2] at hidx
          split_ifs at hidx <;> exact Fin.ext (by omega)
        · exact (hu_notC i (hweq ▸ hvC _)).elim
        · exact (hu_notC i (hweq.symm ▸ hvC _)).elim
        · have hr1 := r₁.isLt; have hr2 := r₂.isLt; exact Fin.ext (by omega)
      · intro r
        by_cases hr1 : r.val < d
        · have hnext : (nextMod hm0 r).val = r.val + 1 := by
            dsimp only [nextMod]; exact Nat.mod_eq_of_lt (by omega)
          have hwr : w r = v ⟨(i.val + r.val) % k, Nat.mod_lt _ hk0⟩ := by
            dsimp only [w]; rw [if_pos (by omega)]
          have hwn : w (nextMod hm0 r) = v (nextMod hk0 ⟨(i.val + r.val) % k, Nat.mod_lt _ hk0⟩) := by
            dsimp only [w]; rw [if_pos (by omega)]
            congr 1; ext; rw [hnext]; dsimp only [nextMod]
            rw [← add_assoc]
            exact (Nat.mod_add_mod (i.val + r.val) k 1).symm
          rw [hwr, hwn]; exact hv.2 _
        · by_cases hr2 : r.val = d
          · have hnext : (nextMod hm0 r).val = d + 1 := by
              dsimp only [nextMod]; rw [hr2]; exact Nat.mod_eq_of_lt (by omega)
            have hwr : w r = v j := by
              dsimp only [w]; rw [if_pos (by omega)]
              congr 1; ext; simp only [hr2]
              rw [nat_mod_add_eq i.val d i.isLt hd_lt, hd_eq]
              have := i.isLt; have := j.isLt; split_ifs <;> omega
            have hwn : w (nextMod hm0 r) = u j := by
              dsimp only [w]; rw [if_neg (by omega), hu_eq]
            rw [hwr, hwn]; exact hpe_adj j
          · have hr3 : r.val = d + 1 := by have := r.isLt; omega
            have hnext : (nextMod hm0 r).val = 0 := by
              dsimp only [nextMod]; rw [hr3, show d + 1 + 1 = m by rfl, Nat.mod_self]
            have hwr : w r = u i := by dsimp only [w]; rw [if_neg (by omega)]
            have hwn : w (nextMod hm0 r) = v i := by
              dsimp only [w]; rw [if_pos (by omega)]
              congr 1; ext; simp [hnext, Nat.mod_eq_of_lt i.isLt]
            rw [hwr, hwn]; exact adj_symm (hpe_adj i)
    intro i j hij hmin_lt
    rcases le_total ((j.val + k - i.val) % k) ((i.val + k - j.val) % k) with hle | hle
    · rw [min_eq_left hle] at hmin_lt; exact hdir i j hij hmin_lt
    · rw [min_eq_right hle] at hmin_lt; exact (hdir j i hij.symm hmin_lt).symm
  exact ⟨hC_card, ce, pe, u, hce_inj, hinner_eq, hce_spec, hpe_inj, hcut_eq,
    fun i => ⟨hpe_in i, rfl, hu_notC i⟩, hu_dist⟩

/-- Extend any `ZMod 5` port-flow on `G \ C` whose prefix sums miss some `r : ZMod 5` to a full
nowhere-zero `ZMod 5`-flow on `G`. -/
private lemma extend_portFlow_to_cycle {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hloop : ∀ e, tail e ≠ head e)
    {k : ℕ} (hk : 3 ≤ k) (v : Fin k → V) (hv_inj : Function.Injective v)
    (ce pe : Fin k → E) (u : Fin k → V)
    (hce_inj : Function.Injective ce)
    (hinner_eq : innerEdges tail head (Finset.univ.image v) = Finset.univ.image ce)
    (hce_spec : ∀ i : Fin k,
      (tail (ce i) = v i ∧ head (ce i) = v (nextMod (by omega) i)) ∨
      (tail (ce i) = v (nextMod (by omega) i) ∧ head (ce i) = v i))
    (hpe_inj : Function.Injective pe)
    (hcut_eq : cutEdges tail head (Finset.univ.image v) = Finset.univ.image pe)
    (hpe_spec : ∀ i : Fin k,
      inEnd tail head (Finset.univ.image v) (pe i) = v i ∧
      outEnd tail head (Finset.univ.image v) (pe i) = u i ∧ u i ∉ Finset.univ.image v)
    (x : Fin k → ZMod 5) (hx_nz : ∀ i, x i ≠ 0) (hx_sum : (∑ i : Fin k, x i) = 0)
    (r : ZMod 5) (hr : ∀ j : Fin k, (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), x i) ≠ r)
    (fH : ↥(innerEdges tail head (Finset.univ.image v)ᶜ) → ZMod 5)
    (hfH : IsPortFlow (fun e : ↥(innerEdges tail head (Finset.univ.image v)ᶜ) => tail e.1)
      (fun e : ↥(innerEdges tail head (Finset.univ.image v)ᶜ) => head e.1) u x fH) :
    ∃ f : E → ZMod 5, IsNZFlow5 tail head f := by
  have hk0 : 0 < k := by omega
  let C : Finset V := Finset.univ.image v
  let A := innerEdges tail head C
  let B := innerEdges tail head Cᶜ
  let D := cutEdges tail head C
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
  have hdisjAD : Disjoint A D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩ <;> tauto
  have hdisjBD : Disjoint B D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have htn : tail e ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp h1).2.1
    have hhn : head e ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp h1).2.2
    rcases (Finset.mem_filter.mp h2).2 with ⟨ht, _⟩ | ⟨hh, _⟩ <;> tauto
  have hunion : A ∪ B ∪ D = Finset.univ := by
    ext e
    simp only [A, B, D, innerEdges, cutEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl, iff_true]
    by_cases ht : tail e ∈ C <;> by_cases hh : head e ∈ C <;> tauto
  let S_pref : Fin k → ZMod 5 := fun j =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), x i
  let g : Fin k → ZMod 5 := fun j => S_pref (nextMod hk0 j) - r
  have hg_nz : ∀ j : Fin k, g j ≠ 0 := fun j h => hr (nextMod hk0 j) (sub_eq_zero.mp h)
  have hg_step : ∀ j : Fin k, x j + g (prevMod hk0 j) - g j = 0 := by
    intro j
    dsimp only [g, S_pref]
    rw [nextMod_prevMod hk0 j]
    by_cases hlast : j.val + 1 = k
    · have hnext0 : (nextMod hk0 j).val = 0 := by
        dsimp only [nextMod]; rw [hlast, Nat.mod_self]
      have hf_empty : Finset.univ.filter (fun i : Fin k => i.val < (nextMod hk0 j).val) = ∅ := by
        ext i; simp [hnext0]
      have hf_erase : Finset.univ.filter (fun i : Fin k => i.val < j.val) = Finset.univ.erase j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have hi := i.isLt; constructor <;> intro h
        · intro heq; subst heq; omega
        · have : i.val ≠ j.val := fun hv => h (Fin.ext hv); omega
      rw [hf_empty, Finset.sum_empty, hf_erase]
      have htot := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
      rw [hx_sum] at htot
      linear_combination htot
    · have hnext : (nextMod hk0 j).val = j.val + 1 := by
        dsimp only [nextMod]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
      have hfilt : Finset.univ.filter (fun i : Fin k => i.val < (nextMod hk0 j).val) =
          insert j (Finset.univ.filter (fun i : Fin k => i.val < j.val)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hnext]
        constructor
        · intro hlt
          by_cases heq : i.val = j.val
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hlt) <;> omega
      rw [hfilt, Finset.sum_insert (by simp)]
      ring
  let f : E → ZMod 5 := fun e =>
    if hB : e ∈ B then fH ⟨e, hB⟩
    else if hD : ∃ i : Fin k, pe i = e then
      -(incSign tail head (u (Classical.choose hD)) (pe (Classical.choose hD))) * x (Classical.choose hD)
    else if hA : ∃ i : Fin k, ce i = e then
      -(incSign tail head (v (Classical.choose hA)) (ce (Classical.choose hA))) * g (Classical.choose hA)
    else 1
  have hpe_mem : ∀ i : Fin k, pe i ∈ D := fun i => by
    change pe i ∈ cutEdges tail head C; rw [hcut_eq]; exact Finset.mem_image_of_mem pe (Finset.mem_univ i)
  have hce_mem : ∀ i : Fin k, ce i ∈ A := fun i => by
    change ce i ∈ innerEdges tail head C; rw [hinner_eq]; exact Finset.mem_image_of_mem ce (Finset.mem_univ i)
  have hf_B : ∀ e (hB : e ∈ B), f e = fH ⟨e, hB⟩ := fun e hB => by dsimp only [f]; rw [dif_pos hB]
  have hf_pe : ∀ i : Fin k, f (pe i) = -(incSign tail head (u i) (pe i)) * x i := by
    intro i
    have hnB : pe i ∉ B := Finset.disjoint_right.mp hdisjBD (hpe_mem i)
    have hex : ∃ j : Fin k, pe j = pe i := ⟨i, rfl⟩
    dsimp only [f]; rw [dif_neg hnB, dif_pos hex, hpe_inj (Classical.choose_spec hex)]
  have hf_ce : ∀ i : Fin k, f (ce i) = -(incSign tail head (v i) (ce i)) * g i := by
    intro i
    have hnB : ce i ∉ B := Finset.disjoint_left.mp hdisjAB (hce_mem i)
    have hnD : ¬ ∃ j : Fin k, pe j = ce i := by
      rintro ⟨j, hj⟩; exact Finset.disjoint_left.mp hdisjAD (hce_mem i) (hj ▸ hpe_mem j)
    have hex : ∃ j : Fin k, ce j = ce i := ⟨i, rfl⟩
    dsimp only [f]; rw [dif_neg hnB, dif_neg hnD, dif_pos hex, hce_inj (Classical.choose_spec hex)]
  have hpe_ends : ∀ i : Fin k, (tail (pe i) = u i ∧ head (pe i) = v i) ∨
      (tail (pe i) = v i ∧ head (pe i) = u i) := by
    intro i
    have hspec := cut_ends_spec (hpe_mem i)
    rw [(hpe_spec i).1, (hpe_spec i).2.1] at hspec
    exact Or.symm hspec.2.2.2
  refine ⟨f, (isNZFlow5_iff_incSign tail head f).mpr ⟨?_, ?_⟩⟩
  · intro e
    by_cases hB : e ∈ B
    · rw [hf_B e hB]; exact hfH.1 ⟨e, hB⟩
    · by_cases hD : e ∈ D
      · rw [show D = Finset.univ.image pe from hcut_eq] at hD
        rcases Finset.mem_image.mp hD with ⟨i, _, rfl⟩
        rw [hf_pe i]
        exact zmod5_mul_ne_zero (neg_ne_zero.mpr (incSign_ne_zero_of_end (hloop (pe i)) (hpe_ends i))) (hx_nz i)
      · have hA : e ∈ A := by
          have : e ∈ A ∪ B ∪ D := hunion ▸ Finset.mem_univ e
          simp only [Finset.mem_union] at this; tauto
        rw [show A = Finset.univ.image ce from hinner_eq] at hA
        rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
        rw [hf_ce i]
        exact zmod5_mul_ne_zero (neg_ne_zero.mpr (incSign_ne_zero_of_end (hloop (ce i)) (hce_spec i))) (hg_nz i)
  · intro z
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAD, hdisjBD⟩),
      Finset.sum_union hdisjAB]
    by_cases hzC : z ∈ C
    · rcases Finset.mem_image.mp hzC with ⟨j, _, rfl⟩
      have hB0 : (∑ e ∈ B, incSign tail head (v j) e * f e) = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        have ht : tail e ≠ v j := fun h => (Finset.mem_compl.mp (Finset.mem_filter.mp he).2.1) (h ▸ hzC)
        have hh : head e ≠ v j := fun h => (Finset.mem_compl.mp (Finset.mem_filter.mp he).2.2) (h ▸ hzC)
        rw [incSign_eq_zero_of_ne ht hh, zero_mul]
      have hD_val : (∑ e ∈ D, incSign tail head (v j) e * f e) = x j := by
        rw [show D = Finset.univ.image pe from hcut_eq, Finset.sum_image (fun a _ b _ h => hpe_inj h)]
        rw [Finset.sum_eq_single j]
        · rw [hf_pe j, incSign_other_end (hloop (pe j)) (hpe_ends j)]
          have hsq := incSign_self_sq (hloop (pe j)) (hpe_ends j)
          linear_combination x j * hsq
        · intro i _ hij
          have hvi : v i ≠ v j := fun h => hij (hv_inj h)
          have hui : u i ≠ v j := fun h => (hpe_spec i).2.2 (h ▸ hzC)
          have ht : tail (pe i) ≠ v j := by rcases hpe_ends i with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht] <;> assumption
          have hh : head (pe i) ≠ v j := by rcases hpe_ends i with ⟨_, hh⟩ | ⟨_, hh⟩ <;> rw [hh] <;> assumption
          rw [incSign_eq_zero_of_ne ht hh, zero_mul]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hA_val : (∑ e ∈ A, incSign tail head (v j) e * f e) = g (prevMod hk0 j) - g j := by
        rw [show A = Finset.univ.image ce from hinner_eq, Finset.sum_image (fun a _ b _ h => hce_inj h)]
        have hpj_ne : prevMod hk0 j ≠ j := by
          intro h; have hval := congrArg Fin.val h
          simp only [prevMod] at hval; rw [nat_mod_sub_one_eq j.val j.isLt] at hval
          split_ifs at hval <;> omega
        have hsub_pair : (∑ i : Fin k, incSign tail head (v j) (ce i) * f (ce i)) =
            ∑ i ∈ ({j, prevMod hk0 j} : Finset (Fin k)), incSign tail head (v j) (ce i) * f (ce i) := by
          refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h1 : v i ≠ v j := fun h => hnot.1 (hv_inj h)
          have h2 : v (nextMod hk0 i) ≠ v j := fun h => hnot.2 (by
            have heq := hv_inj h; rw [← prevMod_nextMod hk0 i, heq])
          have ht : tail (ce i) ≠ v j := by rcases hce_spec i with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht] <;> assumption
          have hh : head (ce i) ≠ v j := by rcases hce_spec i with ⟨_, hh⟩ | ⟨_, hh⟩ <;> rw [hh] <;> assumption
          rw [incSign_eq_zero_of_ne ht hh, zero_mul]
        rw [hsub_pair, Finset.sum_pair hpj_ne.symm, hf_ce j, hf_ce (prevMod hk0 j)]
        have hsq1 := incSign_self_sq (hloop (ce j)) (hce_spec j)
        have hspec_p := hce_spec (prevMod hk0 j)
        rw [nextMod_prevMod hk0 j] at hspec_p
        have ho2 := incSign_other_end (hloop (ce (prevMod hk0 j))) hspec_p
        have hsq2 := incSign_self_sq (hloop (ce (prevMod hk0 j))) hspec_p
        rw [ho2]
        linear_combination -g j * hsq1 + g (prevMod hk0 j) * hsq2
      rw [hA_val, hB0, add_zero, hD_val]
      linear_combination hg_step j
    · have hA0 : (∑ e ∈ A, incSign tail head z e * f e) = 0 := by
        refine Finset.sum_eq_zero (fun e he => ?_)
        have ht : tail e ≠ z := fun h => hzC (h ▸ (Finset.mem_filter.mp he).2.1)
        have hh : head e ≠ z := fun h => hzC (h ▸ (Finset.mem_filter.mp he).2.2)
        rw [incSign_eq_zero_of_ne ht hh, zero_mul]
      have hB_val : (∑ e ∈ B, incSign tail head z e * f e) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => u i = z), x i := by
        rw [← Finset.sum_coe_sort B]
        have hcongr : (∑ e : ↥B, incSign tail head z e.1 * f e.1) =
            ∑ e : ↥B, incSign (fun d : ↥B => tail d.1) (fun d : ↥B => head d.1) z e * fH e :=
          Finset.sum_congr rfl (fun e _ => by rw [hf_B e.1 e.2]; rfl)
        rw [hcongr, hfH.2 z]
      have hD_val : (∑ e ∈ D, incSign tail head z e * f e) =
          -(∑ i ∈ Finset.univ.filter (fun i : Fin k => u i = z), x i) := by
        rw [show D = Finset.univ.image pe from hcut_eq, Finset.sum_image (fun a _ b _ h => hpe_inj h),
          Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hui : u i = z
        · rw [if_pos hui, hf_pe i, hui]
          have hsq := incSign_self_sq (hloop (pe i)) (hui ▸ hpe_ends i)
          linear_combination -x i * hsq
        · rw [if_neg hui, neg_zero]
          have hvi : v i ≠ z := fun h => hzC (h ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
          have ht : tail (pe i) ≠ z := by rcases hpe_ends i with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht] <;> assumption
          have hh : head (pe i) ≠ z := by rcases hpe_ends i with ⟨_, hh⟩ | ⟨_, hh⟩ <;> rw [hh] <;> assumption
          rw [incSign_eq_zero_of_ne ht hh, zero_mul]
      rw [hA0, zero_add, hB_val, hD_val, add_neg_cancel]

private lemma min_no_3cycle {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges tail head S).card ≠ 3)
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ¬ ∃ v : Fin 3 → V, IsCycle tail head 3 (by decide) v := by
  rintro ⟨v, hv⟩
  have ⟨hC3, _, pe, _, _, _, _, hpe_inj, hcut_eq, _, _⟩ :=
    cycle_chordless_structure hloop hreg hsimp (by decide : 3 ≤ 3) v hv (fun m hm3 hm => by omega)
  let C : Finset V := Finset.univ.image v
  have hcut3 : (cutEdges tail head C).card = 3 := by
    rw [hcut_eq, Finset.card_image_of_injective _ hpe_inj, Finset.card_univ, Fintype.card_fin]
  have hCc_ge1 : 1 ≤ Cᶜ.card := by
    have hpe0_mem : pe 0 ∈ cutEdges tail head C := hcut_eq ▸ Finset.mem_image_of_mem pe (Finset.mem_univ 0)
    have hout := (cut_ends_spec hpe0_mem).2.1
    exact Finset.card_pos.mpr ⟨outEnd tail head C (pe 0), Finset.mem_compl.mpr hout⟩
  have hC3' : C.card = 3 := hC3
  have htot := Finset.card_add_card_compl C
  by_cases hCc1 : Cᶜ.card = 1
  · have hV4 : Fintype.card V = 4 := by omega
    exact hno (k4_has_flow hV4 hloop hreg hsimp)
  · exact hno3 C (by omega) (by omega) hcut3


private lemma card_cutEdges_sub_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {k : ℕ} {C : Finset V} {pe : Fin k → E} {u : Fin k → V}
    (hpe_inj : Function.Injective pe)
    (hcut_eq : cutEdges tail head C = Finset.univ.image pe)
    (hpe_spec : ∀ i : Fin k, outEnd tail head C (pe i) = u i ∧ u i ∉ C)
    {A : Finset V} (hAC : A ⊆ Cᶜ) :
    (cutEdges tail head A).card =
      (∑ d : ↥(innerEdges tail head Cᶜ),
        if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0) +
      (∑ i : Fin k, if u i ∈ A then 1 else 0) := by
  let IC := innerEdges tail head C
  let B := innerEdges tail head Cᶜ
  let D := cutEdges tail head C
  have hdisjAB : Disjoint IC B := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
  have hdisjAD : Disjoint IC D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩ <;> tauto
  have hdisjBD : Disjoint B D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have htn : tail e ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp h1).2.1
    have hhn : head e ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp h1).2.2
    rcases (Finset.mem_filter.mp h2).2 with ⟨ht, _⟩ | ⟨hh, _⟩ <;> tauto
  have hunion : IC ∪ B ∪ D = Finset.univ := by
    ext e
    simp only [IC, B, D, innerEdges, cutEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl, iff_true]
    by_cases ht : tail e ∈ C <;> by_cases hh : head e ∈ C <;> tauto
  simp only [cutEdges, Finset.card_filter]
  rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAD, hdisjBD⟩),
    Finset.sum_union hdisjAB]
  have hIC0 : (∑ e ∈ IC, if (tail e ∈ A ∧ head e ∉ A) ∨ (head e ∈ A ∧ tail e ∉ A) then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun e he => ?_)
    have ht : tail e ∉ A := fun h => (Finset.mem_compl.mp (hAC h)) (Finset.mem_filter.mp he).2.1
    have hh : head e ∉ A := fun h => (Finset.mem_compl.mp (hAC h)) (Finset.mem_filter.mp he).2.2
    simp [ht, hh]
  have hB_eq : (∑ e ∈ B, if (tail e ∈ A ∧ head e ∉ A) ∨ (head e ∈ A ∧ tail e ∉ A) then (1 : ℕ) else 0) =
      ∑ d : ↥B, if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0 :=
    (Finset.sum_coe_sort B _).symm
  have hD_eq : (∑ e ∈ D, if (tail e ∈ A ∧ head e ∉ A) ∨ (head e ∈ A ∧ tail e ∉ A) then (1 : ℕ) else 0) =
      ∑ i : Fin k, if u i ∈ A then 1 else 0 := by
    rw [show D = Finset.univ.image pe from hcut_eq, Finset.sum_image (fun i _ j _ h => hpe_inj h)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hmem : pe i ∈ cutEdges tail head C := hcut_eq ▸ Finset.mem_image_of_mem pe (Finset.mem_univ i)
    have hspec := cut_ends_spec hmem
    have hinA : inEnd tail head C (pe i) ∉ A := fun h => (Finset.mem_compl.mp (hAC h)) hspec.1
    rw [(hpe_spec i).1] at hspec
    rcases hspec.2.2.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hinA]
  rw [hIC0, zero_add, hB_eq, hD_eq]

private lemma deg_in_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {k : ℕ} {C : Finset V} {pe : Fin k → E} {u : Fin k → V}
    (hpe_inj : Function.Injective pe)
    (hcut_eq : cutEdges tail head C = Finset.univ.image pe)
    (hpe_spec : ∀ i : Fin k, outEnd tail head C (pe i) = u i ∧ u i ∉ C)
    {z : V} (hz : z ∈ Cᶜ) :
    (∑ d : ↥(innerEdges tail head Cᶜ), ((if head d.1 = z then (1 : ℕ) else 0) + (if tail d.1 = z then 1 else 0))) +
      (∑ i : Fin k, if u i = z then (1 : ℕ) else 0) = deg tail head z := by
  let IC := innerEdges tail head C
  let B := innerEdges tail head Cᶜ
  let D := cutEdges tail head C
  have hzC : z ∉ C := Finset.mem_compl.mp hz
  have hdisjAB : Disjoint IC B := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
  have hdisjAD : Disjoint IC D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩ <;> tauto
  have hdisjBD : Disjoint B D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have htn : tail e ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp h1).2.1
    have hhn : head e ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp h1).2.2
    rcases (Finset.mem_filter.mp h2).2 with ⟨ht, _⟩ | ⟨hh, _⟩ <;> tauto
  have hunion : IC ∪ B ∪ D = Finset.univ := by
    ext e
    simp only [IC, B, D, innerEdges, cutEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl, iff_true]
    by_cases ht : tail e ∈ C <;> by_cases hh : head e ∈ C <;> tauto
  have hdeg_sum : deg tail head z = ∑ e : E, ((if head e = z then (1 : ℕ) else 0) + (if tail e = z then 1 else 0)) := by
    unfold deg; simp only [Finset.card_filter, Finset.sum_add_distrib]
  rw [hdeg_sum, ← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAD, hdisjBD⟩),
    Finset.sum_union hdisjAB]
  have hIC0 : (∑ e ∈ IC, ((if head e = z then (1 : ℕ) else 0) + (if tail e = z then 1 else 0))) = 0 := by
    refine Finset.sum_eq_zero (fun e he => ?_)
    have ht : tail e ≠ z := fun h => hzC (h ▸ (Finset.mem_filter.mp he).2.1)
    have hh : head e ≠ z := fun h => hzC (h ▸ (Finset.mem_filter.mp he).2.2)
    simp [ht, hh]
  have hB_eq : (∑ e ∈ B, ((if head e = z then (1 : ℕ) else 0) + (if tail e = z then 1 else 0))) =
      ∑ d : ↥B, ((if head d.1 = z then 1 else 0) + (if tail d.1 = z then 1 else 0)) :=
    (Finset.sum_coe_sort B _).symm
  have hD_eq : (∑ e ∈ D, ((if head e = z then (1 : ℕ) else 0) + (if tail e = z then 1 else 0))) =
      ∑ i : Fin k, if u i = z then 1 else 0 := by
    rw [show D = Finset.univ.image pe from hcut_eq, Finset.sum_image (fun i _ j _ h => hpe_inj h)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hmem : pe i ∈ cutEdges tail head C := hcut_eq ▸ Finset.mem_image_of_mem pe (Finset.mem_univ i)
    have hspec := cut_ends_spec hmem
    have hin_ne : inEnd tail head C (pe i) ≠ z := fun h => hzC (h ▸ hspec.1)
    rw [(hpe_spec i).1] at hspec
    rcases hspec.2.2.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hin_ne]
  rw [hIC0, zero_add, hB_eq, hD_eq]

private lemma exists_missed_zmod5_3 (a b c : ZMod 5) :
    ∃ r : ZMod 5, r ≠ a ∧ r ≠ b ∧ r ≠ c := by
  revert a b c; decide

private lemma exists_missed_zmod5_4 (a b c d : ZMod 5) :
    ∃ r : ZMod 5, r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d := by
  revert a b c d; decide

private lemma min_no_4cycle {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges tail head S).card ≠ 3)
    (hnoC3 : ¬ ∃ w : Fin 3 → V, IsCycle tail head 3 (by decide) w)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ¬ ∃ v : Fin 4 → V, IsCycle tail head 4 (by decide) v := by
  rintro ⟨v, hv⟩
  have hshort : ∀ m : ℕ, (hm3 : 3 ≤ m) → m < 4 → ¬ ∃ w : Fin m → V, IsCycle tail head m (by omega) w := by
    intro m hm3 hm4
    have hm : m = 3 := by omega
    subst hm
    exact hnoC3
  have ⟨hC4, ce, pe, u, hce_inj, hinner_eq, hce_spec, hpe_inj, hcut_eq, hpe_spec, hu_dist⟩ :=
    cycle_chordless_structure hloop hreg hsimp (by decide : 3 ≤ 4) v hv hshort
  let C : Finset V := Finset.univ.image v
  have hC4' : C.card = 4 := hC4
  let B := innerEdges tail head Cᶜ
  have hu01 : u 0 ≠ u 1 := hu_dist 0 1 (by decide) (by decide)
  have hu23 : u 2 ≠ u 3 := hu_dist 2 3 (by decide) (by decide)
  have huC : ∀ i : Fin 4, u i ∈ Cᶜ := fun i => Finset.mem_compl.mpr (hpe_spec i).2.2
  let tail' : Sum (Fin 2) ↥B → ↥Cᶜ := fun e => match e with
    | Sum.inl 0 => ⟨u 0, huC 0⟩
    | Sum.inl 1 => ⟨u 2, huC 2⟩
    | Sum.inr d => ⟨tail d.1, (Finset.mem_filter.mp d.2).2.1⟩
  let head' : Sum (Fin 2) ↥B → ↥Cᶜ := fun e => match e with
    | Sum.inl 0 => ⟨u 1, huC 1⟩
    | Sum.inl 1 => ⟨u 3, huC 3⟩
    | Sum.inr d => ⟨head d.1, (Finset.mem_filter.mp d.2).2.2⟩
  have hcardV' : Fintype.card ↥Cᶜ < Fintype.card V := by
    rw [Fintype.card_coe]; have := Finset.card_add_card_compl C; omega
  have hbr' : Bridgeless tail' head' := by
    rw [bridgeless_iff_no_cut1] at hbr ⊢
    intro S' hcard1
    let A : Finset V := S'.image Subtype.val
    have hAC : A ⊆ Cᶜ := fun x hx => by rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hmemA : ∀ x : ↥Cᶜ, x ∈ S' ↔ x.1 ∈ A := by
      intro x; simp only [A, Finset.mem_image]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy⟩
    let m : ℕ := ∑ d : ↥B, if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0
    have hcut_eq' : (cutEdges tail' head' S').card =
        (if (u 0 ∈ A ∧ u 1 ∉ A) ∨ (u 1 ∈ A ∧ u 0 ∉ A) then 1 else 0) +
        (if (u 2 ∈ A ∧ u 3 ∉ A) ∨ (u 3 ∈ A ∧ u 2 ∉ A) then 1 else 0) + m := by
      simp only [cutEdges, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two, tail', head', hmemA, m]
    have hcutA := card_cutEdges_sub_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) hAC
    rw [Fin.sum_univ_four] at hcutA
    change (cutEdges tail head A).card = m + _ at hcutA
    let A' : Finset V := Cᶜ \ A
    have hA'C : A' ⊆ Cᶜ := Finset.sdiff_subset
    have hmemA' : ∀ x ∈ Cᶜ, x ∈ A' ↔ x ∉ A := fun x hx => by simp [A', hx]
    have hcutA' := card_cutEdges_sub_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) hA'C
    rw [Fin.sum_univ_four] at hcutA'
    have hm_eq' : (∑ d : ↥(innerEdges tail head Cᶜ),
        if (tail d.1 ∈ A' ∧ head d.1 ∉ A') ∨ (head d.1 ∈ A' ∧ tail d.1 ∉ A') then (1 : ℕ) else 0) = m := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have ht := hmemA' (tail d.1) (Finset.mem_filter.mp d.2).2.1
      have hh := hmemA' (head d.1) (Finset.mem_filter.mp d.2).2.2
      by_cases h1 : tail d.1 ∈ A <;> by_cases h2 : head d.1 ∈ A <;> simp [ht, hh, h1, h2]
    rw [hm_eq'] at hcutA'
    simp only [hmemA' _ (huC 0), hmemA' _ (huC 1), hmemA' _ (huC 2), hmemA' _ (huC 3)] at hcutA'
    have hAc_ge4 : 4 ≤ Aᶜ.card := by
      have hsub : C ⊆ Aᶜ := fun x hx => Finset.mem_compl.mpr (fun hA => (Finset.mem_compl.mp (hAC hA)) hx)
      have := Finset.card_le_card hsub; omega
    by_cases h0 : u 0 ∈ A <;> by_cases h1 : u 1 ∈ A <;> by_cases h2 : u 2 ∈ A <;> by_cases h3 : u 3 ∈ A
    · exact hbr A' (by simp [h0, h1, h2, h3] at hcut_eq' hcutA' ⊢; omega)
    · exact hbr A' (by simp [h0, h1, h2, h3] at hcut_eq' hcutA' ⊢; omega)
    · exact hbr A' (by simp [h0, h1, h2, h3] at hcut_eq' hcutA' ⊢; omega)
    · have hA2 : 2 ≤ A.card := by
        have hsub : ({u 0, u 1} : Finset V) ⊆ A := Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hu01] at this; exact this
      exact hno3 A hA2 (by omega) (by simp [h0, h1, h2, h3] at hcut_eq' hcutA ⊢; omega)
    · exact hbr A' (by simp [h0, h1, h2, h3] at hcut_eq' hcutA' ⊢; omega)
    · simp [h0, h1, h2, h3] at hcut_eq'; omega
    · simp [h0, h1, h2, h3] at hcut_eq'; omega
    · exact hbr A (by simp [h0, h1, h2, h3] at hcut_eq' hcutA ⊢; omega)
    · exact hbr A' (by simp [h0, h1, h2, h3] at hcut_eq' hcutA' ⊢; omega)
    · simp [h0, h1, h2, h3] at hcut_eq'; omega
    · simp [h0, h1, h2, h3] at hcut_eq'; omega
    · exact hbr A (by simp [h0, h1, h2, h3] at hcut_eq' hcutA ⊢; omega)
    · have hA2 : 2 ≤ A.card := by
        have hsub : ({u 2, u 3} : Finset V) ⊆ A := Finset.insert_subset_iff.mpr ⟨h2, Finset.singleton_subset_iff.mpr h3⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hu23] at this; exact this
      exact hno3 A hA2 (by omega) (by simp [h0, h1, h2, h3] at hcut_eq' hcutA ⊢; omega)
    · exact hbr A (by simp [h0, h1, h2, h3] at hcut_eq' hcutA ⊢; omega)
    · exact hbr A (by simp [h0, h1, h2, h3] at hcut_eq' hcutA ⊢; omega)
    · exact hbr A (by simp [h0, h1, h2, h3] at hcut_eq' hcutA ⊢; omega)
  have hdeg' : ∀ x : ↥Cᶜ, deg tail' head' x ≤ 3 := by
    intro x
    have hsum_deg : deg tail' head' x =
        ∑ e : Sum (Fin 2) ↥B, ((if head' e = x then (1 : ℕ) else 0) + (if tail' e = x then 1 else 0)) := by
      unfold deg; simp only [Finset.card_filter, Finset.sum_add_distrib]
    rw [hsum_deg, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hd := deg_in_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) x.2
    rw [Fin.sum_univ_four, hreg x.1] at hd
    have hite_eq : ∀ {a : V} (ha : a ∈ Cᶜ),
        (if (⟨a, ha⟩ : ↥Cᶜ) = x then (1 : ℕ) else 0) = if a = x.1 then 1 else 0 := by
      intro a ha; by_cases h : a = x.1 <;> simp [Subtype.ext_iff, h]
    have hB_same : (∑ d : ↥B, ((if head' (Sum.inr d) = x then (1 : ℕ) else 0) +
        (if tail' (Sum.inr d) = x then 1 else 0))) =
        ∑ d : ↥(innerEdges tail head (Finset.univ.image v)ᶜ), ((if head d.1 = x.1 then (1 : ℕ) else 0) +
        (if tail d.1 = x.1 then 1 else 0)) :=
      Finset.sum_congr rfl (fun d _ => by dsimp only [tail', head']; rw [hite_eq, hite_eq])
    rw [hB_same]
    dsimp only [tail', head']
    rw [hite_eq, hite_eq, hite_eq, hite_eq]
    omega
  obtain ⟨f', hf'⟩ := hmin ↥Cᶜ (Sum (Fin 2) ↥B) tail' head' (Or.inl hcardV') hbr' hdeg'
  rw [isNZFlow5_iff_incSign] at hf'
  let x : Fin 4 → ZMod 5 := ![f' (Sum.inl 0), -f' (Sum.inl 0), f' (Sum.inl 1), -f' (Sum.inl 1)]
  have hx_nz : ∀ i : Fin 4, x i ≠ 0 := by
    intro i; fin_cases i
    · exact hf'.1 (Sum.inl 0)
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 0))
    · exact hf'.1 (Sum.inl 1)
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 1))
  have hx_sum : (∑ i : Fin 4, x i) = 0 := by rw [Fin.sum_univ_four]; simp [x]
  obtain ⟨r, hr0, hr1, hr2⟩ := exists_missed_zmod5_3 0 (x 0) (x 2)
  have hr : ∀ j : Fin 4, (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < j.val), x i) ≠ r := by
    intro j; fin_cases j
    · simp [hr0.symm]
    · have hf1 : Finset.univ.filter (fun i : Fin 4 => i.val < 1) = {0} := by decide
      rw [hf1, Finset.sum_singleton]; exact hr1.symm
    · have hf2 : Finset.univ.filter (fun i : Fin 4 => i.val < 2) = {0, 1} := by decide
      rw [hf2, Finset.sum_pair (by decide)]; simp [x, hr0.symm]
    · have hf3 : Finset.univ.filter (fun i : Fin 4 => i.val < 3) = {0, 1, 2} := by decide
      rw [hf3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have : x 0 + (x 1 + x 2) = x 2 := by simp [x]
      rw [this]; exact hr2.symm
  have hfH : IsPortFlow (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) u x (fun d => f' (Sum.inr d)) := by
    refine ⟨fun d => hf'.1 (Sum.inr d), fun z => ?_⟩
    by_cases hz : z ∈ Cᶜ
    · have hbal := hf'.2 ⟨z, hz⟩
      rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hbal
      have h1 : (∑ d : ↥B, incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d * f' (Sum.inr d)) =
          ∑ d : ↥B, incSign tail' head' ⟨z, hz⟩ (Sum.inr d) * f' (Sum.inr d) :=
        Finset.sum_congr rfl (fun d _ => by simp [incSign, tail', head', Subtype.mk.injEq])
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => u i = z), x i) =
          -(incSign tail' head' ⟨z, hz⟩ (Sum.inl 0) * f' (Sum.inl 0) +
            incSign tail' head' ⟨z, hz⟩ (Sum.inl 1) * f' (Sum.inl 1)) := by
        rw [Finset.sum_filter, Fin.sum_univ_four]
        simp only [incSign, tail', head', Subtype.mk.injEq, x, Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases h0 : u 0 = z <;> by_cases h1 : u 1 = z <;> by_cases h2 : u 2 = z <;> by_cases h3 : u 3 = z <;>
          simp [h0, h1, h2, h3] <;> ring
      rw [h1, h2]; linear_combination hbal
    · have hlhs : (∑ d : ↥B, incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d * f' (Sum.inr d)) = 0 := by
        refine Finset.sum_eq_zero (fun d _ => ?_)
        have ht : tail d.1 ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp d.2).2.1)
        have hh : head d.1 ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp d.2).2.2)
        have h0 : incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d = 0 :=
          incSign_eq_zero_of_ne ht hh
        rw [h0, zero_mul]
      have hrhs : (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => u i = z), x i) = 0 :=
        Finset.sum_eq_zero (fun i hi => (hz ((Finset.mem_filter.mp hi).2 ▸ huC i)).elim)
      rw [hlhs, hrhs]
  exact hno (extend_portFlow_to_cycle hloop (by decide) v hv.1 ce pe u hce_inj hinner_eq hce_spec
    hpe_inj hcut_eq hpe_spec x hx_nz hx_sum r hr (fun d => f' (Sum.inr d)) hfH)

private lemma min_no_5cycle {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges tail head S).card ≠ 3)
    (hnoC3 : ¬ ∃ w : Fin 3 → V, IsCycle tail head 3 (by decide) w)
    (hnoC4 : ¬ ∃ w : Fin 4 → V, IsCycle tail head 4 (by decide) w)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ¬ ∃ v : Fin 5 → V, IsCycle tail head 5 (by decide) v := by
  rintro ⟨v, hv⟩
  have hshort : ∀ m : ℕ, (hm3 : 3 ≤ m) → m < 5 → ¬ ∃ w : Fin m → V, IsCycle tail head m (by omega) w := by
    intro m hm3 hm5
    have : m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl
    · exact hnoC3
    · exact hnoC4
  have ⟨hC5, ce, pe, u, hce_inj, hinner_eq, hce_spec, hpe_inj, hcut_eq, hpe_spec, hu_dist⟩ :=
    cycle_chordless_structure hloop hreg hsimp (by decide : 3 ≤ 5) v hv hshort
  let C : Finset V := Finset.univ.image v
  have hC5' : C.card = 5 := hC5
  let B := innerEdges tail head Cᶜ
  have hu01 : u 0 ≠ u 1 := hu_dist 0 1 (by decide) (by decide)
  have huC : ∀ i : Fin 5, u i ∈ Cᶜ := fun i => Finset.mem_compl.mpr (hpe_spec i).2.2
  let tail' : Sum (Fin 4) ↥B → Option ↥Cᶜ := fun e => match e with
    | Sum.inl 0 => some ⟨u 0, huC 0⟩
    | Sum.inl 1 => none
    | Sum.inl 2 => none
    | Sum.inl 3 => none
    | Sum.inr d => some ⟨tail d.1, (Finset.mem_filter.mp d.2).2.1⟩
  let head' : Sum (Fin 4) ↥B → Option ↥Cᶜ := fun e => match e with
    | Sum.inl 0 => some ⟨u 1, huC 1⟩
    | Sum.inl 1 => some ⟨u 2, huC 2⟩
    | Sum.inl 2 => some ⟨u 3, huC 3⟩
    | Sum.inl 3 => some ⟨u 4, huC 4⟩
    | Sum.inr d => some ⟨head d.1, (Finset.mem_filter.mp d.2).2.2⟩
  have hcardV' : Fintype.card (Option ↥Cᶜ) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]; have := Finset.card_add_card_compl C; omega
  have hbr' : Bridgeless tail' head' := by
    rw [bridgeless_iff_no_cut1] at hbr ⊢
    have hno_none : ∀ U : Finset (Option ↥Cᶜ), (none : Option ↥Cᶜ) ∉ U → (cutEdges tail' head' U).card ≠ 1 := by
      intro U hnoneU hU1
      let A : Finset V := Cᶜ.filter (fun z => ∃ h : z ∈ Cᶜ, (some ⟨z, h⟩ : Option ↥Cᶜ) ∈ U)
      have hAC : A ⊆ Cᶜ := Finset.filter_subset _ _
      have hmemA : ∀ x : ↥Cᶜ, (some x : Option ↥Cᶜ) ∈ U ↔ x.1 ∈ A := by
        intro x; simp only [A, Finset.mem_filter]
        exact ⟨fun h => ⟨x.2, x.2, h⟩, fun ⟨_, _, h⟩ => h⟩
      let m : ℕ := ∑ d : ↥B, if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0
      have hcut_eq' : (cutEdges tail' head' U).card =
          (if (u 0 ∈ A ∧ u 1 ∉ A) ∨ (u 1 ∈ A ∧ u 0 ∉ A) then 1 else 0) +
          (if u 2 ∈ A then 1 else 0) + (if u 3 ∈ A then 1 else 0) + (if u 4 ∈ A then 1 else 0) + m := by
        simp only [cutEdges, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_four,
          tail', head', hmemA, hnoneU, not_false_eq_true, false_and, and_true, false_or, m]
      have hcutA := card_cutEdges_sub_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) hAC
      rw [Fin.sum_univ_five] at hcutA
      change (cutEdges tail head A).card = m + _ at hcutA
      have hAc_ge5 : 5 ≤ Aᶜ.card := by
        have hsub : C ⊆ Aᶜ := fun x hx => Finset.mem_compl.mpr (fun hA => (Finset.mem_compl.mp (hAC hA)) hx)
        have := Finset.card_le_card hsub; omega
      by_cases h01 : u 0 ∈ A ∧ u 1 ∈ A
      · have hA2 : 2 ≤ A.card := by
          have hsub : ({u 0, u 1} : Finset V) ⊆ A :=
            Finset.insert_subset_iff.mpr ⟨h01.1, Finset.singleton_subset_iff.mpr h01.2⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hu01] at this; exact this
        exact hno3 A hA2 (by omega) (by simp [h01.1, h01.2] at hcut_eq' hcutA ⊢; omega)
      · exact hbr A (by by_cases h0 : u 0 ∈ A <;> by_cases h1 : u 1 ∈ A <;> simp_all <;> omega)
    intro U hU1
    by_cases hn : (none : Option ↥Cᶜ) ∈ U
    · exact hno_none Uᶜ (by simp [hn]) (by rw [cutEdges_compl]; exact hU1)
    · exact hno_none U hn hU1
  have hdeg' : ∀ x : Option ↥Cᶜ, deg tail' head' x ≤ 3 := by
    intro x
    have hsum_deg : deg tail' head' x =
        ∑ e : Sum (Fin 4) ↥B, ((if head' e = x then (1 : ℕ) else 0) + (if tail' e = x then 1 else 0)) := by
      unfold deg; simp only [Finset.card_filter, Finset.sum_add_distrib]
    rw [hsum_deg, Fintype.sum_sum_type, Fin.sum_univ_four]
    cases x with
    | none =>
      have hB0 : (∑ d : ↥B, ((if head' (Sum.inr d) = none then (1 : ℕ) else 0) +
          (if tail' (Sum.inr d) = none then 1 else 0))) = 0 := by simp [tail', head']
      simp [tail', head', hB0]
    | some z =>
      have hd := deg_in_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) z.2
      rw [Fin.sum_univ_five, hreg z.1] at hd
      have hite_eq : ∀ {a : V} (ha : a ∈ Cᶜ),
          (if (some ⟨a, ha⟩ : Option ↥Cᶜ) = some z then (1 : ℕ) else 0) = if a = z.1 then 1 else 0 := by
        intro a ha; by_cases h : a = z.1 <;> simp [Option.some.injEq, Subtype.ext_iff, h]
      have hnone_z : (if (none : Option ↥Cᶜ) = some z then (1 : ℕ) else 0) = 0 := by
        rw [if_neg (fun h => by cases h)]
      have hB_same : (∑ d : ↥B, ((if head' (Sum.inr d) = some z then (1 : ℕ) else 0) +
          (if tail' (Sum.inr d) = some z then 1 else 0))) =
          ∑ d : ↥(innerEdges tail head (Finset.univ.image v)ᶜ), ((if head d.1 = z.1 then (1 : ℕ) else 0) +
          (if tail d.1 = z.1 then 1 else 0)) :=
        Finset.sum_congr rfl (fun d _ => by dsimp only [tail', head']; rw [hite_eq, hite_eq])
      rw [hB_same]
      dsimp only [tail', head']
      rw [hite_eq, hite_eq, hite_eq, hite_eq, hite_eq, hnone_z]
      omega
  obtain ⟨f', hf'⟩ := hmin (Option ↥Cᶜ) (Sum (Fin 4) ↥B) tail' head' (Or.inl hcardV') hbr' hdeg'
  rw [isNZFlow5_iff_incSign] at hf'
  let x : Fin 5 → ZMod 5 := ![f' (Sum.inl 0), -f' (Sum.inl 0), -f' (Sum.inl 1), -f' (Sum.inl 2), -f' (Sum.inl 3)]
  have hx_nz : ∀ i : Fin 5, x i ≠ 0 := by
    intro i; fin_cases i
    · exact hf'.1 (Sum.inl 0)
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 0))
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 1))
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 2))
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 3))
  have h234 : x 2 + x 3 + x 4 = 0 := by
    have hnone := hf'.2 none
    rw [Fintype.sum_sum_type, Fin.sum_univ_four] at hnone
    have hB0 : (∑ d : ↥B, incSign tail' head' none (Sum.inr d) * f' (Sum.inr d)) = 0 :=
      Finset.sum_eq_zero (fun d _ => by simp [incSign, tail', head'])
    rw [hB0, add_zero] at hnone
    simp only [incSign, tail', head', reduceCtorEq, ite_false, ite_true, zero_sub, sub_zero] at hnone
    change -f' (Sum.inl 1) + -f' (Sum.inl 2) + -f' (Sum.inl 3) = 0
    linear_combination hnone
  have hx_sum : (∑ i : Fin 5, x i) = 0 := by
    rw [Fin.sum_univ_five]
    have hx01 : x 0 + x 1 = 0 := by simp [x]
    linear_combination hx01 + h234
  obtain ⟨r, hr0, hr1, hr2, hr3⟩ := exists_missed_zmod5_4 0 (x 0) (x 2) (x 2 + x 3)
  have hr : ∀ j : Fin 5, (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < j.val), x i) ≠ r := by
    intro j; fin_cases j
    · simp [hr0.symm]
    · have hf1 : Finset.univ.filter (fun i : Fin 5 => i.val < 1) = {0} := by decide
      rw [hf1, Finset.sum_singleton]; exact hr1.symm
    · have hf2 : Finset.univ.filter (fun i : Fin 5 => i.val < 2) = {0, 1} := by decide
      rw [hf2, Finset.sum_pair (by decide)]; simp [x, hr0.symm]
    · have hf3 : Finset.univ.filter (fun i : Fin 5 => i.val < 3) = {0, 1, 2} := by decide
      rw [hf3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have : x 0 + (x 1 + x 2) = x 2 := by simp [x]
      rw [this]; exact hr2.symm
    · have hf4 : Finset.univ.filter (fun i : Fin 5 => i.val < 4) = {0, 1, 2, 3} := by decide
      rw [hf4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have : x 0 + (x 1 + (x 2 + x 3)) = x 2 + x 3 := by simp [x]
      rw [this]; exact hr3.symm
  have hfH : IsPortFlow (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) u x (fun d => f' (Sum.inr d)) := by
    refine ⟨fun d => hf'.1 (Sum.inr d), fun z => ?_⟩
    by_cases hz : z ∈ Cᶜ
    · have hbal := hf'.2 (some ⟨z, hz⟩)
      rw [Fintype.sum_sum_type, Fin.sum_univ_four] at hbal
      have h1 : (∑ d : ↥B, incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d * f' (Sum.inr d)) =
          ∑ d : ↥B, incSign tail' head' (some ⟨z, hz⟩) (Sum.inr d) * f' (Sum.inr d) :=
        Finset.sum_congr rfl (fun d _ => by simp [incSign, tail', head', Option.some.injEq, Subtype.mk.injEq])
      have hne_n : (none : Option ↥Cᶜ) ≠ some ⟨z, hz⟩ := fun h => by cases h
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => u i = z), x i) =
          -(incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 0) * f' (Sum.inl 0) +
            incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 1) * f' (Sum.inl 1) +
            incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 2) * f' (Sum.inl 2) +
            incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 3) * f' (Sum.inl 3)) := by
        rw [Finset.sum_filter, Fin.sum_univ_five]
        simp only [incSign, tail', head', Option.some.injEq, Subtype.mk.injEq, hne_n, ite_false,
          sub_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases h0 : u 0 = z <;> by_cases h1 : u 1 = z <;> by_cases h2 : u 2 = z <;>
          by_cases h3 : u 3 = z <;> by_cases h4 : u 4 = z <;> simp [h0, h1, h2, h3, h4] <;> ring
      rw [h1, h2]; linear_combination hbal
    · have hlhs : (∑ d : ↥B, incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d * f' (Sum.inr d)) = 0 := by
        refine Finset.sum_eq_zero (fun d _ => ?_)
        have ht : tail d.1 ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp d.2).2.1)
        have hh : head d.1 ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp d.2).2.2)
        have h0 : incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d = 0 :=
          incSign_eq_zero_of_ne ht hh
        rw [h0, zero_mul]
      have hrhs : (∑ i ∈ Finset.univ.filter (fun i : Fin 5 => u i = z), x i) = 0 :=
        Finset.sum_eq_zero (fun i hi => (hz ((Finset.mem_filter.mp hi).2 ▸ huC i)).elim)
      rw [hlhs, hrhs]
  exact hno (extend_portFlow_to_cycle hloop (by decide) v hv.1 ce pe u hce_inj hinner_eq hce_spec
    hpe_inj hcut_eq hpe_spec x hx_nz hx_sum r hr (fun d => f' (Sum.inr d)) hfH)

private lemma min_no_6cycle {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges tail head S).card ≠ 3)
    (hnoC3 : ¬ ∃ w : Fin 3 → V, IsCycle tail head 3 (by decide) w)
    (hnoC4 : ¬ ∃ w : Fin 4 → V, IsCycle tail head 4 (by decide) w)
    (hnoC5 : ¬ ∃ w : Fin 5 → V, IsCycle tail head 5 (by decide) w)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ¬ ∃ v : Fin 6 → V, IsCycle tail head 6 (by decide) v := by
  rintro ⟨v, hv⟩
  have hshort : ∀ m : ℕ, (hm3 : 3 ≤ m) → m < 6 → ¬ ∃ w : Fin m → V, IsCycle tail head m (by omega) w := by
    intro m hm3 hm6
    have : m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases this with rfl | rfl | rfl
    · exact hnoC3
    · exact hnoC4
    · exact hnoC5
  have ⟨hC6, ce, pe, u, hce_inj, hinner_eq, hce_spec, hpe_inj, hcut_eq, hpe_spec, hu_dist⟩ :=
    cycle_chordless_structure hloop hreg hsimp (by decide : 3 ≤ 6) v hv hshort
  let C : Finset V := Finset.univ.image v
  have hC6' : C.card = 6 := hC6
  let B := innerEdges tail head Cᶜ
  have hu01 : u 0 ≠ u 1 := hu_dist 0 1 (by decide) (by decide)
  have hu23 : u 2 ≠ u 3 := hu_dist 2 3 (by decide) (by decide)
  have hu45 : u 4 ≠ u 5 := hu_dist 4 5 (by decide) (by decide)
  have huC : ∀ i : Fin 6, u i ∈ Cᶜ := fun i => Finset.mem_compl.mpr (hpe_spec i).2.2
  let tail' : Sum (Fin 3) ↥B → ↥Cᶜ := fun e => match e with
    | Sum.inl 0 => ⟨u 0, huC 0⟩
    | Sum.inl 1 => ⟨u 2, huC 2⟩
    | Sum.inl 2 => ⟨u 4, huC 4⟩
    | Sum.inr d => ⟨tail d.1, (Finset.mem_filter.mp d.2).2.1⟩
  let head' : Sum (Fin 3) ↥B → ↥Cᶜ := fun e => match e with
    | Sum.inl 0 => ⟨u 1, huC 1⟩
    | Sum.inl 1 => ⟨u 3, huC 3⟩
    | Sum.inl 2 => ⟨u 5, huC 5⟩
    | Sum.inr d => ⟨head d.1, (Finset.mem_filter.mp d.2).2.2⟩
  have hcardV' : Fintype.card ↥Cᶜ < Fintype.card V := by
    rw [Fintype.card_coe]; have := Finset.card_add_card_compl C; omega
  have hbr' : Bridgeless tail' head' := by
    rw [bridgeless_iff_no_cut1] at hbr ⊢
    intro S' hcard1
    let A : Finset V := S'.image Subtype.val
    have hAC : A ⊆ Cᶜ := fun x hx => by rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hmemA : ∀ x : ↥Cᶜ, x ∈ S' ↔ x.1 ∈ A := by
      intro x; simp only [A, Finset.mem_image]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy⟩
    let m : ℕ := ∑ d : ↥B, if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0
    have hcut_eq' : (cutEdges tail' head' S').card =
        (if (u 0 ∈ A ∧ u 1 ∉ A) ∨ (u 1 ∈ A ∧ u 0 ∉ A) then 1 else 0) +
        (if (u 2 ∈ A ∧ u 3 ∉ A) ∨ (u 3 ∈ A ∧ u 2 ∉ A) then 1 else 0) +
        (if (u 4 ∈ A ∧ u 5 ∉ A) ∨ (u 5 ∈ A ∧ u 4 ∉ A) then 1 else 0) + m := by
      simp only [cutEdges, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_three, tail', head', hmemA, m]
    have hside_contra : ∀ (X : Finset V), X ⊆ Cᶜ →
        (∑ d : ↥B, if (tail d.1 ∈ X ∧ head d.1 ∉ X) ∨ (head d.1 ∈ X ∧ tail d.1 ∉ X) then (1 : ℕ) else 0) +
        (if (u 0 ∈ X ∧ u 1 ∉ X) ∨ (u 1 ∈ X ∧ u 0 ∉ X) then 1 else 0) +
        (if (u 2 ∈ X ∧ u 3 ∉ X) ∨ (u 3 ∈ X ∧ u 2 ∉ X) then 1 else 0) +
        (if (u 4 ∈ X ∧ u 5 ∉ X) ∨ (u 5 ∈ X ∧ u 4 ∉ X) then 1 else 0) = 1 →
        (if u 0 ∈ X ∧ u 1 ∈ X then (1 : ℕ) else 0) +
        (if u 2 ∈ X ∧ u 3 ∈ X then 1 else 0) +
        (if u 4 ∈ X ∧ u 5 ∈ X then 1 else 0) ≤ 1 → False := by
      intro X hXC h1 hp
      have hcutX := card_cutEdges_sub_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) hXC
      rw [Fin.sum_univ_six] at hcutX
      change (cutEdges tail head X).card =
        (∑ d : ↥B, if (tail d.1 ∈ X ∧ head d.1 ∉ X) ∨ (head d.1 ∈ X ∧ tail d.1 ∉ X) then (1 : ℕ) else 0) + _ at hcutX
      have hXc_ge6 : 6 ≤ Xᶜ.card := by
        have hsub : C ⊆ Xᶜ := fun x hx => Finset.mem_compl.mpr (fun hX => (Finset.mem_compl.mp (hXC hX)) hx)
        have := Finset.card_le_card hsub; omega
      have hpair_sum : ∀ (a b : V), (if a ∈ X then (1 : ℕ) else 0) + (if b ∈ X then 1 else 0) =
          (if (a ∈ X ∧ b ∉ X) ∨ (b ∈ X ∧ a ∉ X) then 1 else 0) + 2 * (if a ∈ X ∧ b ∈ X then 1 else 0) := by
        intro a b; by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [ha, hb]
      have hp01 := hpair_sum (u 0) (u 1)
      have hp23 := hpair_sum (u 2) (u 3)
      have hp45 := hpair_sum (u 4) (u 5)
      by_cases hp0 : (if u 0 ∈ X ∧ u 1 ∈ X then (1 : ℕ) else 0) +
          (if u 2 ∈ X ∧ u 3 ∈ X then 1 else 0) + (if u 4 ∈ X ∧ u 5 ∈ X then 1 else 0) = 0
      · exact hbr X (by omega)
      · have hX2 : 2 ≤ X.card := by
          have hex : (u 0 ∈ X ∧ u 1 ∈ X) ∨ (u 2 ∈ X ∧ u 3 ∈ X) ∨ (u 4 ∈ X ∧ u 5 ∈ X) := by
            by_cases h0 : u 0 ∈ X ∧ u 1 ∈ X
            · exact Or.inl h0
            · by_cases h2 : u 2 ∈ X ∧ u 3 ∈ X
              · exact Or.inr (Or.inl h2)
              · by_cases h4 : u 4 ∈ X ∧ u 5 ∈ X
                · exact Or.inr (Or.inr h4)
                · exfalso; simp [h0, h2, h4] at hp0
          rcases hex with ⟨h0, h1'⟩ | ⟨h2, h3'⟩ | ⟨h4, h5'⟩
          · have hsub : ({u 0, u 1} : Finset V) ⊆ X := Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1'⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu01] at this; exact this
          · have hsub : ({u 2, u 3} : Finset V) ⊆ X := Finset.insert_subset_iff.mpr ⟨h2, Finset.singleton_subset_iff.mpr h3'⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu23] at this; exact this
          · have hsub : ({u 4, u 5} : Finset V) ⊆ X := Finset.insert_subset_iff.mpr ⟨h4, Finset.singleton_subset_iff.mpr h5'⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu45] at this; exact this
        exact hno3 X hX2 (by omega) (by omega)
    by_cases hpA : (if u 0 ∈ A ∧ u 1 ∈ A then (1 : ℕ) else 0) +
        (if u 2 ∈ A ∧ u 3 ∈ A then 1 else 0) + (if u 4 ∈ A ∧ u 5 ∈ A then 1 else 0) ≤ 1
    · exact hside_contra A hAC (by omega) hpA
    · let A' : Finset V := Cᶜ \ A
      have hA'C : A' ⊆ Cᶜ := Finset.sdiff_subset
      have hmemA' : ∀ x ∈ Cᶜ, x ∈ A' ↔ x ∉ A := fun x hx => by simp [A', hx]
      have hm_eq' : (∑ d : ↥B, if (tail d.1 ∈ A' ∧ head d.1 ∉ A') ∨ (head d.1 ∈ A' ∧ tail d.1 ∉ A') then (1 : ℕ) else 0) = m := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        have ht := hmemA' (tail d.1) (Finset.mem_filter.mp d.2).2.1
        have hh := hmemA' (head d.1) (Finset.mem_filter.mp d.2).2.2
        by_cases h1 : tail d.1 ∈ A <;> by_cases h2 : head d.1 ∈ A <;> simp [ht, hh, h1, h2]
      refine hside_contra A' hA'C ?_ ?_
      · simp only [hm_eq', hmemA' _ (huC 0), hmemA' _ (huC 1), hmemA' _ (huC 2), hmemA' _ (huC 3),
          hmemA' _ (huC 4), hmemA' _ (huC 5)]
        have hfl : ∀ a b : V, (if (a ∉ A ∧ ¬ b ∉ A) ∨ (b ∉ A ∧ ¬ a ∉ A) then (1 : ℕ) else 0) =
            if (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) then 1 else 0 := fun a b => by
          by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]
        rw [hfl (u 0) (u 1), hfl (u 2) (u 3), hfl (u 4) (u 5)]
        omega
      · simp only [hmemA' _ (huC 0), hmemA' _ (huC 1), hmemA' _ (huC 2), hmemA' _ (huC 3),
          hmemA' _ (huC 4), hmemA' _ (huC 5)]
        have hcp : ∀ a b : V, (if a ∉ A ∧ b ∉ A then (1 : ℕ) else 0) + (if a ∈ A ∧ b ∈ A then 1 else 0) +
            (if (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) then 1 else 0) = 1 := fun a b => by
          by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]
        have h01 := hcp (u 0) (u 1)
        have h23 := hcp (u 2) (u 3)
        have h45 := hcp (u 4) (u 5)
        omega
  have hdeg' : ∀ x : ↥Cᶜ, deg tail' head' x ≤ 3 := by
    intro x
    have hsum_deg : deg tail' head' x =
        ∑ e : Sum (Fin 3) ↥B, ((if head' e = x then (1 : ℕ) else 0) + (if tail' e = x then 1 else 0)) := by
      unfold deg; simp only [Finset.card_filter, Finset.sum_add_distrib]
    rw [hsum_deg, Fintype.sum_sum_type, Fin.sum_univ_three]
    have hd := deg_in_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) x.2
    rw [Fin.sum_univ_six, hreg x.1] at hd
    have hite_eq : ∀ {a : V} (ha : a ∈ Cᶜ),
        (if (⟨a, ha⟩ : ↥Cᶜ) = x then (1 : ℕ) else 0) = if a = x.1 then 1 else 0 := by
      intro a ha; by_cases h : a = x.1 <;> simp [Subtype.ext_iff, h]
    have hB_same : (∑ d : ↥B, ((if head' (Sum.inr d) = x then (1 : ℕ) else 0) +
        (if tail' (Sum.inr d) = x then 1 else 0))) =
        ∑ d : ↥(innerEdges tail head (Finset.univ.image v)ᶜ), ((if head d.1 = x.1 then (1 : ℕ) else 0) +
        (if tail d.1 = x.1 then 1 else 0)) :=
      Finset.sum_congr rfl (fun d _ => by dsimp only [tail', head']; rw [hite_eq, hite_eq])
    rw [hB_same]
    dsimp only [tail', head']
    rw [hite_eq, hite_eq, hite_eq, hite_eq, hite_eq, hite_eq]
    omega
  obtain ⟨f', hf'⟩ := hmin ↥Cᶜ (Sum (Fin 3) ↥B) tail' head' (Or.inl hcardV') hbr' hdeg'
  rw [isNZFlow5_iff_incSign] at hf'
  let x : Fin 6 → ZMod 5 := ![f' (Sum.inl 0), -f' (Sum.inl 0), f' (Sum.inl 1), -f' (Sum.inl 1),
    f' (Sum.inl 2), -f' (Sum.inl 2)]
  have hx_nz : ∀ i : Fin 6, x i ≠ 0 := by
    intro i; fin_cases i
    · exact hf'.1 (Sum.inl 0)
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 0))
    · exact hf'.1 (Sum.inl 1)
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 1))
    · exact hf'.1 (Sum.inl 2)
    · exact neg_ne_zero.mpr (hf'.1 (Sum.inl 2))
  have hx_sum : (∑ i : Fin 6, x i) = 0 := by rw [Fin.sum_univ_six]; simp [x]
  obtain ⟨r, hr0, hr1, hr2, hr3⟩ := exists_missed_zmod5_4 0 (x 0) (x 2) (x 4)
  have hr : ∀ j : Fin 6, (∑ i ∈ Finset.univ.filter (fun i : Fin 6 => i.val < j.val), x i) ≠ r := by
    intro j; fin_cases j
    · simp [hr0.symm]
    · have hf1 : Finset.univ.filter (fun i : Fin 6 => i.val < 1) = {0} := by decide
      rw [hf1, Finset.sum_singleton]; exact hr1.symm
    · have hf2 : Finset.univ.filter (fun i : Fin 6 => i.val < 2) = {0, 1} := by decide
      rw [hf2, Finset.sum_pair (by decide)]; simp [x, hr0.symm]
    · have hf3 : Finset.univ.filter (fun i : Fin 6 => i.val < 3) = {0, 1, 2} := by decide
      rw [hf3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have : x 0 + (x 1 + x 2) = x 2 := by simp [x]
      rw [this]; exact hr2.symm
    · have hf4 : Finset.univ.filter (fun i : Fin 6 => i.val < 4) = {0, 1, 2, 3} := by decide
      rw [hf4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have : x 0 + (x 1 + (x 2 + x 3)) = 0 := by simp [x]
      rw [this]; exact hr0.symm
    · have hf5 : Finset.univ.filter (fun i : Fin 6 => i.val < 5) = {0, 1, 2, 3, 4} := by decide
      rw [hf5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have : x 0 + (x 1 + (x 2 + (x 3 + x 4))) = x 4 := by simp [x]
      rw [this]; exact hr3.symm
  have hfH : IsPortFlow (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) u x (fun d => f' (Sum.inr d)) := by
    refine ⟨fun d => hf'.1 (Sum.inr d), fun z => ?_⟩
    by_cases hz : z ∈ Cᶜ
    · have hbal := hf'.2 ⟨z, hz⟩
      rw [Fintype.sum_sum_type, Fin.sum_univ_three] at hbal
      have h1 : (∑ d : ↥B, incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d * f' (Sum.inr d)) =
          ∑ d : ↥B, incSign tail' head' ⟨z, hz⟩ (Sum.inr d) * f' (Sum.inr d) :=
        Finset.sum_congr rfl (fun d _ => by simp [incSign, tail', head', Subtype.mk.injEq])
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 6 => u i = z), x i) =
          -(incSign tail' head' ⟨z, hz⟩ (Sum.inl 0) * f' (Sum.inl 0) +
            incSign tail' head' ⟨z, hz⟩ (Sum.inl 1) * f' (Sum.inl 1) +
            incSign tail' head' ⟨z, hz⟩ (Sum.inl 2) * f' (Sum.inl 2)) := by
        rw [Finset.sum_filter, Fin.sum_univ_six]
        have hp : ∀ (a b : V) (ha : a ∈ Cᶜ) (hb : b ∈ Cᶜ) (c : ZMod 5),
            (if a = z then c else 0) + (if b = z then -c else 0) =
            -((if (⟨b, hb⟩ : ↥Cᶜ) = ⟨z, hz⟩ then (1 : ZMod 5) else 0) -
              (if (⟨a, ha⟩ : ↥Cᶜ) = ⟨z, hz⟩ then 1 else 0)) * c := by
          intro a b ha hb c
          simp only [Subtype.mk.injEq]
          by_cases h1 : a = z <;> by_cases h2 : b = z <;> simp [h1, h2]
        have h01 := hp (u 0) (u 1) (huC 0) (huC 1) (f' (Sum.inl 0))
        have h23 := hp (u 2) (u 3) (huC 2) (huC 3) (f' (Sum.inl 1))
        have h45 := hp (u 4) (u 5) (huC 4) (huC 5) (f' (Sum.inl 2))
        have hx0 : x 0 = f' (Sum.inl 0) := rfl
        have hx1 : x 1 = -f' (Sum.inl 0) := rfl
        have hx2 : x 2 = f' (Sum.inl 1) := rfl
        have hx3 : x 3 = -f' (Sum.inl 1) := rfl
        have hx4 : x 4 = f' (Sum.inl 2) := rfl
        have hx5 : x 5 = -f' (Sum.inl 2) := rfl
        rw [hx0, hx1, hx2, hx3, hx4, hx5]
        dsimp only [incSign, tail', head']
        linear_combination h01 + h23 + h45
      rw [h1, h2]; linear_combination hbal
    · have hlhs : (∑ d : ↥B, incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d * f' (Sum.inr d)) = 0 := by
        refine Finset.sum_eq_zero (fun d _ => ?_)
        have ht : tail d.1 ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp d.2).2.1)
        have hh : head d.1 ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp d.2).2.2)
        have h0 : incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d = 0 :=
          incSign_eq_zero_of_ne ht hh
        rw [h0, zero_mul]
      have hrhs : (∑ i ∈ Finset.univ.filter (fun i : Fin 6 => u i = z), x i) = 0 :=
        Finset.sum_eq_zero (fun i hi => (hz ((Finset.mem_filter.mp hi).2 ▸ huC i)).elim)
      rw [hlhs, hrhs]
  exact hno (extend_portFlow_to_cycle hloop (by decide) v hv.1 ce pe u hce_inj hinner_eq hce_spec
    hpe_inj hcut_eq hpe_spec x hx_nz hx_sum r hr (fun d => f' (Sum.inr d)) hfH)

private lemma card_cutEdges_arc7 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {v : Fin 7 → V} (hv_inj : Function.Injective v)
    {ce pe : Fin 7 → E} {u : Fin 7 → V}
    (hce_inj : Function.Injective ce)
    (hinner_eq : innerEdges tail head (Finset.univ.image v) = Finset.univ.image ce)
    (hce_spec : ∀ i : Fin 7,
      (tail (ce i) = v i ∧ head (ce i) = v (nextMod (by decide) i)) ∨
      (tail (ce i) = v (nextMod (by decide) i) ∧ head (ce i) = v i))
    (hpe_inj : Function.Injective pe)
    (hcut_eq : cutEdges tail head (Finset.univ.image v) = Finset.univ.image pe)
    (hpe_spec : ∀ i : Fin 7,
      inEnd tail head (Finset.univ.image v) (pe i) = v i ∧
      outEnd tail head (Finset.univ.image v) (pe i) = u i ∧ u i ∉ Finset.univ.image v)
    {A : Finset V} (hAC : A ⊆ (Finset.univ.image v)ᶜ)
    (h34 : u 3 ∈ A ∧ u 4 ∈ A) (h56 : u 5 ∈ A ∧ u 6 ∈ A) :
    let S' : Finset V := A ∪ ({v 3, v 4, v 5, v 6} : Finset V)
    2 ≤ S'.card ∧ 2 ≤ S'ᶜ.card ∧
    (cutEdges tail head S').card =
      2 + (∑ d : ↥(innerEdges tail head (Finset.univ.image v)ᶜ),
            if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0) +
      (if u 0 ∈ A then 1 else 0) + (if u 1 ∈ A then 1 else 0) + (if u 2 ∈ A then 1 else 0) := by
  let C : Finset V := Finset.univ.image v
  let Arc : Finset V := {v 3, v 4, v 5, v 6}
  intro S'
  have hv_notA : ∀ i : Fin 7, v i ∉ A := fun i h =>
    (Finset.mem_compl.mp (hAC h)) (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hv_mem_S' : ∀ i : Fin 7, v i ∈ S' ↔ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    intro i
    simp only [S', Arc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hv_notA i, false_or]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (hv_inj h)
      · exact Or.inr (Or.inl (hv_inj h))
      · exact Or.inr (Or.inr (Or.inl (hv_inj h)))
      · exact Or.inr (Or.inr (Or.inr (hv_inj h)))
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hS'2 : 2 ≤ S'.card := by
    have hsub : ({v 3, v 4} : Finset V) ⊆ S' :=
      Finset.insert_subset_iff.mpr ⟨(hv_mem_S' 3).mpr (Or.inl rfl),
        Finset.singleton_subset_iff.mpr ((hv_mem_S' 4).mpr (Or.inr (Or.inl rfl)))⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by have := hv_inj h; omega)] at this
    exact this
  have hS'c2 : 2 ≤ S'ᶜ.card := by
    have hsub : ({v 0, v 1} : Finset V) ⊆ S'ᶜ := by
      refine Finset.insert_subset_iff.mpr ⟨Finset.mem_compl.mpr ?_,
        Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr ?_)⟩
      · rw [hv_mem_S' 0]; decide
      · rw [hv_mem_S' 1]; decide
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by have := hv_inj h; omega)] at this
    exact this
  refine ⟨hS'2, hS'c2, ?_⟩
  let IC := innerEdges tail head C
  let B := innerEdges tail head Cᶜ
  let D := cutEdges tail head C
  have hdisjAB : Disjoint IC B := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
  have hdisjAD : Disjoint IC D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hh⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hhn⟩ | ⟨_, htn⟩
    · exact hhn hh
    · exact htn ht
  have hdisjBD : Disjoint B D := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have htn : tail e ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp h1).2.1
    have hhn : head e ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp h1).2.2
    rcases (Finset.mem_filter.mp h2).2 with ⟨ht, _⟩ | ⟨hh, _⟩
    · exact htn ht
    · exact hhn hh
  have hunion : IC ∪ B ∪ D = Finset.univ := by
    ext e
    simp only [IC, B, D, innerEdges, cutEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_compl, iff_true]
    by_cases ht : tail e ∈ C <;> by_cases hh : head e ∈ C
    · exact Or.inl (Or.inl ⟨ht, hh⟩)
    · exact Or.inr (Or.inl ⟨ht, hh⟩)
    · exact Or.inr (Or.inr ⟨hh, ht⟩)
    · exact Or.inl (Or.inr ⟨ht, hh⟩)
  simp only [cutEdges, Finset.card_filter]
  rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAD, hdisjBD⟩),
    Finset.sum_union hdisjAB]
  have hIC_val : (∑ e ∈ IC, if (tail e ∈ S' ∧ head e ∉ S') ∨ (head e ∈ S' ∧ tail e ∉ S') then (1 : ℕ) else 0) = 2 := by
    rw [show IC = Finset.univ.image ce from hinner_eq, Finset.sum_image (fun a _ b _ h => hce_inj h),
      Fin.sum_univ_seven]
    have hstep : ∀ i : Fin 7,
        (if (tail (ce i) ∈ S' ∧ head (ce i) ∉ S') ∨ (head (ce i) ∈ S' ∧ tail (ce i) ∉ S') then (1 : ℕ) else 0) =
        if (v i ∈ S' ∧ v (nextMod (by decide) i) ∉ S') ∨ (v (nextMod (by decide) i) ∈ S' ∧ v i ∉ S') then 1 else 0 := by
      intro i; rcases hce_spec i with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, or_comm]
    simp_rw [hstep, hv_mem_S']
    decide
  have hB_val : (∑ e ∈ B, if (tail e ∈ S' ∧ head e ∉ S') ∨ (head e ∈ S' ∧ tail e ∉ S') then (1 : ℕ) else 0) =
      ∑ d : ↥(innerEdges tail head (Finset.univ.image v)ᶜ),
        if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0 := by
    rw [← Finset.sum_coe_sort B]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have htn : tail d.1 ∉ ({v 3, v 4, v 5, v 6} : Finset V) := fun h => by
      have hC : tail d.1 ∈ C := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h <;> rw [h] <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _)
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp d.2).2.1) hC
    have hhn : head d.1 ∉ ({v 3, v 4, v 5, v 6} : Finset V) := fun h => by
      have hC : head d.1 ∈ C := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h <;> rw [h] <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _)
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp d.2).2.2) hC
    have htS : tail d.1 ∈ S' ↔ tail d.1 ∈ A := by simp only [S', Finset.mem_union, htn, or_false]
    have hhS : head d.1 ∈ S' ↔ head d.1 ∈ A := by simp only [S', Finset.mem_union, hhn, or_false]
    simp [htS, hhS]
  have hD_val : (∑ e ∈ D, if (tail e ∈ S' ∧ head e ∉ S') ∨ (head e ∈ S' ∧ tail e ∉ S') then (1 : ℕ) else 0) =
      (if u 0 ∈ A then 1 else 0) + (if u 1 ∈ A then 1 else 0) + (if u 2 ∈ A then 1 else 0) := by
    rw [show D = Finset.univ.image pe from hcut_eq, Finset.sum_image (fun a _ b _ h => hpe_inj h),
      Fin.sum_univ_seven]
    have hterm : ∀ i : Fin 7,
        (if (tail (pe i) ∈ S' ∧ head (pe i) ∉ S') ∨ (head (pe i) ∈ S' ∧ tail (pe i) ∉ S') then (1 : ℕ) else 0) =
        if (v i ∈ S' ∧ u i ∉ A) ∨ (u i ∈ A ∧ v i ∉ S') then 1 else 0 := by
      intro i
      have hmem : pe i ∈ cutEdges tail head C := hcut_eq ▸ Finset.mem_image_of_mem pe (Finset.mem_univ i)
      have hspec := cut_ends_spec hmem
      rw [(hpe_spec i).1, (hpe_spec i).2.1] at hspec
      have hu_notArc : u i ∉ ({v 3, v 4, v 5, v 6} : Finset V) := fun h => (hpe_spec i).2.2 (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h <;> rw [h] <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _))
      have huS' : u i ∈ S' ↔ u i ∈ A := by simp only [S', Finset.mem_union, hu_notArc, or_false]
      rcases hspec.2.2.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, huS', or_comm]
    simp_rw [hterm, hv_mem_S']
    simp [h34.1, h34.2, h56.1, h56.2]
  rw [hIC_val, hB_val, hD_val]
  omega

private lemma min_no_7cycle {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hbr : Bridgeless tail head) (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges tail head S).card ≠ 3)
    (hnoC3 : ¬ ∃ w : Fin 3 → V, IsCycle tail head 3 (by decide) w)
    (hnoC4 : ¬ ∃ w : Fin 4 → V, IsCycle tail head 4 (by decide) w)
    (hnoC5 : ¬ ∃ w : Fin 5 → V, IsCycle tail head 5 (by decide) w)
    (hnoC6 : ¬ ∃ w : Fin 6 → V, IsCycle tail head 6 (by decide) w)
    (hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E))
    (hno : ¬ ∃ f : E → ZMod 5, IsNZFlow5 tail head f) :
    ¬ ∃ v : Fin 7 → V, IsCycle tail head 7 (by decide) v := by
  rintro ⟨v, hv⟩
  have hshort : ∀ m : ℕ, (hm3 : 3 ≤ m) → m < 7 → ¬ ∃ w : Fin m → V, IsCycle tail head m (by omega) w := by
    intro m hm3 hm7
    have : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact hnoC3
    · exact hnoC4
    · exact hnoC5
    · exact hnoC6
  have ⟨hC7, ce, pe, u, hce_inj, hinner_eq, hce_spec, hpe_inj, hcut_eq, hpe_spec, hu_dist⟩ :=
    cycle_chordless_structure hloop hreg hsimp (by decide : 3 ≤ 7) v hv hshort
  let C : Finset V := Finset.univ.image v
  have hC7' : C.card = 7 := hC7
  let B := innerEdges tail head Cᶜ
  have hu34 : u 3 ≠ u 4 := hu_dist 3 4 (by decide) (by decide)
  have hu56 : u 5 ≠ u 6 := hu_dist 5 6 (by decide) (by decide)
  have huC : ∀ i : Fin 7, u i ∈ Cᶜ := fun i => Finset.mem_compl.mpr (hpe_spec i).2.2
  -- Build the `(3, 2, 2)` reduced graph `G'` on `Option ↥Cᶜ` (`|V'| = |V| - 6 < |V|`).
  let tail' : Sum (Fin 5) ↥B → Option ↥Cᶜ := fun e => match e with
    | Sum.inl 0 => none
    | Sum.inl 1 => none
    | Sum.inl 2 => none
    | Sum.inl 3 => some ⟨u 3, huC 3⟩
    | Sum.inl 4 => some ⟨u 5, huC 5⟩
    | Sum.inr d => some ⟨tail d.1, (Finset.mem_filter.mp d.2).2.1⟩
  let head' : Sum (Fin 5) ↥B → Option ↥Cᶜ := fun e => match e with
    | Sum.inl 0 => some ⟨u 0, huC 0⟩
    | Sum.inl 1 => some ⟨u 1, huC 1⟩
    | Sum.inl 2 => some ⟨u 2, huC 2⟩
    | Sum.inl 3 => some ⟨u 4, huC 4⟩
    | Sum.inl 4 => some ⟨u 6, huC 6⟩
    | Sum.inr d => some ⟨head d.1, (Finset.mem_filter.mp d.2).2.2⟩
  have hcardV' : Fintype.card (Option ↥Cᶜ) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_coe]; have := Finset.card_add_card_compl C; omega
  have hbr' : Bridgeless tail' head' := by
    rw [bridgeless_iff_no_cut1] at hbr ⊢
    have hno_none : ∀ U : Finset (Option ↥Cᶜ), (none : Option ↥Cᶜ) ∉ U → (cutEdges tail' head' U).card ≠ 1 := by
      intro U hnoneU hU1
      let A : Finset V := Cᶜ.filter (fun z => ∃ h : z ∈ Cᶜ, (some ⟨z, h⟩ : Option ↥Cᶜ) ∈ U)
      have hAC : A ⊆ Cᶜ := Finset.filter_subset _ _
      have hmemA : ∀ x : ↥Cᶜ, (some x : Option ↥Cᶜ) ∈ U ↔ x.1 ∈ A := by
        intro x; simp only [A, Finset.mem_filter]
        exact ⟨fun h => ⟨x.2, x.2, h⟩, fun ⟨_, _, h⟩ => h⟩
      let m : ℕ := ∑ d : ↥B, if (tail d.1 ∈ A ∧ head d.1 ∉ A) ∨ (head d.1 ∈ A ∧ tail d.1 ∉ A) then 1 else 0
      have hcut_eq' : (cutEdges tail' head' U).card =
          (if u 0 ∈ A then 1 else 0) + (if u 1 ∈ A then 1 else 0) + (if u 2 ∈ A then 1 else 0) +
          (if (u 3 ∈ A ∧ u 4 ∉ A) ∨ (u 4 ∈ A ∧ u 3 ∉ A) then 1 else 0) +
          (if (u 5 ∈ A ∧ u 6 ∉ A) ∨ (u 6 ∈ A ∧ u 5 ∉ A) then 1 else 0) + m := by
        simp only [cutEdges, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_five,
          tail', head', hmemA, hnoneU, not_false_eq_true, false_and, and_true, false_or, m]
      have hcutA := card_cutEdges_sub_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) hAC
      rw [Fin.sum_univ_seven] at hcutA
      change (cutEdges tail head A).card = m + _ at hcutA
      have hAc_ge7 : 7 ≤ Aᶜ.card := by
        have hsub : C ⊆ Aᶜ := fun x hx => Finset.mem_compl.mpr (fun hA => (Finset.mem_compl.mp (hAC hA)) hx)
        have := Finset.card_le_card hsub; omega
      have hpair_sum : ∀ (a b : V), (if a ∈ A then (1 : ℕ) else 0) + (if b ∈ A then 1 else 0) =
          (if (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) then 1 else 0) + 2 * (if a ∈ A ∧ b ∈ A then 1 else 0) := by
        intro a b; by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]
      have hp34 := hpair_sum (u 3) (u 4)
      have hp56 := hpair_sum (u 5) (u 6)
      by_cases h34 : u 3 ∈ A ∧ u 4 ∈ A
      · by_cases h56 : u 5 ∈ A ∧ u 6 ∈ A
        · have ⟨hS'2, hS'c2, hcutS'⟩ :=
            card_cutEdges_arc7 hv.1 hce_inj hinner_eq hce_spec hpe_inj hcut_eq hpe_spec hAC h34 h56
          change (cutEdges tail head (A ∪ {v 3, v 4, v 5, v 6})).card =
            2 + m + (if u 0 ∈ A then 1 else 0) + (if u 1 ∈ A then 1 else 0) + (if u 2 ∈ A then 1 else 0) at hcutS'
          simp [h34.1, h34.2, h56.1, h56.2] at hcut_eq'
          exact hno3 (A ∪ {v 3, v 4, v 5, v 6}) hS'2 hS'c2 (by omega)
        · -- `p = 1`: `u 3, u 4 ∈ A`, not both `u 5, u 6` in `A`.
          have hA2 : 2 ≤ A.card := by
            have hsub : ({u 3, u 4} : Finset V) ⊆ A :=
              Finset.insert_subset_iff.mpr ⟨h34.1, Finset.singleton_subset_iff.mpr h34.2⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu34] at this; exact this
          exact hno3 A hA2 (by omega) (by simp [h34, h56] at hcut_eq' hcutA hp34 hp56 ⊢; omega)
      · by_cases h56 : u 5 ∈ A ∧ u 6 ∈ A
        · -- `p = 1`: `u 5, u 6 ∈ A`, not both `u 3, u 4` in `A`.
          have hA2 : 2 ≤ A.card := by
            have hsub : ({u 5, u 6} : Finset V) ⊆ A :=
              Finset.insert_subset_iff.mpr ⟨h56.1, Finset.singleton_subset_iff.mpr h56.2⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu56] at this; exact this
          exact hno3 A hA2 (by omega) (by simp [h34, h56] at hcut_eq' hcutA hp34 hp56 ⊢; omega)
        · -- `p = 0`: `(cutEdges_G A).card = 1`!
          exact hbr A (by simp [h34, h56] at hcut_eq' hcutA hp34 hp56 ⊢; omega)
    intro U hU1
    by_cases hn : (none : Option ↥Cᶜ) ∈ U
    · exact hno_none Uᶜ (by simp [hn]) (by rw [cutEdges_compl]; exact hU1)
    · exact hno_none U hn hU1
  have hdeg' : ∀ x : Option ↥Cᶜ, deg tail' head' x ≤ 3 := by
    intro x
    have hsum_deg : deg tail' head' x =
        ∑ e : Sum (Fin 5) ↥B, ((if head' e = x then (1 : ℕ) else 0) + (if tail' e = x then 1 else 0)) := by
      unfold deg; simp only [Finset.card_filter, Finset.sum_add_distrib]
    rw [hsum_deg, Fintype.sum_sum_type, Fin.sum_univ_five]
    cases x with
    | none =>
      have hB0 : (∑ d : ↥B, ((if head' (Sum.inr d) = none then (1 : ℕ) else 0) +
          (if tail' (Sum.inr d) = none then 1 else 0))) = 0 := by simp [tail', head']
      simp [tail', head', hB0]
    | some z =>
      have hd := deg_in_compl hpe_inj hcut_eq (fun i => (hpe_spec i).2) z.2
      rw [Fin.sum_univ_seven, hreg z.1] at hd
      have hite_eq : ∀ {a : V} (ha : a ∈ Cᶜ),
          (if (some ⟨a, ha⟩ : Option ↥Cᶜ) = some z then (1 : ℕ) else 0) = if a = z.1 then 1 else 0 := by
        intro a ha; by_cases h : a = z.1 <;> simp [Option.some.injEq, Subtype.ext_iff, h]
      have hnone_z : (if (none : Option ↥Cᶜ) = some z then (1 : ℕ) else 0) = 0 := by
        rw [if_neg (fun h => by cases h)]
      have hB_same : (∑ d : ↥B, ((if head' (Sum.inr d) = some z then (1 : ℕ) else 0) +
          (if tail' (Sum.inr d) = some z then 1 else 0))) =
          ∑ d : ↥(innerEdges tail head (Finset.univ.image v)ᶜ), ((if head d.1 = z.1 then (1 : ℕ) else 0) +
          (if tail d.1 = z.1 then 1 else 0)) :=
        Finset.sum_congr rfl (fun d _ => by dsimp only [tail', head']; rw [hite_eq, hite_eq])
      rw [hB_same]
      dsimp only [tail', head']
      rw [hite_eq, hite_eq, hite_eq, hite_eq, hite_eq, hite_eq, hite_eq, hnone_z]
      omega
  obtain ⟨f₀, hf₀⟩ := hmin (Option ↥Cᶜ) (Sum (Fin 5) ↥B) tail' head' (Or.inl hcardV') hbr' hdeg'
  have hc0 : -f₀ (Sum.inl 0) ≠ 0 := neg_ne_zero.mpr (hf₀.1 (Sum.inl 0))
  have hf1 := isNZFlow5_smul hf₀ (zmod5Inv_ne_zero hc0)
  rw [isNZFlow5_iff_incSign] at hf1
  let f' : Sum (Fin 5) ↥B → ZMod 5 := fun e => zmod5Inv (-f₀ (Sum.inl 0)) * f₀ e
  let x : Fin 7 → ZMod 5 :=
    ![-f' (Sum.inl 0), -f' (Sum.inl 1), -f' (Sum.inl 2),
      f' (Sum.inl 3), -f' (Sum.inl 3), f' (Sum.inl 4), -f' (Sum.inl 4)]
  have hx0 : x 0 = 1 := by
    dsimp only [x, f']
    have hneg : -(zmod5Inv (-f₀ (Sum.inl 0)) * f₀ (Sum.inl 0)) = zmod5Inv (-f₀ (Sum.inl 0)) * (-f₀ (Sum.inl 0)) := by ring
    rw [Matrix.cons_val_zero, hneg, zmod5Inv_mul hc0]
  have hx_nz : ∀ i : Fin 7, x i ≠ 0 := by
    intro i; fin_cases i
    · exact neg_ne_zero.mpr (hf1.1 (Sum.inl 0))
    · exact neg_ne_zero.mpr (hf1.1 (Sum.inl 1))
    · exact neg_ne_zero.mpr (hf1.1 (Sum.inl 2))
    · exact hf1.1 (Sum.inl 3)
    · exact neg_ne_zero.mpr (hf1.1 (Sum.inl 3))
    · exact hf1.1 (Sum.inl 4)
    · exact neg_ne_zero.mpr (hf1.1 (Sum.inl 4))
  have h012 : x 0 + x 1 + x 2 = 0 := by
    have hnone := hf1.2 none
    rw [Fintype.sum_sum_type, Fin.sum_univ_five] at hnone
    have hB0 : (∑ d : ↥B, incSign tail' head' none (Sum.inr d) * f' (Sum.inr d)) = 0 :=
      Finset.sum_eq_zero (fun d _ => by simp [incSign, tail', head'])
    rw [show (∑ d : ↥B, incSign tail' head' none (Sum.inr d) * (zmod5Inv (-f₀ (Sum.inl 0)) * f₀ (Sum.inr d))) = 0 from hB0,
      add_zero] at hnone
    simp only [incSign, tail', head', reduceCtorEq, ite_false, ite_true, zero_sub, sub_zero] at hnone
    change -(zmod5Inv (-f₀ (Sum.inl 0)) * f₀ (Sum.inl 0)) + -(zmod5Inv (-f₀ (Sum.inl 0)) * f₀ (Sum.inl 1)) +
      -(zmod5Inv (-f₀ (Sum.inl 0)) * f₀ (Sum.inl 2)) = 0
    linear_combination hnone
  have h34 : x 3 + x 4 = 0 := by simp [x]
  have h56 : x 5 + x 6 = 0 := by simp [x]
  have hfH : IsPortFlow (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) u x (fun d => f' (Sum.inr d)) := by
    refine ⟨fun d => hf1.1 (Sum.inr d), fun z => ?_⟩
    by_cases hz : z ∈ Cᶜ
    · have hbal := hf1.2 (some ⟨z, hz⟩)
      rw [Fintype.sum_sum_type, Fin.sum_univ_five] at hbal
      have h1 : (∑ d : ↥B, incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d * f' (Sum.inr d)) =
          ∑ d : ↥B, incSign tail' head' (some ⟨z, hz⟩) (Sum.inr d) * (zmod5Inv (-f₀ (Sum.inl 0)) * f₀ (Sum.inr d)) :=
        Finset.sum_congr rfl (fun d _ => by simp [incSign, tail', head', Option.some.injEq, Subtype.mk.injEq, f'])
      have hne_n : (none : Option ↥Cᶜ) ≠ some ⟨z, hz⟩ := fun h => by cases h
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => u i = z), x i) =
          -(incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 0) * f' (Sum.inl 0) +
            incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 1) * f' (Sum.inl 1) +
            incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 2) * f' (Sum.inl 2) +
            incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 3) * f' (Sum.inl 3) +
            incSign tail' head' (some ⟨z, hz⟩) (Sum.inl 4) * f' (Sum.inl 4)) := by
        rw [Finset.sum_filter, Fin.sum_univ_seven]
        have hs : ∀ (a : V) (ha : a ∈ Cᶜ) (c : ZMod 5),
            (if a = z then -c else 0) =
            -((if (some ⟨a, ha⟩ : Option ↥Cᶜ) = some ⟨z, hz⟩ then (1 : ZMod 5) else 0) -
              (if (none : Option ↥Cᶜ) = some ⟨z, hz⟩ then 1 else 0)) * c := by
          intro a ha c
          simp only [Option.some.injEq, Subtype.mk.injEq, hne_n, ite_false, sub_zero]
          by_cases h : a = z <;> simp [h]
        have hp : ∀ (a b : V) (ha : a ∈ Cᶜ) (hb : b ∈ Cᶜ) (c : ZMod 5),
            (if a = z then c else 0) + (if b = z then -c else 0) =
            -((if (some ⟨b, hb⟩ : Option ↥Cᶜ) = some ⟨z, hz⟩ then (1 : ZMod 5) else 0) -
              (if (some ⟨a, ha⟩ : Option ↥Cᶜ) = some ⟨z, hz⟩ then 1 else 0)) * c := by
          intro a b ha hb c
          simp only [Option.some.injEq, Subtype.mk.injEq]
          by_cases h1 : a = z <;> by_cases h2 : b = z <;> simp [h1, h2]
        have ht0 := hs (u 0) (huC 0) (f' (Sum.inl 0))
        have ht1 := hs (u 1) (huC 1) (f' (Sum.inl 1))
        have ht2 := hs (u 2) (huC 2) (f' (Sum.inl 2))
        have ht34 := hp (u 3) (u 4) (huC 3) (huC 4) (f' (Sum.inl 3))
        have ht56 := hp (u 5) (u 6) (huC 5) (huC 6) (f' (Sum.inl 4))
        have hxe0 : x 0 = -f' (Sum.inl 0) := rfl
        have hxe1 : x 1 = -f' (Sum.inl 1) := rfl
        have hxe2 : x 2 = -f' (Sum.inl 2) := rfl
        have hxe3 : x 3 = f' (Sum.inl 3) := rfl
        have hxe4 : x 4 = -f' (Sum.inl 3) := rfl
        have hxe5 : x 5 = f' (Sum.inl 4) := rfl
        have hxe6 : x 6 = -f' (Sum.inl 4) := rfl
        rw [hxe0, hxe1, hxe2, hxe3, hxe4, hxe5, hxe6]
        dsimp only [incSign, tail', head']
        linear_combination ht0 + ht1 + ht2 + ht34 + ht56
      rw [h1, h2]; dsimp only [f'] at h2 ⊢; linear_combination hbal
    · have hlhs : (∑ d : ↥B, incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d * f' (Sum.inr d)) = 0 := by
        refine Finset.sum_eq_zero (fun d _ => ?_)
        have ht : tail d.1 ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp d.2).2.1)
        have hh : head d.1 ≠ z := fun h => hz (h ▸ (Finset.mem_filter.mp d.2).2.2)
        have h0 : incSign (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) z d = 0 :=
          incSign_eq_zero_of_ne ht hh
        rw [h0, zero_mul]
      have hrhs : (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => u i = z), x i) = 0 :=
        Finset.sum_eq_zero (fun i hi => (hz ((Finset.mem_filter.mp hi).2 ▸ huC i)).elim)
      rw [hlhs, hrhs]
  have hpos : 0 < flowCount (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) u x :=
    (flowCount_pos_iff _ _ _ _).mpr ⟨fun d => f' (Sum.inr d), hfH⟩
  have hno_ext : ∀ y : Fin 7 → ZMod 5, (∀ i, y i ≠ 0) →
      (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 = 0) → IsExt7 y →
      flowCount (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) u y = 0 := by
    intro y hy_nz hy_sum hy_ext
    by_contra hne0
    have hy_pos : 0 < flowCount (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) u y :=
      lt_of_le_of_ne (flowCount_nonneg _ _ _ _) (Ne.symm hne0)
    obtain ⟨fY, hfY⟩ := (flowCount_pos_iff _ _ _ _).mp hy_pos
    obtain ⟨r, hr⟩ := hy_ext
    have hsum7 : (∑ i : Fin 7, y i) = 0 := by rw [Fin.sum_univ_seven]; linear_combination hy_sum
    have hr' : ∀ j : Fin 7, (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => i.val < j.val), y i) ≠ r := by
      intro j
      have hpeq : (∑ i ∈ Finset.univ.filter (fun i : Fin 7 => i.val < j.val), y i) = psum7 y j := by
        fin_cases j
        · simp [psum7]
        · have hf : Finset.univ.filter (fun i : Fin 7 => i.val < 1) = {0} := by decide
          rw [hf, Finset.sum_singleton]; rfl
        · have hf : Finset.univ.filter (fun i : Fin 7 => i.val < 2) = {0, 1} := by decide
          rw [hf, Finset.sum_pair (by decide)]; rfl
        · have hf : Finset.univ.filter (fun i : Fin 7 => i.val < 3) = {0, 1, 2} := by decide
          rw [hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [psum7, add_assoc]
        · have hf : Finset.univ.filter (fun i : Fin 7 => i.val < 4) = {0, 1, 2, 3} := by decide
          rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp [psum7, add_assoc]
        · have hf : Finset.univ.filter (fun i : Fin 7 => i.val < 5) = {0, 1, 2, 3, 4} := by decide
          rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp [psum7, add_assoc]
        · have hf : Finset.univ.filter (fun i : Fin 7 => i.val < 6) = {0, 1, 2, 3, 4, 5} := by decide
          rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          simp [psum7, add_assoc]
      rw [hpeq]; exact hr j
    exact hno (extend_portFlow_to_cycle hloop (by decide) v hv.1 ce pe u hce_inj hinner_eq hce_spec
      hpe_inj hcut_eq hpe_spec y hy_nz hsum7 r hr' fY hfY)
  have hzero := flowCount_7_no_223_nonext (fun e : ↥B => tail e.1) (fun e : ↥B => head e.1) u
    hno_ext x hx0 hx_nz h012 h34 h56
  omega

/-! ### Section 7: Moore bound for `3`-regular simple graphs of girth `≥ 8` (`|V| ≥ 30`) -/

private def parent30 (k : Nat) : Nat := (k - 2) / 2

private def gp30 (p : Nat) : Nat := if p < 2 then 1 - p else (p - 2) / 2

private def anc30Aux : Nat → Nat → List Nat
  | 0, x => [x]
  | fuel + 1, x => if x < 2 then [x] else x :: anc30Aux fuel (parent30 x)

private def anc30 (x : Fin 30) : List (Fin 30) :=
  (anc30Aux 4 x.val).map (fun n => ⟨n % 30, Nat.mod_lt _ (by decide)⟩)

private def stripCommon30 : List (Fin 30) → List (Fin 30) → List (Fin 30)
  | a :: b :: as, c :: d :: cs =>
    if a == c && b == d then stripCommon30 (b :: as) (d :: cs)
    else if a == c then (b :: as).reverse ++ (a :: d :: cs)
    else (a :: b :: as).reverse ++ (c :: d :: cs)
  | a :: as, c :: cs =>
    if a == c then as.reverse ++ (a :: cs)
    else (a :: as).reverse ++ (c :: cs)
  | as, cs => as.reverse ++ cs

private def treePath30 (p q : Fin 30) : List (Fin 30) :=
  stripCommon30 (anc30 p).reverse (anc30 q).reverse

private def treeAdj30 (p q : Fin 30) : Bool :=
  (p.val == 0 && q.val == 1) || (p.val == 1 && q.val == 0) ||
  (p.val < 14 && (q.val == 2 * p.val + 2 || q.val == 2 * p.val + 3)) ||
  (q.val < 14 && (p.val == 2 * q.val + 2 || p.val == 2 * q.val + 3))

private def treeDist2_30 (p q : Fin 30) : Bool :=
  p != q && (List.finRange 30).any (fun r => treeAdj30 p r && treeAdj30 r q)

private def checkPathSteps30 : List (Fin 30) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => treeAdj30 a b && checkPathSteps30 (b :: rest)

private def checkPairsShorter30 (len : Nat) : List (Fin 30) → Bool
  | [] => true
  | x :: xs =>
    xs.all (fun y => x != y && (treePath30 x y).length < len) &&
    checkPairsShorter30 len xs

private def checkOnePair30 (p q : Fin 30) : Bool :=
  if p == q then true
  else
    let L := treePath30 p q
    2 <= L.length && L.length <= 8 &&
    (L.head? == some p) && (L.getLast? == some q) &&
    checkPathSteps30 L &&
    checkPairsShorter30 L.length (L.take (L.length - 1)) &&
    (L.length != 2 || treeAdj30 p q) &&
    (L.length != 3 || treeDist2_30 p q)

private lemma treePath30_all_ok :
    (List.finRange 30).all (fun p => (List.finRange 30).all (fun q => checkOnePair30 p q)) = true := by
  decide

private lemma checkPathSteps30_get {L : List (Fin 30)} (h : checkPathSteps30 L = true)
    (i : Nat) (hi : i + 1 < L.length) :
    treeAdj30 (L[i]'(by omega)) (L[i + 1]'hi) = true := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b tail =>
      simp only [checkPathSteps30, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ j => exact ih h.2 j (by simp at hi ⊢; omega)

private lemma checkPairsShorter30_get {len : Nat} {L : List (Fin 30)}
    (h : checkPairsShorter30 len L = true)
    (i j : Nat) (hij : i < j) (hj : j < L.length) :
    L[i]'(by omega) ≠ L[j]'hj ∧ (treePath30 (L[i]'(by omega)) (L[j]'hj)).length < len := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons a rest ih =>
    simp only [checkPairsShorter30, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hmem : rest[j']'(by simp at hj; omega) ∈ rest := List.getElem_mem (by simp at hj; omega)
        exact h.1 _ hmem
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih h.2 i' j' (by omega) (by simp at hj; omega)

private lemma exists_two_other_neighbors {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hloop : ∀ e, tail e ≠ head e) (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂)
    (x y : V) (hxy : Adj tail head x y) :
    ∃ z₁ z₂ : V, Adj tail head x z₁ ∧ Adj tail head x z₂ ∧ z₁ ≠ z₂ ∧ z₁ ≠ y ∧ z₂ ≠ y := by
  obtain ⟨e₀, he₀⟩ := hxy
  have hne0 : x ≠ y := by
    rcases he₀ with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact fun h => hloop e₀ (ht.trans (h.trans hh.symm))
    · exact fun h => hloop e₀ (ht.trans (h.symm.trans hh.symm))
  have he0_mem : e₀ ∈ cutEdges tail head {x} := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases he₀ with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact Or.inl ⟨by simp [ht], by simp [hh, hne0.symm]⟩
    · exact Or.inr ⟨by simp [hh], by simp [ht, hne0.symm]⟩
  have hcard3 : (cutEdges tail head {x}).card = 3 := by
    rw [← deg_eq_cut_singleton hloop x, hreg x]
  have hcard2 : ((cutEdges tail head {x}).erase e₀).card = 2 := by
    rw [Finset.card_erase_of_mem he0_mem, hcard3]
  obtain ⟨e₁, e₂, he12, herase_eq⟩ := Finset.card_eq_two.mp hcard2
  have he1_mem : e₁ ∈ cutEdges tail head {x} :=
    Finset.mem_of_mem_erase (herase_eq ▸ Finset.mem_insert_self _ _)
  have he2_mem : e₂ ∈ cutEdges tail head {x} :=
    Finset.mem_of_mem_erase (herase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have he1_ne0 : e₁ ≠ e₀ := Finset.ne_of_mem_erase (herase_eq ▸ Finset.mem_insert_self _ _)
  have he2_ne0 : e₂ ≠ e₀ :=
    Finset.ne_of_mem_erase (herase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let z₁ := outEnd tail head {x} e₁
  let z₂ := outEnd tail head {x} e₂
  have hspec1 := cut_ends_spec he1_mem
  have hspec2 := cut_ends_spec he2_mem
  have hin1 : inEnd tail head {x} e₁ = x := Finset.mem_singleton.mp hspec1.1
  have hin2 : inEnd tail head {x} e₂ = x := Finset.mem_singleton.mp hspec2.1
  have hdiff_out : ∀ a b : E, a ∈ cutEdges tail head {x} → b ∈ cutEdges tail head {x} →
      a ≠ b → outEnd tail head {x} a ≠ outEnd tail head {x} b := by
    intro a b ha hb hab hout_eq
    have hsa := cut_ends_spec ha
    have hsb := cut_ends_spec hb
    have hina : inEnd tail head {x} a = x := Finset.mem_singleton.mp hsa.1
    have hinb : inEnd tail head {x} b = x := Finset.mem_singleton.mp hsb.1
    apply hab
    apply hsimp
    rcases hsa.2.2.2 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;>
      rcases hsb.2.2.2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
    · exact Or.inl ⟨ht1.trans (hina.trans (hinb.symm.trans ht2.symm)), hh1.trans (hout_eq.trans hh2.symm)⟩
    · exact Or.inr ⟨ht1.trans (hina.trans (hinb.symm.trans hh2.symm)), hh1.trans (hout_eq.trans ht2.symm)⟩
    · exact Or.inr ⟨ht1.trans (hout_eq.trans hh2.symm), hh1.trans (hina.trans (hinb.symm.trans ht2.symm))⟩
    · exact Or.inl ⟨ht1.trans (hout_eq.trans ht2.symm), hh1.trans (hina.trans (hinb.symm.trans hh2.symm))⟩
  have hout0 : outEnd tail head {x} e₀ = y := by
    dsimp only [outEnd]
    rcases he₀ with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [if_pos (by simp [ht]), hh]
    · rw [if_neg (by simp [ht, hne0.symm]), ht]
  refine ⟨z₁, z₂, ⟨e₁, by simpa [z₁, hin1] using hspec1.2.2.2⟩,
    ⟨e₂, by simpa [z₂, hin2] using hspec2.2.2.2⟩,
    hdiff_out e₁ e₂ he1_mem he2_mem he12,
    hout0 ▸ hdiff_out e₁ e₀ he1_mem he0_mem he1_ne0,
    hout0 ▸ hdiff_out e₂ e₀ he2_mem he0_mem he2_ne0⟩

private def buildTree30 {V : Type} (r₀ r₁ : V) (nextPair : V → V → V × V) : ℕ → V
  | 0 => r₀
  | 1 => r₁
  | n + 2 =>
    if n % 2 = 0 then (nextPair (buildTree30 r₀ r₁ nextPair (n / 2)) (buildTree30 r₀ r₁ nextPair (gp30 (n / 2)))).1
    else (nextPair (buildTree30 r₀ r₁ nextPair (n / 2)) (buildTree30 r₀ r₁ nextPair (gp30 (n / 2)))).2
termination_by n => n
decreasing_by
  all_goals (try dsimp only [gp30]; try split_ifs) <;> omega

private lemma moore_bound_girth8 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} (hne : Nonempty V) (hloop : ∀ e, tail e ≠ head e)
    (hreg : ∀ v, deg tail head v = 3)
    (hsimp : ∀ e₁ e₂ : E,
      ((tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) →
      e₁ = e₂)
    (hgirth : ∀ m : ℕ, (hm3 : 3 ≤ m) → m ≤ 7 → ¬ ∃ w : Fin m → V, IsCycle tail head m (by omega) w) :
    30 ≤ Fintype.card V := by
  obtain ⟨r₀⟩ := hne
  have hr₀_pos : 0 < (cutEdges tail head {r₀}).card := by
    rw [← deg_eq_cut_singleton hloop r₀, hreg r₀]; decide
  obtain ⟨er, her⟩ := Finset.card_pos.mp hr₀_pos
  let r₁ : V := outEnd tail head {r₀} er
  have hr01 : Adj tail head r₀ r₁ := by
    have hspec := cut_ends_spec her
    have hin : inEnd tail head {r₀} er = r₀ := Finset.mem_singleton.mp hspec.1
    exact ⟨er, by simpa [r₁, hin] using hspec.2.2.2⟩
  let nextPair : V → V → V × V := fun x y =>
    if h : Adj tail head x y then
      let hex := exists_two_other_neighbors hloop hreg hsimp x y h
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else (x, x)
  have hnextPair_spec : ∀ x y : V, Adj tail head x y →
      Adj tail head x (nextPair x y).1 ∧ Adj tail head x (nextPair x y).2 ∧
      (nextPair x y).1 ≠ (nextPair x y).2 ∧ (nextPair x y).1 ≠ y ∧ (nextPair x y).2 ≠ y := by
    intro x y hxy
    dsimp only [nextPair]
    rw [dif_pos hxy]
    exact Classical.choose_spec (Classical.choose_spec (exists_two_other_neighbors hloop hreg hsimp x y hxy))
  let φNat : ℕ → V := buildTree30 r₀ r₁ nextPair
  have hφ0 : φNat 0 = r₀ := by dsimp only [φNat]; rw [buildTree30]
  have hφ1 : φNat 1 = r₁ := by dsimp only [φNat]; rw [buildTree30]
  have hφ_childL : ∀ p : ℕ, φNat (2 * p + 2) = (nextPair (φNat p) (φNat (gp30 p))).1 := by
    intro p
    dsimp only [φNat]
    rw [buildTree30]
    have hev : (2 * p) % 2 = 0 := by omega
    have hdiv : (2 * p) / 2 = p := by omega
    simp only [hev, ite_true, hdiv]
  have hφ_childR : ∀ p : ℕ, φNat (2 * p + 3) = (nextPair (φNat p) (φNat (gp30 p))).2 := by
    intro p
    dsimp only [φNat]
    change buildTree30 r₀ r₁ nextPair ((2 * p + 1) + 2) = _
    rw [buildTree30]
    have hodd : (2 * p + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * p + 1) / 2 = p := by omega
    simp only [hodd, ite_false, hdiv]
  have hgp_adj : ∀ p : ℕ, Adj tail head (φNat p) (φNat (gp30 p)) := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_cases h0 : p = 0
      · subst h0; simp only [gp30, show (0 : ℕ) < 2 by decide, ite_true, hφ0, hφ1]; exact hr01
      · by_cases h1 : p = 1
        · subst h1; simp only [gp30, show (1 : ℕ) < 2 by decide, ite_true, hφ0, hφ1]; exact adj_symm hr01
        · let q : ℕ := (p - 2) / 2
          have hq_lt : q < p := by dsimp only [q]; omega
          have hgp_eq : gp30 p = q := by dsimp only [gp30, q]; rw [if_neg (by omega)]
          rw [hgp_eq]
          have hspec := hnextPair_spec (φNat q) (φNat (gp30 q)) (ih q hq_lt)
          by_cases hev : p % 2 = 0
          · have hp_eq : p = 2 * q + 2 := by dsimp only [q]; omega
            rw [hp_eq, hφ_childL]; exact adj_symm hspec.1
          · have hp_eq : p = 2 * q + 3 := by dsimp only [q]; omega
            rw [hp_eq, hφ_childR]; exact adj_symm hspec.2.1
  let φ : Fin 30 → V := fun k => φNat k.val
  have htree_adj : ∀ p q : Fin 30, treeAdj30 p q = true → Adj tail head (φ p) (φ q) := by
    intro p q hadj
    simp only [treeAdj30, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj
    dsimp only [φ]
    rcases hadj with (((⟨hp0, hq1⟩ | ⟨hp1, hq0⟩) | ⟨hp14, hqL | hqR⟩) | ⟨hq14, hpL | hpR⟩)
    · rw [hp0, hq1, hφ0, hφ1]; exact hr01
    · rw [hp1, hq0, hφ0, hφ1]; exact adj_symm hr01
    · rw [hqL, hφ_childL]; exact (hnextPair_spec _ _ (hgp_adj p.val)).1
    · rw [hqR, hφ_childR]; exact (hnextPair_spec _ _ (hgp_adj p.val)).2.1
    · rw [hpL, hφ_childL]; exact adj_symm (hnextPair_spec _ _ (hgp_adj q.val)).1
    · rw [hpR, hφ_childR]; exact adj_symm (hnextPair_spec _ _ (hgp_adj q.val)).2.1
  have htree_ne_adj : ∀ p q : Fin 30, treeAdj30 p q = true → φ p ≠ φ q := by
    intro p q hadj heq
    obtain ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ := htree_adj p q hadj
    · exact hloop e (ht.trans (heq.trans hh.symm))
    · exact hloop e (ht.trans (heq.symm.trans hh.symm))
  have htree_ne_dist2 : ∀ p q : Fin 30, treeDist2_30 p q = true → φ p ≠ φ q := by
    intro p q hd2
    simp only [treeDist2_30, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hd2
    rcases hd2 with ⟨hpq, r, _, hpr, hrq⟩
    -- Every tree-neighbor `x` of `r` is one of `gp30 r`, `2*r+2`, `2*r+3` (if `r < 14`), or ONLY `gp30 r` (if `r ≥ 14`).
    have hnbr_of : ∀ x : Fin 30, treeAdj30 x r = true →
        x.val = gp30 r.val ∨ (r.val < 14 ∧ (x.val = 2 * r.val + 2 ∨ x.val = 2 * r.val + 3)) := by
      intro x hx
      simp only [treeAdj30, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
      dsimp only [gp30]
      rcases hx with (((⟨hx0, hr1⟩ | ⟨hx1, hr0⟩) | ⟨hx14, hrL | hrR⟩) | ⟨hr14, hxL | hxR⟩)
      · left; rw [hr1, if_pos (by decide)]; omega
      · left; rw [hr0, if_pos (by decide)]; omega
      · left; rw [if_neg (by omega)]; omega
      · left; rw [if_neg (by omega)]; omega
      · right; exact ⟨hr14, Or.inl hxL⟩
      · right; exact ⟨hr14, Or.inr hxR⟩
    have hsym : ∀ a b : Fin 30, treeAdj30 a b = true → treeAdj30 b a = true := by
      intro a b hab
      simp only [treeAdj30, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab ⊢
      tauto
    have hp_n := hnbr_of p hpr
    have hq_n := hnbr_of q (hsym r q hrq)
    have hpq_val : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hspec := hnextPair_spec (φNat r.val) (φNat (gp30 r.val)) (hgp_adj r.val)
    dsimp only [φ]
    rcases hp_n with hp0 | ⟨hr14, hpL | hpR⟩ <;> rcases hq_n with hq0 | ⟨_, hqL | hqR⟩
    · exact (hpq_val (hp0.trans hq0.symm)).elim
    · rw [hp0, hqL, hφ_childL]; exact hspec.2.2.2.1.symm
    · rw [hp0, hqR, hφ_childR]; exact hspec.2.2.2.2.symm
    · rw [hpL, hq0, hφ_childL]; exact hspec.2.2.2.1
    · exact (hpq_val (hpL.trans hqL.symm)).elim
    · rw [hpL, hqR, hφ_childL, hφ_childR]; exact hspec.2.2.1
    · rw [hpR, hq0, hφ_childR]; exact hspec.2.2.2.2
    · rw [hpR, hqL, hφ_childR, hφ_childL]; exact hspec.2.2.1.symm
    · exact (hpq_val (hpR.trans hqR.symm)).elim
  -- Now prove `Function.Injective φ` via minimum-length collision!
  have hφ_inj : Function.Injective φ := by
    by_contra hnot
    unfold Function.Injective at hnot
    push_neg at hnot
    have hex_len : ∃ len : ℕ, ∃ p q : Fin 30, p ≠ q ∧ φ p = φ q ∧ (treePath30 p q).length = len := by
      rcases hnot with ⟨p, q, hφeq, hpq⟩
      exact ⟨(treePath30 p q).length, p, q, hpq, hφeq, rfl⟩
    let len : ℕ := Nat.find hex_len
    obtain ⟨p, q, hpq, hφeq, hlen⟩ := Nat.find_spec hex_len
    have hmin_len : ∀ a b : Fin 30, a ≠ b → φ a = φ b → len ≤ (treePath30 a b).length :=
      fun a b hab hfeq => Nat.find_min' hex_len ⟨a, b, hab, hfeq, rfl⟩
    have hok : checkOnePair30 p q = true := by
      have hall := List.all_eq_true.mp treePath30_all_ok p (List.mem_finRange p)
      exact List.all_eq_true.mp hall q (List.mem_finRange q)
    simp only [checkOnePair30, beq_iff_eq, hpq, ite_false, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨hge2, hle8⟩, hhd⟩, hlst⟩, hsteps⟩, hshort⟩, hlen2⟩, hlen3⟩
    have hne2 : (treePath30 p q).length ≠ 2 := by
      intro h2; rcases hlen2 with hne | hadj
      · exact hne h2
      · exact htree_ne_adj p q hadj hφeq
    have hne3 : (treePath30 p q).length ≠ 3 := by
      intro h3; rcases hlen3 with hne | hd2
      · exact hne h3
      · exact htree_ne_dist2 p q hd2 hφeq
    let m : ℕ := (treePath30 p q).length - 1
    have hm3 : 3 ≤ m := by omega
    have hm7 : m ≤ 7 := by omega
    have hm0 : 0 < m := by omega
    let L := treePath30 p q
    let w : Fin m → V := fun i => φ (L[i.val]'(by have := i.isLt; dsimp only [m, L] at *; omega))
    refine hgirth m hm3 hm7 ⟨w, ?_, ?_⟩
    · intro i j hwij
      by_contra hij
      have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h => hij (Fin.ext h))
      have hlt_case : ∀ a b : Fin m, a.val < b.val → w a = w b → False := by
        intro a b hab hwab
        have hlen_take : (L.take m).length = m := by
          rw [List.length_take]; dsimp only [m, L]; omega
        have hb_lt : b.val < (L.take m).length := by rw [hlen_take]; exact b.isLt
        have ⟨hne_ab, hsh_ab⟩ := checkPairsShorter30_get hshort a.val b.val hab hb_lt
        have ha_eq : (L.take m)[a.val]'(by omega) = L[a.val]'(by have := a.isLt; dsimp only [m, L] at *; omega) :=
          List.getElem_take
        have hb_eq : (L.take m)[b.val]'hb_lt = L[b.val]'(by have := b.isLt; dsimp only [m, L] at *; omega) :=
          List.getElem_take
        rw [ha_eq, hb_eq] at hne_ab hsh_ab
        have hle := hmin_len _ _ hne_ab hwab
        omega
      rcases hlt_or with hlt | hgt
      · exact hlt_case i j hlt hwij
      · exact hlt_case j i hgt hwij.symm
    · intro i
      have hstep := checkPathSteps30_get hsteps i.val (by have := i.isLt; dsimp only [m, L] at *; omega)
      have hadj_i := htree_adj _ _ hstep
      by_cases hlast : i.val + 1 = m
      · have hnext0 : nextMod hm0 i = ⟨0, hm0⟩ := by
          ext; simp only [nextMod, hlast]; exact Nat.mod_self m
        rw [hnext0]
        have hL0 : L[0]'(by dsimp only [m, L] at *; omega) = p := by
          have := List.head?_eq_getElem? (l := L)
          rw [hhd, List.getElem?_eq_getElem (by dsimp only [m, L] at *; omega)] at this
          exact (Option.some.inj this).symm
        have hLm : L[m]'(by dsimp only [m, L] at *; omega) = q := by
          have := List.getLast?_eq_getElem? (l := L)
          rw [hlst, List.getElem?_eq_getElem (by dsimp only [m, L] at *; omega)] at this
          exact (Option.some.inj this).symm
        dsimp only [w]
        have hidx : L[i.val + 1]'(by have := i.isLt; dsimp only [m, L] at *; omega) = q := by
          convert hLm using 2
        rw [hL0]
        rw [hidx, ← hφeq] at hadj_i
        exact hadj_i
      · have hnext : (nextMod hm0 i).val = i.val + 1 := by
          dsimp only [nextMod]; exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
        dsimp only [w]
        simp only [hnext]
        exact hadj_i
  have hle := Fintype.card_le_of_injective φ hφ_inj
  simpa using hle

/-! ### Section 8: Strong induction assembly and `OMA.solution` -/

private lemma exists_nzflow5_le27 :
    ∀ n : ℕ, n ≤ 27 → ∀ m : ℕ,
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
        Fintype.card V = n → Fintype.card E = m →
        Bridgeless tail head → (∀ v : V, deg tail head v ≤ 3) →
        ∃ f : E → ZMod 5, IsNZFlow5 tail head f := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihV =>
    intro hn27 m
    induction m using Nat.strongRecOn with
    | ind m ihE =>
      intro V E _ _ _ tail head hcardV hcardE hbr hdeg
      by_contra hno
      have hmin : HasFlowUpTo (Fintype.card V) (Fintype.card E) := by
        intro V' E' _ _ _ tail' head' hlt hbr' hdeg'
        rcases hlt with hltV | ⟨heqV, hltE⟩
        · exact ihV (Fintype.card V') (by omega) (by omega) (Fintype.card E') V' E' tail' head' rfl rfl hbr' hdeg'
        · exact ihE (Fintype.card E') (by omega) V' E' tail' head' (heqV.trans hcardV) rfl hbr' hdeg'
      have hne := min_nonempty hno
      have hloop := min_loopless hbr hdeg hmin hno
      have hreg := min_three_regular hbr hloop hdeg hmin hno
      have hno2 := min_no_two_cut hbr hloop hreg hmin hno
      have hsimp := min_simple hbr hloop hreg hno2 hmin hno
      have hno3 := min_no_nontrivial_three_cut hbr hdeg hmin hno
      have hnoC3 := min_no_3cycle hloop hreg hsimp hno3 hno
      have hnoC4 := min_no_4cycle hbr hloop hreg hsimp hno3 hnoC3 hmin hno
      have hnoC5 := min_no_5cycle hbr hloop hreg hsimp hno3 hnoC3 hnoC4 hmin hno
      have hnoC6 := min_no_6cycle hbr hloop hreg hsimp hno3 hnoC3 hnoC4 hnoC5 hmin hno
      have hnoC7 := min_no_7cycle hbr hloop hreg hsimp hno3 hnoC3 hnoC4 hnoC5 hnoC6 hmin hno
      have hgirth : ∀ k : ℕ, (hk3 : 3 ≤ k) → k ≤ 7 → ¬ ∃ w : Fin k → V, IsCycle tail head k (by omega) w := by
        intro k hk3 hk7
        have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact hnoC3
        · exact hnoC4
        · exact hnoC5
        · exact hnoC6
        · exact hnoC7
      have h30 := moore_bound_girth8 hne hloop hreg hsimp hgirth
      omega

end OMA.P_opg_5_flow_conjecture_R1_H1_R1_H1

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R1_H1_R1.H1 := by
  intro V E _ _ _ tail head _ hV27 hbr _ hdeg _
  obtain ⟨f, hf⟩ := OMA.P_opg_5_flow_conjecture_R1_H1_R1_H1.exists_nzflow5_le27
    (Fintype.card V) hV27 (Fintype.card E) V E tail head rfl rfl hbr hdeg
  exact OMA.P_opg_5_flow_conjecture_R1_H1_R1_H1.lift_zmod5_flow hf
