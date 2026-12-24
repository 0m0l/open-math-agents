import OMAReductions.R_opg_3_flow_conjecture_R1_H1_R1
import Mathlib

/-!
# Tutte's three-flow conjecture, the cut-four branch

-- Credit: @seionwon

This reduction proves the target for at most six odd-degree vertices.
The remaining hypotheses only ask for a bisection of the odd vertices
with bounds on the imbalance across certain small cuts.

* First round a prescribed integral divergence to a subset of the directed
  edges by induction and submodularity. Apply that lemma twice to construct
  the integer edge values directly, with no reorientation of the graph.
* A four-cut exposing two odd vertices forces them to take opposite signs.
  Such exposed pairs form a matching by submodularity and cut parity.
* With six odd vertices extend the matching to three pairs. Four transversal
  triples give the six vertices distinct two-of-four membership codes.
  If none works, four cuts of size at most seven realize these codes. The
  six corresponding cells each have boundary at least five, and their total
  boundary is at most the sum of the four cut sizes, impossible.
-/

open Finset
open OMA.S_opg_3_flow_conjecture

namespace OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1

variable {V E : Type} [DecidableEq V]

section

private lemma cut_submodular (tail head : E → V) (C : E → Finset V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (e : E) (A B : Finset V) :
    C e (A ∪ B) + C e (A ∩ B) ≤ C e A + C e B := by
  by_cases a : tail e ∈ A <;> by_cases b : tail e ∈ B <;>
    by_cases c : head e ∈ A <;> by_cases d : head e ∈ B <;> norm_num [hc, a, b, c, d]

private lemma sum_column (tail head : E → V) (D : E → V → ℤ)
    (hd : ∀ e v, D e v =
      (if tail e = v then 1 else 0) - (if head e = v then 1 else 0))
    (e : E) (S : Finset V) :
    ∑ v ∈ S, D e v =
      (if tail e ∈ S then (1 : ℤ) else 0) - (if head e ∈ S then 1 else 0) := by
  simp [hd, sum_sub_distrib, eq_comm]

/-- Rounding a unit-capacity directed cut system. Incompatible forced
decisions on the next edge would give two crossing cuts. Their union and
intersection both miss the contribution of that edge. -/
private lemma select_edges [Fintype V] [DecidableEq E] (tail head : E → V)
    (C : E → Finset V → ℤ) (D : E → V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (hd : ∀ e v, D e v =
      (if tail e = v then 1 else 0) - (if head e = v then 1 else 0))
    (R : Finset E) (b : V → ℤ) (h0 : ∑ v, b v = 0)
    (hcut : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e ∈ R, C e S) :
    ∃ F ⊆ R, ∀ v, ∑ e ∈ F, D e v = b v := by
  induction R using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨∅, Subset.rfl, fun v => ?_⟩
    have h := hcut {v}
    have h' := hcut {v}ᶜ
    have t := sum_add_sum_compl {v} b
    rw [h0] at t
    simp only [sum_singleton, sum_empty] at h h' t ⊢
    omega
  | @insert e R he ih =>
    by_cases hA : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ i ∈ R, C i S
    · obtain ⟨F, hF, h⟩ := ih b h0 hA
      exact ⟨F, hF.trans (subset_insert _ _), h⟩
    let b' := fun v => b v - D e v
    have hz : ∑ v, b' v = 0 := by
      simp [b', sum_sub_distrib, h0, sum_column tail head D hd]
    have hB : ∀ S : Finset V, ∑ v ∈ S, b' v ≤ ∑ i ∈ R, C i S := by
      by_contra hB
      push Not at hA hB
      obtain ⟨A, hA⟩ := hA
      obtain ⟨B, hB⟩ := hB
      have h1 := hcut A
      have h2 := hcut B
      rw [sum_insert he, hc] at h1 h2
      have a : tail e ∈ A ∧ head e ∉ A := by split at h1 <;> first | assumption | omega
      simp only [b', sum_sub_distrib, sum_column tail head D hd] at hB
      have d : tail e ∉ B ∧ head e ∈ B := by
        by_cases t : tail e ∈ B <;> by_cases u : head e ∈ B <;>
          simp [t, u] at h2 hB ⊢ <;> omega
      have u := hcut (A ∪ B)
      have i := hcut (A ∩ B)
      rw [sum_insert he, hc] at i u
      simp only [mem_union, mem_inter, a.1, a.2, d.1, d.2, or_true, true_or,
        not_true_eq_false, and_false, false_and, if_false, zero_add] at i u
      have s := Finset.sum_le_sum
        (s := R) (fun j _ => cut_submodular tail head C hc j A B)
      rw [sum_add_distrib, sum_add_distrib] at s
      have m := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := b)
      omega
    obtain ⟨F, hF, h⟩ := ih b' hz hB
    refine ⟨insert e F, insert_subset_insert e hF, fun v => ?_⟩
    rw [sum_insert (fun h => he (hF h)), h]
    dsimp only [b']
    omega

variable [Fintype V] [Fintype E]

private lemma incidence_total (tail head : E → V)
    (C : E → Finset V → ℤ) (D : E → V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (hd : ∀ e v, D e v =
      (if tail e = v then 1 else 0) - (if head e = v then 1 else 0))
    (S : Finset V) :
    (∑ v ∈ S, ∑ e, D e v) = (∑ e, C e S) - ∑ e, C e Sᶜ := by
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl (fun e _ => ?_)
  rw [sum_column tail head D hd, hc, hc]
  by_cases a : tail e ∈ S <;> by_cases b : head e ∈ S <;> simp [a, b]

private lemma half_selection [DecidableEq E] (tail head : E → V)
    (C : E → Finset V → ℤ) (D : E → V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (hd : ∀ e v, D e v =
      (if tail e = v then 1 else 0) - (if head e = v then 1 else 0))
    (w : V → ℤ) (hz : ∑ v, w v = 0)
    (hp : ∀ v, (2 : ℤ) ∣ (∑ e, D e v) + w v)
    (hw : ∀ S : Finset V, ∑ v ∈ S, w v ≤ (∑ e, C e S) + ∑ e, C e Sᶜ) :
    ∃ F : Finset E, ∀ v, 2 * ∑ e ∈ F, D e v = (∑ e, D e v) + w v := by
  let p (v : V) := ((∑ e, D e v) + w v) / 2
  have he : ∀ v, 2 * p v = (∑ e, D e v) + w v := by
    intro v
    dsimp only [p]
    have := hp v
    omega
  have hS (S : Finset V) :
      2 * ∑ v ∈ S, p v = (∑ e, C e S) - (∑ e, C e Sᶜ) + ∑ v ∈ S, w v := by
    simp_rw [Finset.mul_sum, he, sum_add_distrib, incidence_total tail head C D hc hd]
  have h0 : ∑ v, p v = 0 := by
    have t := hS univ
    simp [hz, hc] at t
    omega
  have hcut (S : Finset V) : ∑ v ∈ S, p v ≤ ∑ e, C e S := by
    have := hS S
    have := hw S
    omega
  obtain ⟨F, -, hF⟩ := select_edges tail head C D hc hd univ p h0 hcut
  exact ⟨F, fun v => by rw [hF, he]⟩

/-- Two independent integral selections on the original directed edges.
Their incidence sums are half of the base divergence plus, respectively,
three times the charge and the charge. -/
private lemma flow_of_charge (tail head : E → V)
    (C : E → Finset V → ℤ) (D : E → V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (hd : ∀ e v, D e v =
      (if tail e = v then 1 else 0) - (if head e = v then 1 else 0))
    (z : V → ℤ) (hz : ∑ v, z v = 0)
    (hp : ∀ v, (2 : ℤ) ∣ (∑ e, D e v) + z v)
    (hs : ∀ S : Finset V, 3 * ∑ v ∈ S, z v ≤ (∑ e, C e S) + ∑ e, C e Sᶜ) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  classical
  have hw (S : Finset V) : 0 ≤ ∑ e, C e S := by
    refine sum_nonneg fun e _ => ?_
    rw [hc]
    split <;> norm_num
  obtain ⟨F, hF⟩ := half_selection tail head C D hc hd (fun v => 3 * z v)
    (by rw [← Finset.mul_sum, hz, mul_zero]) (fun v => by have := hp v; omega)
    (fun S => by rw [← Finset.mul_sum]; exact hs S)
  obtain ⟨G, hG⟩ := half_selection tail head C D hc hd z hz hp
    (fun S => by have := hs S; have := hw S; have := hw Sᶜ; omega)
  let f (e : E) : ℤ := 1 + (if e ∈ F then 1 else 0) - 3 * (if e ∈ G then 1 else 0)
  refine ⟨f, ?_, fun v => ?_⟩
  · intro e
    dsimp [f]
    split_ifs <;> norm_num
  have h (e : E) :
      (if tail e = v then f e else 0) - (if head e = v then f e else 0) =
        D e v + (if e ∈ F then D e v else 0) - 3 * (if e ∈ G then D e v else 0) := by
    rw [hd]
    dsimp only [f]
    split_ifs <;> norm_num
  have t := sum_congr (s₁ := univ) rfl (fun e _ => h e)
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
    ← sum_filter, ← sum_filter, ← sum_filter, ← sum_filter] at t
  simp only [filter_mem_eq_inter, univ_inter] at t
  have := hF v
  have := hG v
  omega

private lemma undirected_submodular (tail head : E → V) (C : E → Finset V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (K : Finset V → ℤ) (hk : ∀ S, K S = (∑ e, C e S) + ∑ e, C e Sᶜ)
    (A B : Finset V) : K (A ∪ B) + K (A ∩ B) ≤ K A + K B := by
  have h (X Y : Finset V) : (∑ e, C e (X ∪ Y)) + (∑ e, C e (X ∩ Y)) ≤
      (∑ e, C e X) + ∑ e, C e Y := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun e _ => cut_submodular tail head C hc e X Y
  simp only [hk, compl_inter, compl_union]
  have := h A B
  have := h Aᶜ Bᶜ
  omega

private lemma cut_minimum (tail head : E → V) (C : E → Finset V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (K : Finset V → ℤ) (hk : ∀ S, K S = (∑ e, C e S) + ∑ e, C e Sᶜ)
    (conn : EdgeConnected tail head 4)
    (S : Finset V) (a : S.Nonempty) (b : Sᶜ.Nonempty) : 4 ≤ K S := by
  let T := univ.filter (fun e => (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S))
  have hT : K S = (T.card : ℤ) := by
    rw [hk, ← sum_add_distrib]
    dsimp only [T]
    rw [← sum_boole]
    refine sum_congr rfl (fun e _ => ?_)
    by_cases t : tail e ∈ S <;> by_cases u : head e ∈ S <;> simp [hc, t, u]
  rw [hT]
  by_contra! h
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  have hy' := mem_compl.mp hy
  apply hy'
  have p := conn T (by omega) x y
  clear hy hy'
  induction p with
  | refl => exact hx
  | @tail u v _ adj ihu =>
    obtain ⟨e, he, h⟩ := adj
    by_contra hn
    apply he
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.symm ▸ ihu, b.symm ▸ hn⟩
    · exact Or.inr ⟨b.symm ▸ ihu, a.symm ▸ hn⟩

private lemma parity_cut (tail head : E → V)
    (C : E → Finset V → ℤ) (D : E → V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (hd : ∀ e v, D e v =
      (if tail e = v then 1 else 0) - (if head e = v then 1 else 0))
    (K : Finset V → ℤ) (hk : ∀ S, K S = (∑ e, C e S) + ∑ e, C e Sᶜ)
    (O : Finset V)
    (ho : ∀ v, v ∈ O ↔ ¬(2 : ℤ) ∣ ∑ e, D e v)
    (S : Finset V) : (2 : ℤ) ∣ K S - (S ∩ O).card := by
  have hp : (2 : ℤ) ∣ ∑ v ∈ S, ((∑ e, D e v) - if v ∈ O then 1 else 0) := by
    refine Finset.dvd_sum fun v _ => ?_
    by_cases h : v ∈ O
    · rw [if_pos h]
      have := (ho v).mp h
      omega
    · rw [if_neg h]
      have := mt (ho v).mpr h
      omega
  rw [sum_sub_distrib, incidence_total tail head C D hc hd, sum_boole,
    filter_mem_eq_inter] at hp
  rw [hk]
  omega

private lemma bisection_flow (tail head : E → V)
    (C : E → Finset V → ℤ) (D : E → V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (hd : ∀ e v, D e v =
      (if tail e = v then 1 else 0) - (if head e = v then 1 else 0))
    (K : Finset V → ℤ) (hk : ∀ S, K S = (∑ e, C e S) + ∑ e, C e Sᶜ)
    (O : Finset V)
    (ho : ∀ v, v ∈ O ↔ ¬(2 : ℤ) ∣ ∑ e, D e v)
    (X : Finset V) (hx : 2 * X.card = O.card)
    (bound : ∀ S : Finset V, 3 * (2 * ((S ∩ X).card : ℤ) - (S ∩ O).card) ≤ K S) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  let z (v : V) : ℤ := 2 * (if v ∈ X then 1 else 0) - (if v ∈ O then 1 else 0)
  have hs (S : Finset V) :
      ∑ v ∈ S, z v = 2 * ((S ∩ X).card : ℤ) - (S ∩ O).card := by
    simp only [z, sum_sub_distrib, ← Finset.mul_sum, sum_boole, filter_mem_eq_inter]
  apply flow_of_charge tail head C D hc hd z
  · rw [hs, univ_inter, univ_inter]
    omega
  · intro v
    dsimp only [z]
    by_cases h : v ∈ O
    · have := (ho v).mp h
      rw [if_pos h]
      omega
    · have := mt (ho v).mpr h
      rw [if_neg h]
      omega
  · intro S
    rw [hs, ← hk]
    exact bound S

end

private lemma trace_compl [Fintype V] (S U : Finset V) :
    (Sᶜ ∩ U).card + (S ∩ U).card = U.card := by
  rw [show Sᶜ ∩ U = U \ S by ext; simp [and_comm], inter_comm S U]
  exact card_sdiff_add_card_inter U S

section

private lemma small_obstruction (K : Finset V → ℤ) (O : Finset V)
    (hn : ∀ S, 0 ≤ K S)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (hsmall : O.card ≤ 4) (X : Finset V) (hx : X ⊆ O) (hb : 2 * X.card = O.card)
    (hbad : ¬ (∀ S : Finset V, 3 * (2 * ((S ∩ X).card : ℤ) - (S ∩ O).card) ≤ K S)) :
    O.card = 4 ∧ ∃ A, A ∩ O = X ∧ K A = 4 := by
  push Not at hbad
  obtain ⟨A, hA⟩ := hbad
  have h₁ := card_le_card (inter_subset_right (s₁ := A) (s₂ := X))
  have h₂ : A ∩ X ⊆ A ∩ O := inter_subset_inter_left hx
  have h₃ := card_le_card h₂
  have h₄ := hn A
  have h₅ := hl A (by omega) (by omega)
  have h₆ := hp A
  have ht : A ∩ X = X := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hu : A ∩ X = A ∩ O := eq_of_subset_of_card_le h₂ (by omega)
  exact ⟨by omega, A, hu.symm.trans ht, by omega⟩

/-- Two cuts of size four cannot cross on four odd corners. -/
private lemma no_crossing (K : Finset V → ℤ) (O : Finset V)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (hsub : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B)
    (A B : Finset V) (ha : K A = 4) (hb : K B = 4)
    (hi : ((A ∩ B) ∩ O).card = 1)
    (hu : ((A ∪ B) ∩ O).card = 3) (ho : 4 ≤ O.card) : False := by
  have h1 := hl (A ∩ B) (by omega) (by omega)
  have h2 := hl (A ∪ B) (by omega) (by omega)
  have h3 := hp (A ∩ B)
  have h4 := hp (A ∪ B)
  have h5 := hsub A B
  omega

private lemma small_bisection (K : Finset V → ℤ) (O : Finset V)
    (hn : ∀ S, 0 ≤ K S)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (hsub : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B)
    (he : 2 ∣ O.card) (hsmall : O.card ≤ 4) :
    ∃ X ⊆ O, 2 * X.card = O.card ∧
      ∀ S : Finset V, 3 * (2 * ((S ∩ X).card : ℤ) - (S ∩ O).card) ≤ K S := by
  obtain ⟨X, hx, hsize⟩ := exists_subset_card_eq (s := O) (n := O.card / 2) (by omega)
  have hb : 2 * X.card = O.card := by omega
  by_cases p : ∀ S : Finset V, 3 * (2 * ((S ∩ X).card : ℤ) - (S ∩ O).card) ≤ K S
  · exact ⟨X, hx, hb, p⟩
  obtain ⟨h4, A, hA, ha⟩ := small_obstruction K O hn hl hp hsmall X hx hb p
  obtain ⟨x, ex⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨y, ey⟩ := card_pos.mp (show 0 < (O \ X).card by rw [card_sdiff_of_subset hx]; omega)
  obtain ⟨eyO, eyX⟩ := mem_sdiff.mp ey
  have hxy : x ≠ y := fun h => eyX (h ▸ ex)
  let Y : Finset V := {x, y}
  have hy : Y ⊆ O := insert_subset (hx ex) (singleton_subset_iff.mpr eyO)
  have hy2 : Y.card = 2 := by simp [Y, hxy]
  refine ⟨Y, hy, by omega, ?_⟩
  by_contra q
  obtain ⟨-, B, hB, hbb⟩ := small_obstruction K O hn hl hp hsmall Y hy (by omega) q
  have hi : ((A ∩ B) ∩ O).card = 1 := by
    have heq : (A ∩ B) ∩ O = X ∩ Y := by
      rw [← hA, ← hB]
      ext
      simp only [mem_inter]
      tauto
    have hxy' : X ∩ Y = {x} := by
      ext v
      simp only [Y, mem_inter, mem_insert, mem_singleton]
      grind
    rw [heq, hxy', card_singleton]
  have hu : ((A ∪ B) ∩ O).card = 3 := by
    have t := card_union_add_card_inter (A ∩ O) (B ∩ O)
    rw [← union_inter_distrib_right, show A ∩ O ∩ (B ∩ O) = A ∩ B ∩ O by
      ext
      simp only [mem_inter]
      tauto, hi, hA, hB] at t
    omega
  exact no_crossing K O hl hp hsub A B ha hbb hi hu (by omega)

private lemma extract_pair (K : Finset V → ℤ) (O : Finset V)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (hsub : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B)
    (ho : 4 ≤ O.card)
    (N : Finset V) (hn : 2 ≤ N.card) :
    ∃ P ⊆ N, P.card = 2 ∧
      ∀ A, K A = 4 → (A ∩ O).card = 2 → A ∩ O ⊆ N → A ∩ O = P ∨ A ∩ O ⊆ N \ P := by
  by_cases q : ∃ B, K B = 4 ∧ (B ∩ O).card = 2 ∧ B ∩ O ⊆ N
  · obtain ⟨B, hb, hB, hs⟩ := q
    refine ⟨B ∩ O, hs, hB, fun A ha hA ht => ?_⟩
    by_cases hd : Disjoint (A ∩ O) (B ∩ O)
    · exact Or.inr fun v hv => mem_sdiff.mpr ⟨ht hv, disjoint_left.mp hd hv⟩
    left
    have hpos : 0 < ((A ∩ O) ∩ (B ∩ O)).card :=
      card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
    have hle := card_le_card (inter_subset_left (s₁ := A ∩ O) (s₂ := B ∩ O))
    by_cases hone : ((A ∩ O) ∩ (B ∩ O)).card = 1
    · have hu := card_union_add_card_inter (A ∩ O) (B ∩ O)
      rw [← union_inter_distrib_right] at hu
      have hEq : (A ∩ B) ∩ O = (A ∩ O) ∩ (B ∩ O) := by
        ext
        simp only [mem_inter]
        tauto
      exact (no_crossing K O hl hp hsub A B ha hb (hEq ▸ hone) (by omega) ho).elim
    have h₁ : (A ∩ O) ∩ (B ∩ O) = A ∩ O := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h₂ : (A ∩ O) ∩ (B ∩ O) = B ∩ O := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact h₁.symm.trans h₂
  · obtain ⟨P, hP, h⟩ := exists_subset_card_eq hn
    exact ⟨P, hP, h, fun A ha hA ht => (q ⟨A, ha, hA, ht⟩).elim⟩

private lemma six_pairing (K : Finset V → ℤ) (O : Finset V)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (hsub : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B) (ho : O.card = 6) :
    ∃ P Q R : Finset V, P.card = 2 ∧ Q.card = 2 ∧ R.card = 2 ∧
      P ∪ (Q ∪ R) = O ∧ ∀ A, K A = 4 → (A ∩ O).card = 2 →
      (A ∩ O = P ∨ A ∩ O = Q ∨ A ∩ O = R) := by
  obtain ⟨P, hpO, hp2, hp'⟩ := extract_pair K O hl hp hsub (by omega) O (by omega)
  have h4 : (O \ P).card = 4 := by rw [card_sdiff_of_subset hpO]; omega
  obtain ⟨Q, hqO, hq2, hq'⟩ := extract_pair K O hl hp hsub (by omega) (O \ P) (by omega)
  let R := (O \ P) \ Q
  have hr2 : R.card = 2 := by dsimp only [R]; rw [card_sdiff_of_subset hqO]; omega
  refine ⟨P, Q, R, hp2, hq2, hr2, ?_, fun A ha hA => ?_⟩
  · rw [show Q ∪ R = O \ P from union_sdiff_of_subset hqO, union_sdiff_of_subset hpO]
  rcases hp' A ha hA inter_subset_right with h | h
  · exact Or.inl h
  right
  rcases hq' A ha hA h with g | g
  · exact Or.inl g
  exact Or.inr (eq_of_subset_of_card_le g (by omega))

/-- Four transversals of the three pairs. Every ordered pair of
distinct terminals is separated in that order by some transversal. -/
private lemma six_transversals (K : Finset V → ℤ) (O : Finset V)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (hsub : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B) (ho : O.card = 6) :
    ∃ T : Fin 4 → Finset V, (∀ i, T i ⊆ O) ∧ (∀ i, (T i).card = 3) ∧
      (∀ i A, K A = 4 → (A ∩ O).card = 2 → ((A ∩ O) ∩ T i).card = 1) ∧
      ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ∃ i, x ∈ T i ∧ y ∉ T i := by
  obtain ⟨P, Q, R, hP, hQ, hR, hall, hbad⟩ := six_pairing K O hl hp hsub ho
  obtain ⟨x, a, -, rfl⟩ := card_eq_two.mp hP
  obtain ⟨y, b, -, rfl⟩ := card_eq_two.mp hQ
  obtain ⟨z, c, -, rfl⟩ := card_eq_two.mp hR
  let f : Fin 6 → V := ![x, a, y, b, z, c]
  let J : Fin 4 → Finset (Fin 6) := ![{0,2,4}, {0,3,5}, {1,2,5}, {1,3,4}]
  have full : (univ.image f) = O := by
    rw [show (univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide, ← hall]
    ext v
    simp [f]
    tauto
  have hf : Function.Injective f := by
    have h : Set.InjOn f (↑(univ : Finset (Fin 6))) :=
      injOn_of_card_image_eq (by rw [full, ho]; simp)
    exact fun i j hij => h (mem_univ _) (mem_univ _) hij
  have hJ : ∀ i, (J i).card = 3 := by dsimp only [J]; decide
  have hcut : ∀ i, (({0,1} : Finset (Fin 6)) ∩ J i).card = 1 ∧
      (({2,3} : Finset (Fin 6)) ∩ J i).card = 1 ∧
      (({4,5} : Finset (Fin 6)) ∩ J i).card = 1 := by dsimp only [J]; decide
  have hsep : ∀ u v : Fin 6, u ≠ v → ∃ i, u ∈ J i ∧ v ∉ J i := by dsimp only [J]; decide
  refine ⟨fun i => (J i).image f, fun i => ?_, fun i => ?_, fun i A ha ht => ?_, ?_⟩
  · rw [← full]
    exact image_mono f (subset_univ _)
  · rw [card_image_of_injective _ hf, hJ]
  · rcases hbad A ha ht with h | h | h
    · rw [h, show ({x, a} : Finset V) = ({0,1} : Finset (Fin 6)).image f by simp [f],
        ← image_inter _ _ hf, card_image_of_injective _ hf]
      exact (hcut i).1
    · rw [h, show ({y, b} : Finset V) = ({2,3} : Finset (Fin 6)).image f by simp [f],
        ← image_inter _ _ hf, card_image_of_injective _ hf]
      exact (hcut i).2.1
    · rw [h, show ({z, c} : Finset V) = ({4,5} : Finset (Fin 6)).image f by simp [f],
        ← image_inter _ _ hf, card_image_of_injective _ hf]
      exact (hcut i).2.2
  · intro u hu v hv huv
    rw [← full] at hu hv
    obtain ⟨p, -, rfl⟩ := mem_image.mp hu
    obtain ⟨q, -, rfl⟩ := mem_image.mp hv
    obtain ⟨i, hi, hj⟩ := hsep p q (fun h => huv (congrArg f h))
    refine ⟨i, mem_image_of_mem f hi, fun h => ?_⟩
    obtain ⟨w, hw, he⟩ := mem_image.mp h
    exact hj (hf he ▸ hw)

/-- An edge can leave at most two terminal cells. If it leaves two, the
two terminal codes differ in at least one coordinate of each sign. -/
private lemma count_cells (O : Finset V) (F : Fin 4 → Finset V)
    (sep : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ∃ i, x ∈ F i ∧ y ∉ F i)
    (T : V → Finset V) (ht : ∀ v w, w ∈ T v ↔ ∀ i, w ∈ F i ↔ v ∈ F i)
    (u w : V) :
    (O.filter (fun v => ¬ (u ∈ T v ↔ w ∈ T v))).card ≤
      (univ.filter (fun i => ¬ (u ∈ F i ↔ w ∈ F i))).card := by
  let L := O.filter (fun v => ¬ (u ∈ T v ↔ w ∈ T v))
  let R := univ.filter (fun i => ¬ (u ∈ F i ↔ w ∈ F i))
  let U (z : V) := O.filter fun v => z ∈ T v
  change L.card ≤ R.card
  have hone (z : V) : (U z).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxO, hxz⟩ := mem_filter.mp hx
    obtain ⟨hyO, hyz⟩ := mem_filter.mp hy
    by_contra hne
    obtain ⟨i, hi, hj⟩ := sep x hxO y hyO hne
    exact hj (((ht y z).mp hyz i).mp (((ht x z).mp hxz i).mpr hi))
  have hsub : L ⊆ U u ∪ U w := by
    intro v hv
    simp only [L, U, mem_union, mem_filter] at hv ⊢
    tauto
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  by_contra! h
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < L.card by omega)
  have hr : 0 < R.card := by
    by_contra! h0
    apply (mem_filter.mp hv).2
    have heq (i : Fin 4) : u ∈ F i ↔ w ∈ F i := by
      by_contra neg
      have : 0 < R.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, neg⟩⟩
      omega
    simp only [ht, heq]
  have hu := hone u
  have hw := hone w
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (U u).card by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (U w).card by omega)
  obtain ⟨hxO, hux⟩ := mem_filter.mp hx
  obtain ⟨hyO, hwy⟩ := mem_filter.mp hy
  have hx' := (ht x u).mp hux
  have hy' := (ht y w).mp hwy
  have hxy : x ≠ y := by
    rintro rfl
    apply (mem_filter.mp hv).2
    simp only [ht, hx', hy']
  obtain ⟨i, hi, hi'⟩ := sep x hxO y hyO hxy
  obtain ⟨j, hj, hj'⟩ := sep y hyO x hxO hxy.symm
  have ei : i ∈ R := mem_filter.mpr ⟨mem_univ _, fun f =>
    hi' ((hy' i).mp (f.mp ((hx' i).mpr hi)))⟩
  have ej : j ∈ R := mem_filter.mpr ⟨mem_univ _, fun f =>
    hj' ((hx' j).mp (f.mpr ((hy' j).mpr hj)))⟩
  have eij := card_le_one.mp (show R.card ≤ 1 by omega) i ei j ej
  exact hj' (eij ▸ hi)

variable [Fintype V] [Fintype E]

private lemma count_cuts {I : Type} (tail head : E → V) (C : E → Finset V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (K : Finset V → ℤ) (hk : ∀ S, K S = (∑ e, C e S) + ∑ e, C e Sᶜ)
    (P : Finset I) (W : I → Finset V) :
    ∑ i ∈ P, K (W i) = ∑ e, ((P.filter
      (fun i => ¬ (tail e ∈ W i ↔ head e ∈ W i))).card : ℤ) := by
  simp_rw [hk, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  by_cases t : tail e ∈ W i <;> by_cases h : head e ∈ W i <;> simp [hc, t, h]

private lemma four_cuts_lower_bound (tail head : E → V) (C : E → Finset V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (K : Finset V → ℤ) (hk : ∀ S, K S = (∑ e, C e S) + ∑ e, C e Sᶜ)
    (O : Finset V)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (ho : O.card = 6) (F : Fin 4 → Finset V)
    (sep : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ∃ i, x ∈ F i ∧ y ∉ F i) :
    30 ≤ ∑ i, K (F i) := by
  let T (v : V) := univ.filter (fun w => ∀ i, w ∈ F i ↔ v ∈ F i)
  have ht (v w : V) : w ∈ T v ↔ ∀ i, w ∈ F i ↔ v ∈ F i := by simp [T]
  have hsingle (v : V) (hv : v ∈ O) : (T v ∩ O).card = 1 := by
    have heq : T v ∩ O = {v} := by
      ext w
      rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨h, hw⟩
        by_contra hn
        obtain ⟨i, hi, hi'⟩ := sep w hw v hv hn
        exact hi' (((ht v w).mp h i).mp hi)
      · rintro rfl
        exact ⟨(ht _ _).mpr fun _ => Iff.rfl, hv⟩
    rw [heq, card_singleton]
  calc
    (30 : ℤ) = ∑ _v ∈ O, (5 : ℤ) := by simp [ho]
    _ ≤ ∑ v ∈ O, K (T v) := by
      refine sum_le_sum fun v hv => ?_
      have := hsingle v hv
      have := hp (T v)
      have := hl (T v) (by omega) (by omega)
      omega
    _ ≤ ∑ i, K (F i) := by
      rw [count_cuts tail head C hc K hk, count_cuts tail head C hc K hk]
      refine sum_le_sum fun e _ => ?_
      exact_mod_cast count_cells O F sep T ht (tail e) (head e)

private lemma six_obstruction (K : Finset V → ℤ) (O : Finset V)
    (hn : ∀ S, 0 ≤ K S)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (hsy : ∀ S : Finset V, K Sᶜ = K S) (ho : O.card = 6)
    (X : Finset V) (hx : X ⊆ O) (hx3 : X.card = 3)
    (hT : ∀ A, K A = 4 → (A ∩ O).card = 2 → ((A ∩ O) ∩ X).card = 1)
    (hbad : ¬ (∀ S : Finset V, 3 * (2 * ((S ∩ X).card : ℤ) - (S ∩ O).card) ≤ K S)) :
    ∃ S, S ∩ O = X ∧ K S ≤ 7 := by
  push Not at hbad
  obtain ⟨S, hs⟩ := hbad
  have h₁ := card_le_card (inter_subset_right (s₁ := S) (s₂ := X))
  have h₂ : S ∩ X ⊆ S ∩ O := inter_subset_inter_left hx
  have h₃ := card_le_card h₂
  have h₄ := hn S
  have h₅ := hl S (by omega) (by omega)
  have h₆ := hp S
  have trace (A : Finset V) (ha : K A = 4) (ha2 : (A ∩ O).card = 2) :
      (A ∩ X).card = 1 := by
    have t := hT A ha ha2
    rwa [inter_assoc, inter_eq_right.mpr hx] at t
  have h3 : (S ∩ O).card = 3 := by
    by_cases h2 : (S ∩ O).card = 2
    · have := trace S (by omega) h2
      omega
    by_cases h4 : (S ∩ O).card = 4
    · have := trace_compl S O
      have := trace_compl S X
      have := trace Sᶜ (by rw [hsy]; omega) (by omega)
      omega
    omega
  have ht : S ∩ X = X := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hu : S ∩ X = S ∩ O := eq_of_subset_of_card_le h₂ (by omega)
  exact ⟨S, hu.symm.trans ht, by omega⟩

private lemma six_bisection (tail head : E → V) (C : E → Finset V → ℤ)
    (hc : ∀ e S, C e S = if tail e ∈ S ∧ head e ∉ S then 1 else 0)
    (K : Finset V → ℤ) (hk : ∀ S, K S = (∑ e, C e S) + ∑ e, C e Sᶜ)
    (O : Finset V)
    (hn : ∀ S, 0 ≤ K S)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (hsub : ∀ A B, K (A ∪ B) + K (A ∩ B) ≤ K A + K B)
    (hsy : ∀ S : Finset V, K Sᶜ = K S) (ho : O.card = 6) :
    ∃ X ⊆ O, 2 * X.card = O.card ∧
      ∀ S : Finset V, 3 * (2 * ((S ∩ X).card : ℤ) - (S ∩ O).card) ≤ K S := by
  obtain ⟨T, hT, hsize, ht, hsep⟩ := six_transversals K O hl hp hsub ho
  by_contra h
  have bad (i : Fin 4) : ∃ S, S ∩ O = T i ∧ K S ≤ 7 := by
    apply six_obstruction K O hn hl hp hsy ho (T i) (hT i) (hsize i) (ht i)
    exact fun ok => h ⟨T i, hT i, by rw [hsize, ho], ok⟩
  choose F hF hkF using bad
  have sep (x : V) (hx : x ∈ O) (y : V) (hy : y ∈ O) (hne : x ≠ y) :
      ∃ i, x ∈ F i ∧ y ∉ F i := by
    obtain ⟨i, hi, hi'⟩ := hsep x hx y hy hne
    rw [← hF] at hi hi'
    exact ⟨i, (mem_inter.mp hi).1, fun h => hi' (mem_inter.mpr ⟨h, hy⟩)⟩
  have lower := four_cuts_lower_bound tail head C hc K hk O hl hp ho F sep
  have upper : ∑ i, K (F i) ≤ (28 : ℤ) := calc
    _ ≤ ∑ _i : Fin 4, (7 : ℤ) := sum_le_sum fun i _ => hkF i
    _ = _ := by norm_num
  omega

end

private lemma eight_constraints (K : Finset V → ℤ) (O : Finset V)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hp : ∀ S, (2 : ℤ) ∣ K S - (S ∩ O).card)
    (ho : O.card = 8) (X : Finset V)
    (hx : (∀ S, K S = 4 → 2 * (S ∩ X).card = (S ∩ O).card) ∧
      (∀ S, (S ∩ O).card = 3 → K S ≤ 7 → 1 ≤ (S ∩ X).card ∧ (S ∩ X).card ≤ 2) ∧
      (∀ S, (S ∩ O).card = 4 → K S ≤ 10 → 1 ≤ (S ∩ X).card ∧ (S ∩ X).card ≤ 3)) :
    ∀ S : Finset V, 2 ≤ (S ∩ O).card → 2 * (S ∩ O).card ≤ O.card →
        K S < 3 * ((S ∩ O).card : ℤ) →
        3 * |2 * ((S ∩ X).card : ℤ) - (S ∩ O).card| ≤ K S := by
  intro S a b c
  rw [abs_eq_max_neg]
  obtain ⟨hd, ht, hq⟩ := hx
  have hm := hl S (by omega) (by omega)
  have h := hp S
  by_cases z : K S = 4
  · have := hd S z
    omega
  by_cases w : (S ∩ O).card = 3
  · have := ht S w (by omega)
    omega
  have := hq S (by omega) (by omega)
  omega

private lemma extend_half [Fintype V] (K : Finset V → ℤ) (O : Finset V)
    (hl : ∀ S, 0 < (S ∩ O).card → (S ∩ O).card < O.card → 4 ≤ K S)
    (hn : ∀ S, 0 ≤ K S) (hsy : ∀ S : Finset V, K Sᶜ = K S)
    (X : Finset V) (hx : X ⊆ O) (hb : 2 * X.card = O.card)
    (good : ∀ S : Finset V, 2 ≤ (S ∩ O).card → 2 * (S ∩ O).card ≤ O.card →
        K S < 3 * ((S ∩ O).card : ℤ) →
        3 * |2 * ((S ∩ X).card : ℤ) - (S ∩ O).card| ≤ K S) :
    ∀ S : Finset V, 3 * (2 * ((S ∩ X).card : ℤ) - (S ∩ O).card) ≤ K S := by
  have suffices_half (S : Finset V) (hS : 2 * (S ∩ O).card ≤ O.card) :
      3 * |2 * ((S ∩ X).card : ℤ) - (S ∩ O).card| ≤ K S := by
    have hxo : (S ∩ X).card ≤ (S ∩ O).card :=
      card_le_card (inter_subset_inter_left hx)
    by_cases ht : K S < 3 * ((S ∩ O).card : ℤ)
    · have := hn S
      have := hl S (by omega) (by omega)
      exact good S (by omega) hS ht
    rw [abs_eq_max_neg]
    omega
  intro S
  by_cases b : 2 * (S ∩ O).card ≤ O.card
  · have ha := suffices_half S b
    rw [abs_eq_max_neg] at ha
    omega
  have := trace_compl S O
  have := trace_compl S X
  have c := suffices_half Sᶜ (by omega)
  rw [hsy, abs_eq_max_neg] at c
  omega

/-- Eight odd vertices. Bisect every four-cut on the odd vertices and
avoid monochromatic triples or quadruples behind the indicated small cuts. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    4 ≤ Fintype.card V →
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 5 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
    ∀ (K : Finset V → ℤ) (O : Finset V),
    (∀ S, K S = ((univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card : ℤ)) →
    (∀ v, v ∈ O ↔ ¬(2 : ℤ) ∣ K {v}) → O.card = 8 →
      ∃ X ⊆ O, 2 * X.card = O.card ∧
      (∀ S, K S = 4 → 2 * (S ∩ X).card = (S ∩ O).card) ∧
      (∀ S, (S ∩ O).card = 3 → K S ≤ 7 → 1 ≤ (S ∩ X).card ∧ (S ∩ X).card ≤ 2) ∧
      (∀ S, (S ∩ O).card = 4 → K S ≤ 10 → 1 ≤ (S ∩ X).card ∧ (S ∩ X).card ≤ 3)

/-- At least ten odd vertices. Only the side with at most half of the
odd vertices needs to be tested, and only below three times its size. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    4 ≤ Fintype.card V →
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 5 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
    ∀ (K : Finset V → ℤ) (O : Finset V),
    (∀ S, K S = ((univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card : ℤ)) →
    (∀ v, v ∈ O ↔ ¬(2 : ℤ) ∣ K {v}) → 10 ≤ O.card →
      ∃ X ⊆ O, 2 * X.card = O.card ∧
      ∀ S : Finset V, 2 ≤ (S ∩ O).card → 2 * (S ∩ O).card ≤ O.card →
        K S < 3 * ((S ∩ O).card : ℤ) →
        3 * |2 * ((S ∩ X).card : ℤ) - (S ∩ O).card| ≤ K S

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R1_H1_R1.H1 := by
  intro h8 h10 V E _ _ _ tail head hv conn disc loops single
  let C (e : E) (S : Finset V) : ℤ := if tail e ∈ S ∧ head e ∉ S then 1 else 0
  let D (e : E) (v : V) : ℤ :=
    (if tail e = v then 1 else 0) - (if head e = v then 1 else 0)
  let K (S : Finset V) := (∑ e, C e S) + ∑ e, C e Sᶜ
  let O := univ.filter (fun v => ¬(2 : ℤ) ∣ ∑ e, D e v)
  have ho (v : V) : v ∈ O ↔ ¬(2 : ℤ) ∣ ∑ e, D e v := by simp only [O, mem_filter, mem_univ, true_and]
  have kt (S : Finset V) :
      K S = ((univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card : ℤ) := by
    dsimp only [K]
    rw [← sum_add_distrib, ← sum_boole]
    refine sum_congr rfl (fun e _ => ?_)
    by_cases a : tail e ∈ S <;> by_cases b : head e ∈ S <;> simp [C, a, b]
  have hn (S : Finset V) : 0 ≤ K S := by rw [kt]; positivity
  have hl (S : Finset V) (ha : 0 < (S ∩ O).card) (hb : (S ∩ O).card < O.card) : 4 ≤ K S := by
    apply cut_minimum tail head C (fun _ _ => rfl) K (fun _ => rfl) conn S
    · exact (card_pos.mp ha).mono inter_subset_left
    · have c := trace_compl S O
      exact (card_pos.mp (show 0 < (Sᶜ ∩ O).card by omega)).mono inter_subset_left
  have hp := parity_cut tail head C D (fun _ _ => rfl) (fun _ _ => rfl) K (fun _ => rfl) O ho
  have he : 2 ∣ O.card := by
    have h := hp univ
    rw [kt, univ_inter] at h
    simp only [mem_univ, iff_self, not_true_eq_false, filter_false, card_empty,
      Nat.cast_zero, zero_sub] at h
    omega
  have hok (v : V) : v ∈ O ↔ ¬(2 : ℤ) ∣ K {v} := by
    have h := hp {v}
    by_cases e : v ∈ O
    · have t : ({v} : Finset V) ∩ O = {v} := inter_eq_left.mpr (singleton_subset_iff.mpr e)
      rw [t, card_singleton] at h
      exact iff_of_true e (by omega)
    · have t : ({v} : Finset V) ∩ O = ∅ := by ext; simp; grind
      rw [t, card_empty] at h
      exact iff_of_false e (by omega)
  have hsub := undirected_submodular tail head C (fun _ _ => rfl) K (fun _ => rfl)
  have hsy (S : Finset V) : K Sᶜ = K S := by simp only [K, compl_compl, add_comm]
  have existsX : ∃ X ⊆ O, 2 * X.card = O.card ∧
      ∀ S : Finset V, 3 * (2 * ((S ∩ X).card : ℤ) - (S ∩ O).card) ≤ K S := by
    by_cases a : O.card ≤ 4
    · exact small_bisection K O hn hl hp hsub he a
    by_cases b : O.card = 6
    · exact six_bisection tail head C (fun _ _ => rfl) K (fun _ => rfl) O hn hl hp hsub hsy b
    by_cases c : O.card = 8
    · obtain ⟨X, hx, hb, hs⟩ := h8 V E tail head hv conn disc loops single K O kt hok c
      exact ⟨X, hx, hb, extend_half K O hl hn hsy X hx hb (eight_constraints K O hl hp c X hs)⟩
    obtain ⟨X, hx, hb, hs⟩ := h10 V E tail head hv conn disc loops single K O kt hok (by omega)
    exact ⟨X, hx, hb, extend_half K O hl hn hsy X hx hb hs⟩
  obtain ⟨X, -, hb, hs⟩ := existsX
  exact bisection_flow tail head C D (fun _ _ => rfl) (fun _ _ => rfl) K
    (fun _ => rfl) O ho X hb hs

end OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1
