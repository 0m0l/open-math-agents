import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @theSoenke

/-!
Reduction `R1` of `OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1.H1` (`deg8` on `Fin 24`).

Proves four structural eliminations / strengthenings with zero `sorry`:
1. `α(H) ≤ 10` (kills independent sets of size 11).
2. Strengthened edge `R`-maxcut bound: for every edge `uv` and every 2-coloring `cR` of
   `R = V \ (N(u) ∪ N(v))`, `44 + 2 * cut(H[R], cR) ≤ ∑_{x ∈ R} deg(x)`.
3. No homomorphism from `H` to the Grötzsch graph (via the 5-cut edge partition + `hnoC5` + `hnoW8`).
4. For every 5-cycle `C`, `|D(C)| ≥ 3` and `∑_{i} deg(C_i) ≤ 45` (kills all `|D| ≤ 2` partitions).

Splits the remaining problem into `H1` (3-colorable, color class sizes in `[5, 10]`)
and `H2` (non-3-colorable, `χ(H) ≥ 4`, no Grötzsch homomorphism).
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

private noncomputable def bad24 (H : SimpleGraph (Fin 24)) (c : Fin 24 → Bool) : ℕ :=
  ∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v ∧ c u = c v then 1 else 0

private lemma tf24 {H : SimpleGraph (Fin 24)} (h : H.CliqueFree 3) {a b c : Fin 24}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : False :=
  h {a, b, c} ⟨by intro x hx y hy hxy; simp at hx hy; rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;> first | exact absurd rfl hxy | assumption | exact hab.symm | exact hac.symm | exact hbc.symm,
    by rw [card_insert_of_notMem, card_pair (H.ne_of_adj hbc)]; simp [H.ne_of_adj hab, H.ne_of_adj hac]⟩

private lemma bad24_even (H : SimpleGraph (Fin 24)) (c : Fin 24 → Bool) :
    Even (bad24 H c) := by
  let M : SimpleGraph (Fin 24) :=
    { Adj := fun u v => H.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩ }
  have hsum : bad24 H c = ∑ u : Fin 24, M.degree u := by
    unfold bad24
    apply sum_congr rfl; intro u _
    rw [← M.card_neighborFinset_eq_degree, M.neighborFinset_eq_filter, card_filter]
  rw [hsum, M.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

private lemma bad24_ge44 {H : SimpleGraph (Fin 24)}
    (hbad : ∀ c : Fin 24 → Bool, 42 < bad24 H c) (c : Fin 24 → Bool) :
    44 ≤ bad24 H c := by
  obtain ⟨k, hk⟩ := bad24_even H c
  have hgt := hbad c
  omega

private lemma double_sum_eq_twice_edges (H : SimpleGraph (Fin 24)) :
    (∑ u : Fin 24, ∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0) = 2 * H.edgeFinset.card := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl; intro u _
  rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]

private def allThrough (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n + 1 => p (n + 1) && allThrough p n

private lemma allThrough_sound {p : ℕ → Bool} {n x : ℕ}
    (h : allThrough p n = true) (hx : x ≤ n) : p x = true := by
  induction n with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; exact h
  | succ m ih =>
    simp only [allThrough, Bool.and_eq_true] at h
    by_cases hxm : x = m + 1
    · subst hxm; exact h.1
    · exact ih h.2 (by omega)

/- ### Kill 1: `α(H) ≤ 10` -/

private lemma alpha_le_10 {H : SimpleGraph (Fin 24)}
    (h8 : ∀ v : Fin 24, 8 ≤ H.degree v)
    (h10 : ∀ v : Fin 24, H.degree v ≤ 10)
    (hind : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card)
    (I : Finset (Fin 24)) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) :
    I.card ≤ 10 := by
  by_contra h11
  push Not at h11
  have hI_sum : 8 * I.card ≤ ∑ u ∈ I, H.degree u := by
    calc 8 * I.card = ∑ _u ∈ I, (8 : ℕ) := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ u ∈ I, H.degree u := sum_le_sum fun u _ => h8 u
  have hcap := hind I hI
  have hcomp_card : (univ \ I).card = 24 - I.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hcomp_sum : ∑ u ∈ univ \ I, H.degree u ≤ 10 * (24 - I.card) := by
    calc ∑ u ∈ univ \ I, H.degree u ≤ ∑ _u ∈ univ \ I, (10 : ℕ) := sum_le_sum fun u _ => h10 u
      _ = 10 * (24 - I.card) := by rw [sum_const, hcomp_card, smul_eq_mul]; ring
  have hsplit : (∑ u ∈ I, H.degree u) + (∑ u ∈ univ \ I, H.degree u) = 2 * H.edgeFinset.card := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ I),
      H.sum_degrees_eq_twice_card_edges]
  have hI24 : I.card ≤ 24 := by
    calc I.card ≤ (univ : Finset (Fin 24)).card := card_le_card (subset_univ I)
      _ = 24 := by simp
  omega

/- ### Kill 2: Strengthened Edge `R`-MaxCut Bound -/

private lemma sum_split_WR {W R : Finset (Fin 24)} (hdis : Disjoint W R) (hun : W ∪ R = univ)
    (f : Fin 24 → Fin 24 → ℕ) :
    (∑ x : Fin 24, ∑ y : Fin 24, f x y) =
      (∑ x ∈ W, ∑ y ∈ W, f x y) + (∑ x ∈ W, ∑ y ∈ R, f x y) +
      (∑ x ∈ R, ∑ y ∈ W, f x y) + (∑ x ∈ R, ∑ y ∈ R, f x y) := by
  have h1 : ∀ x : Fin 24, (∑ y : Fin 24, f x y) = (∑ y ∈ W, f x y) + (∑ y ∈ R, f x y) := by
    intro x; rw [← hun, sum_union hdis]
  calc (∑ x : Fin 24, ∑ y : Fin 24, f x y)
      = ∑ x : Fin 24, ((∑ y ∈ W, f x y) + (∑ y ∈ R, f x y)) := sum_congr rfl fun x _ => h1 x
    _ = (∑ x ∈ W, ((∑ y ∈ W, f x y) + (∑ y ∈ R, f x y))) +
        (∑ x ∈ R, ((∑ y ∈ W, f x y) + (∑ y ∈ R, f x y))) := by rw [← hun, sum_union hdis]
    _ = _ := by rw [sum_add_distrib, sum_add_distrib]; ring

private lemma sum_deg_split_WR {H : SimpleGraph (Fin 24)} {W R : Finset (Fin 24)}
    (hdisWR : Disjoint W R) (hunWR : W ∪ R = univ) (cR : Fin 24 → Bool) :
    ∑ x ∈ R, H.degree x =
      (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0) +
      (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then (1 : ℕ) else 0) +
      (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x ≠ cR y then (1 : ℕ) else 0) := by
  have h1' : ∀ x ∈ R, H.degree x =
      (∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0) +
      ((∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then (1 : ℕ) else 0) +
       (∑ y ∈ R, if H.Adj x y ∧ cR x ≠ cR y then (1 : ℕ) else 0)) := by
    intro x _
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter,
      ← hunWR, sum_union hdisWR]
    have hR : (∑ y ∈ R, if H.Adj x y then (1 : ℕ) else 0) =
        (∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then (1 : ℕ) else 0) +
        (∑ y ∈ R, if H.Adj x y ∧ cR x ≠ cR y then (1 : ℕ) else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro y _
      by_cases hxy : H.Adj x y <;> by_cases hce : cR x = cR y <;> simp [hxy, hce]
    rw [hR]
  rw [sum_congr rfl h1', sum_add_distrib, sum_add_distrib, add_assoc]

private lemma edge_R_maxcut_cap {H : SimpleGraph (Fin 24)} (tri : H.CliqueFree 3)
    (hbad : ∀ c : Fin 24 → Bool, 42 < bad24 H c)
    {u v : Fin 24} (huv : H.Adj u v) (cR : Fin 24 → Bool) :
    44 + (∑ x ∈ univ \ (H.neighborFinset u ∪ H.neighborFinset v),
      ∑ y ∈ univ \ (H.neighborFinset u ∪ H.neighborFinset v),
        if H.Adj x y ∧ cR x ≠ cR y then (1 : ℕ) else 0) ≤
    ∑ x ∈ univ \ (H.neighborFinset u ∪ H.neighborFinset v), H.degree x := by
  set A := H.neighborFinset u
  set B := H.neighborFinset v
  set W := A ∪ B
  set R := univ \ W
  have hdisAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    exact tf24 tri huv ((mem_neighborFinset _ _ _).1 hxA) ((mem_neighborFinset _ _ _).1 hxB)
  have hdisWR : Disjoint W R := disjoint_sdiff
  have hunWR : W ∪ R = univ := union_sdiff_of_subset (subset_univ W)
  let c1 (x : Fin 24) : Bool := if x ∈ A then true else if x ∈ B then false else cR x
  let c2 (x : Fin 24) : Bool := if x ∈ A then true else if x ∈ B then false else !cR x
  have h1 := bad24_ge44 hbad c1
  have h2 := bad24_ge44 hbad c2
  have hc_W : ∀ x ∈ W, c1 x = c2 x := by
    intro x hx; rcases mem_union.1 hx with hxA | hxB
    · simp [c1, c2, hxA]
    · have hxA : x ∉ A := Finset.disjoint_right.1 hdisAB hxB
      simp [c1, c2, hxA, hxB]
  have hc_R1 : ∀ x ∈ R, c1 x = cR x := by
    intro x hx
    have hxW : x ∉ W := (mem_sdiff.1 hx).2
    have hxA : x ∉ A := fun h => hxW (mem_union.2 (Or.inl h))
    have hxB : x ∉ B := fun h => hxW (mem_union.2 (Or.inr h))
    simp [c1, hxA, hxB]
  have hc_R2 : ∀ x ∈ R, c2 x = !cR x := by
    intro x hx
    have hxW : x ∉ W := (mem_sdiff.1 hx).2
    have hxA : x ∉ A := fun h => hxW (mem_union.2 (Or.inl h))
    have hxB : x ∉ B := fun h => hxW (mem_union.2 (Or.inr h))
    simp [c2, hxA, hxB]
  have hWW1 : (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y ∧ c1 x = c1 y then (1 : ℕ) else 0) = 0 := by
    apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
    split_ifs with hxy
    · exfalso
      rcases mem_union.1 hx with hxA | hxB <;> rcases mem_union.1 hy with hyA | hyB
      · exact tf24 tri ((mem_neighborFinset _ _ _).1 hxA) ((mem_neighborFinset _ _ _).1 hyA) hxy.1
      · have hyA : y ∉ A := Finset.disjoint_right.1 hdisAB hyB
        have hcx : c1 x = true := by simp [c1, hxA]
        have hcy : c1 y = false := by simp [c1, hyA, hyB]
        rw [hcx, hcy] at hxy; exact Bool.noConfusion hxy.2
      · have hxA : x ∉ A := Finset.disjoint_right.1 hdisAB hxB
        have hcx : c1 x = false := by simp [c1, hxA, hxB]
        have hcy : c1 y = true := by simp [c1, hyA]
        rw [hcx, hcy] at hxy; exact Bool.noConfusion hxy.2
      · exact tf24 tri ((mem_neighborFinset _ _ _).1 hxB) ((mem_neighborFinset _ _ _).1 hyB) hxy.1
    · rfl
  have hWW2 : (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y ∧ c2 x = c2 y then (1 : ℕ) else 0) = 0 := by
    trans (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y ∧ c1 x = c1 y then (1 : ℕ) else 0)
    · apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
      rw [hc_W x hx, hc_W y hy]
    · exact hWW1
  have hWR_sum : (∑ x ∈ W, ∑ y ∈ R, if H.Adj x y ∧ c1 x = c1 y then (1 : ℕ) else 0) +
      (∑ x ∈ W, ∑ y ∈ R, if H.Adj x y ∧ c2 x = c2 y then (1 : ℕ) else 0) =
      ∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0 := by
    rw [← sum_add_distrib]
    have hstep : ∀ x ∈ W,
        (∑ y ∈ R, if H.Adj x y ∧ c1 x = c1 y then (1 : ℕ) else 0) +
        (∑ y ∈ R, if H.Adj x y ∧ c2 x = c2 y then (1 : ℕ) else 0) =
        ∑ y ∈ R, if H.Adj x y then (1 : ℕ) else 0 := by
      intro x hx
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro y hy
      rw [← hc_W x hx, hc_R1 y hy, hc_R2 y hy]
      by_cases hxy : H.Adj x y
      · cases c1 x <;> cases cR y <;> simp [hxy]
      · simp [hxy]
    rw [sum_congr rfl hstep, sum_comm]
    apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _; simp [H.adj_comm x y]
  have hRW_sum : (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c1 x = c1 y then (1 : ℕ) else 0) +
      (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c2 x = c2 y then (1 : ℕ) else 0) =
      ∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro y hy
    rw [← hc_W y hy, hc_R1 x hx, hc_R2 x hx]
    by_cases hxy : H.Adj x y
    · cases c1 y <;> cases cR x <;> simp [hxy]
    · simp [hxy]
  have hRR_sum : (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c1 x = c1 y then (1 : ℕ) else 0) +
      (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c2 x = c2 y then (1 : ℕ) else 0) =
      2 * (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then (1 : ℕ) else 0) := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro x hx
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro y hy
    rw [hc_R1 x hx, hc_R1 y hy, hc_R2 x hx, hc_R2 y hy]
    by_cases hxy : H.Adj x y
    · cases cR x <;> cases cR y <;> simp [hxy]
    · simp [hxy]
  have hbad_sum : bad24 H c1 + bad24 H c2 =
      2 * (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0) +
      2 * (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then (1 : ℕ) else 0) := by
    have hs1 : bad24 H c1 = (∑ x ∈ W, ∑ y ∈ R, if H.Adj x y ∧ c1 x = c1 y then 1 else 0) +
        (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c1 x = c1 y then 1 else 0) +
        (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c1 x = c1 y then 1 else 0) := by
      unfold bad24; rw [sum_split_WR hdisWR hunWR, hWW1, zero_add]
    have hs2 : bad24 H c2 = (∑ x ∈ W, ∑ y ∈ R, if H.Adj x y ∧ c2 x = c2 y then 1 else 0) +
        (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c2 x = c2 y then 1 else 0) +
        (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c2 x = c2 y then 1 else 0) := by
      unfold bad24; rw [sum_split_WR hdisWR hunWR, hWW2, zero_add]
    rw [hs1, hs2]
    have hcomb : ∀ a1 b1 c1' a2 b2 c2' : ℕ, (a1 + b1 + c1') + (a2 + b2 + c2') =
        (a1 + a2) + (b1 + b2) + (c1' + c2') := fun _ _ _ _ _ _ => by ring
    rw [hcomb, hWR_sum, hRW_sum, hRR_sum]; ring
  have hdegR := @sum_deg_split_WR H _ _ hdisWR hunWR cR
  have h88 : 88 ≤ 2 * (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0) +
      2 * (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then (1 : ℕ) else 0) := by
    rw [← hbad_sum]; exact Nat.add_le_add h1 h2
  rw [hdegR]
  generalize (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then (1 : ℕ) else 0) = a at h88 ⊢
  generalize (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then (1 : ℕ) else 0) = b at h88 ⊢
  generalize (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x ≠ cR y then (1 : ℕ) else 0) = c at ⊢
  omega

/- ### Kill 3: No Grötzsch Homomorphism -/

private def GrotzschAdj (a b : Fin 11) : Bool :=
  (a.val == 10 && 5 ≤ b.val && b.val < 10) ||
  (b.val == 10 && 5 ≤ a.val && a.val < 10) ||
  (a.val < 10 && b.val < 10 && (a.val < 5 || b.val < 5) &&
    ((a.val + 1) % 5 == b.val % 5 || (b.val + 1) % 5 == a.val % 5))

private def grCut (k : Fin 5) (a : Fin 11) : Bool :=
  if a.val == 10 then false
  else if 5 ≤ a.val then decide (a.val - 5 ≠ k.val)
  else decide (a.val = (k.val + 1) % 5 ∨ a.val = (k.val + 4) % 5)

private lemma grotzsch_tf : ∀ a b c : Fin 11,
    !(GrotzschAdj a b && GrotzschAdj b c && GrotzschAdj a c) := by decide

private lemma grotzsch_symm : ∀ a b : Fin 11, GrotzschAdj a b = GrotzschAdj b a := by decide

private lemma grotzsch_irrefl : ∀ a : Fin 11, GrotzschAdj a a = false := by decide

private def grToW8 (a : Fin 11) : Fin 8 :=
  match a.val with
  | 1 => 0 | 2 => 3 | 3 => 7 | 4 => 2 | 5 => 5
  | 6 => 6 | 7 => 4 | 8 => 6 | 9 => 4 | 10 => 1
  | _ => 0

private def grRot (r : Fin 5) (a : Fin 11) : Fin 11 :=
  if a.val = 10 then 10
  else if a.val < 5 then ⟨(a.val + r.val) % 5, by omega⟩
  else ⟨5 + (a.val - 5 + r.val) % 5, by omega⟩

private def grRefl (a : Fin 11) : Fin 11 :=
  if a.val = 10 then 10
  else if a.val < 5 then ⟨(5 - a.val) % 5, by omega⟩
  else ⟨5 + (5 - (a.val - 5)) % 5, by omega⟩

private lemma grRot_adj_iff : ∀ r : Fin 5, ∀ a b : Fin 11,
    GrotzschAdj a b = GrotzschAdj (grRot r a) (grRot r b) := by decide

private lemma grRefl_adj_iff : ∀ a b : Fin 11,
    GrotzschAdj a b = GrotzschAdj (grRefl a) (grRefl b) := by decide

private lemma grRot_inj : ∀ r : Fin 5, ∀ a b : Fin 11, grRot r a = grRot r b → a = b := by decide

private lemma grToW8_hom : ∀ a b : Fin 11, a.val ≠ 0 → b.val ≠ 0 → GrotzschAdj a b = true →
    (grToW8 b = grToW8 a + 3 ∨ grToW8 b = grToW8 a + 4 ∨ grToW8 b = grToW8 a + 5) := by decide

private lemma grRefl_eq10 : ∀ a : Fin 11, grRefl a = 10 ↔ a = 10 := by decide
private lemma grRefl_eq0 : ∀ a : Fin 11, grRefl a = 0 ↔ a = 0 := by decide
private lemma grRefl_eq1 : ∀ a : Fin 11, grRefl a = 1 ↔ a = 4 := by decide
private lemma grRefl_eq4 : ∀ a : Fin 11, grRefl a = 4 ↔ a = 1 := by decide
private lemma grRot_cancel_w : ∀ r k : Fin 5, grRot (-r) ⟨(k + r).val, by omega⟩ = ⟨k.val, by omega⟩ := by decide
private lemma grRot_cancel_0 : ∀ r : Fin 5, grRot (-r) ⟨r.val, by omega⟩ = 0 := by decide
private lemma grRot_zero_iff : ∀ j : Fin 5, ∀ a : Fin 11, (grRot (-j) a).val = 0 → a = ⟨j.val, by omega⟩ := by decide
private lemma grReflRot_w : ∀ r k : Fin 5, ∀ a : Fin 11,
    grRefl (grRot (-r) a) = ⟨k.val, by omega⟩ ↔ a = ⟨(-k + r).val, by omega⟩ := by decide
private lemma gr_c5_proj : ∀ a b : Fin 11, a.val ≠ 10 → b.val ≠ 10 → GrotzschAdj a b = true →
    (⟨a.val % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) + 1 = ⟨b.val % 5, Nat.mod_lt _ (by omega)⟩ ∨
    (⟨b.val % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) + 1 = ⟨a.val % 5, Nat.mod_lt _ (by omega)⟩ := by decide
private lemma gr_u_indep : ∀ x y : Fin 11, 5 ≤ x.val → x.val < 10 → 5 ≤ y.val → y.val < 10 →
    GrotzschAdj x y = false := by decide

private lemma fin11_sum (g : Fin 11 → ℕ) :
    (∑ a : Fin 11, g a) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + g 10))))))))) = _
  ring

private lemma gr_row_sum (a : Fin 11) (val : Fin 11 → ℕ) :
    (∑ b : Fin 11, if GrotzschAdj a b = true then val b else 0) =
      match a.val with
      | 0 => val 1 + val 4 + val 6 + val 9
      | 1 => val 2 + val 0 + val 7 + val 5
      | 2 => val 3 + val 1 + val 8 + val 6
      | 3 => val 4 + val 2 + val 9 + val 7
      | 4 => val 0 + val 3 + val 5 + val 8
      | 5 => val 10 + val 1 + val 4
      | 6 => val 10 + val 2 + val 0
      | 7 => val 10 + val 3 + val 1
      | 8 => val 10 + val 4 + val 2
      | 9 => val 10 + val 0 + val 3
      | _ => val 5 + val 6 + val 7 + val 8 + val 9 := by
  rw [fin11_sum]
  fin_cases a <;> simp [GrotzschAdj] <;> ring

private lemma gr_cut_sum (k : Fin 5) (val : Fin 11 → ℕ) :
    (∑ a : Fin 11, ∑ b : Fin 11,
      if GrotzschAdj a b = true ∧ grCut k a = grCut k b then val a * val b else 0) =
      match k.val with
      | 0 => 2 * (val 10 * val 5 + val 7 * val 1 + val 8 * val 4 + val 2 * val 3)
      | 1 => 2 * (val 10 * val 6 + val 8 * val 2 + val 9 * val 0 + val 3 * val 4)
      | 2 => 2 * (val 10 * val 7 + val 9 * val 3 + val 5 * val 1 + val 4 * val 0)
      | 3 => 2 * (val 10 * val 8 + val 5 * val 4 + val 6 * val 2 + val 0 * val 1)
      | _ => 2 * (val 10 * val 9 + val 6 * val 0 + val 7 * val 3 + val 1 * val 2) := by
  fin_cases k <;>
  · simp only [fin11_sum, GrotzschAdj, grCut]
    norm_num; ring

private def grEdgeCount (w0 : ℕ) (u w : Fin 5 → ℕ) : ℕ :=
  w0 * (u 0 + u 1 + u 2 + u 3 + u 4) +
  (u 0 * (w 1 + w 4) + u 1 * (w 2 + w 0) + u 2 * (w 3 + w 1) + u 3 * (w 4 + w 2) + u 4 * (w 0 + w 3)) +
  (w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0)

private def grCheckU (c0 w0 w1 w2 w3 w4 rem : ℕ) : Bool :=
  let ok0 := 8 ≤ c0 + w1 + w4 && c0 + w1 + w4 ≤ 10
  let ok1 := 8 ≤ c0 + w2 + w0 && c0 + w2 + w0 ≤ 10
  let ok2 := 8 ≤ c0 + w3 + w1 && c0 + w3 + w1 ≤ 10
  let ok3 := 8 ≤ c0 + w4 + w2 && c0 + w4 + w2 ≤ 10
  let ok4 := 8 ≤ c0 + w0 + w3 && c0 + w0 + w3 ≤ 10
  let m0 := if ok0 then rem else 0
  let m1 := if ok1 then rem else 0
  let m2 := if ok2 then rem else 0
  let m3 := if ok3 then rem else 0
  let m4 := if ok4 then rem else 0
  allThrough (fun u0 =>
    allThrough (fun u1 =>
      allThrough (fun u2 =>
        allThrough (fun u3 =>
          if u0 + u1 + u2 + u3 ≤ rem then
            let u4 := rem - (u0 + u1 + u2 + u3)
            if u4 ≤ m4 then
              let d0 := u1 + u4 + w1 + w4
              let d1 := u2 + u0 + w2 + w0
              let d2 := u3 + u1 + w3 + w1
              let d3 := u4 + u2 + w4 + w2
              let d4 := u0 + u3 + w0 + w3
              if 8 ≤ d0 && d0 ≤ 10 && 8 ≤ d1 && d1 ≤ 10 && 8 ≤ d2 && d2 ≤ 10 &&
                 8 ≤ d3 && d3 ≤ 10 && 8 ≤ d4 && d4 ≤ 10 then
                let e := c0 * rem +
                  (u0 * (w1 + w4) + u1 * (w2 + w0) + u2 * (w3 + w1) + u3 * (w4 + w2) + u4 * (w0 + w3)) +
                  (w0 * w1 + w1 * w2 + w2 * w3 + w3 * w4 + w4 * w0)
                if e ≤ 112 then
                  let c_0 := c0 * u0 + u2 * w1 + u3 * w4 + w2 * w3
                  let c_1 := c0 * u1 + u3 * w2 + u4 * w0 + w3 * w4
                  let c_2 := c0 * u2 + u4 * w3 + u0 * w1 + w4 * w0
                  let c_3 := c0 * u3 + u0 * w4 + u1 * w2 + w0 * w1
                  let c_4 := c0 * u4 + u1 * w0 + u2 * w3 + w1 * w2
                  c_0 ≤ 21 || c_1 ≤ 21 || c_2 ≤ 21 || c_3 ≤ 21 || c_4 ≤ 21
                else true
              else true
            else true
          else true) (min m3 (rem - (u0 + u1 + u2))))
        (min m2 (rem - (u0 + u1))))
      (min m1 (rem - u0))) m0

private lemma grCheckU_sound (c0 : ℕ) (w u : Fin 5 → ℕ) (rem : ℕ)
    (hrem : u 0 + u 1 + u 2 + u 3 + u 4 = rem)
    (hcheck : grCheckU c0 (w 0) (w 1) (w 2) (w 3) (w 4) rem = true)
    (hu_deg : ∀ i : Fin 5, 0 < u i → 8 ≤ c0 + w (i + 1) + w (i + 4) ∧ c0 + w (i + 1) + w (i + 4) ≤ 10)
    (hw_deg : ∀ i : Fin 5, 8 ≤ u (i + 1) + u (i + 4) + w (i + 1) + w (i + 4) ∧
      u (i + 1) + u (i + 4) + w (i + 1) + w (i + 4) ≤ 10)
    (he : grEdgeCount c0 u w ≤ 112) :
    c0 * u 0 + u 2 * w 1 + u 3 * w 4 + w 2 * w 3 ≤ 21 ∨
    c0 * u 1 + u 3 * w 2 + u 4 * w 0 + w 3 * w 4 ≤ 21 ∨
    c0 * u 2 + u 4 * w 3 + u 0 * w 1 + w 4 * w 0 ≤ 21 ∨
    c0 * u 3 + u 0 * w 4 + u 1 * w 2 + w 0 * w 1 ≤ 21 ∨
    c0 * u 4 + u 1 * w 0 + u 2 * w 3 + w 1 * w 2 ≤ 21 := by
  unfold grCheckU at hcheck
  dsimp only at hcheck
  have hle_m : ∀ i : Fin 5, u i ≤ if (decide (8 ≤ c0 + w (i + 1) + w (i + 4)) &&
      decide (c0 + w (i + 1) + w (i + 4) ≤ 10)) = true then rem else 0 := by
    intro i
    by_cases h0 : u i = 0
    · omega
    · have hd := hu_deg i (by omega)
      have hok : (decide (8 ≤ c0 + w (i + 1) + w (i + 4)) &&
          decide (c0 + w (i + 1) + w (i + 4) ≤ 10)) = true := by simp [hd.1, hd.2]
      rw [if_pos hok]
      fin_cases i
      · change u 0 ≤ rem; omega
      · change u 1 ≤ rem; omega
      · change u 2 ≤ rem; omega
      · change u 3 ≤ rem; omega
      · change u 4 ≤ rem; omega
  have h0 := allThrough_sound hcheck (hle_m 0)
  have h1 := allThrough_sound h0 (le_min (hle_m 1) (by omega))
  have h2 := allThrough_sound h1 (le_min (hle_m 2) (by omega))
  have h3 := allThrough_sound h2 (le_min (hle_m 3) (by omega))
  have hu4_eq : rem - (u 0 + u 1 + u 2 + u 3) = u 4 := by omega
  have hle_sum : u 0 + u 1 + u 2 + u 3 ≤ rem := by omega
  rw [if_pos hle_sum] at h3
  rw [hu4_eq] at h3
  have hm4 := hle_m 4
  have h4add1 : (4 : Fin 5) + 1 = 0 := by decide
  have h4add4 : (4 : Fin 5) + 4 = 3 := by decide
  rw [h4add1, h4add4] at hm4
  rw [if_pos hm4] at h3
  have hd0 : 8 ≤ u 1 + u 4 + w 1 + w 4 ∧ u 1 + u 4 + w 1 + w 4 ≤ 10 := hw_deg 0
  have hd1 : 8 ≤ u 2 + u 0 + w 2 + w 0 ∧ u 2 + u 0 + w 2 + w 0 ≤ 10 := hw_deg 1
  have hd2 : 8 ≤ u 3 + u 1 + w 3 + w 1 ∧ u 3 + u 1 + w 3 + w 1 ≤ 10 := hw_deg 2
  have hd3 : 8 ≤ u 4 + u 2 + w 4 + w 2 ∧ u 4 + u 2 + w 4 + w 2 ≤ 10 := hw_deg 3
  have hd4 : 8 ≤ u 0 + u 3 + w 0 + w 3 ∧ u 0 + u 3 + w 0 + w 3 ≤ 10 := hw_deg 4
  have hcond : (decide (8 ≤ u 1 + u 4 + w 1 + w 4) && decide (u 1 + u 4 + w 1 + w 4 ≤ 10) &&
      decide (8 ≤ u 2 + u 0 + w 2 + w 0) && decide (u 2 + u 0 + w 2 + w 0 ≤ 10) &&
      decide (8 ≤ u 3 + u 1 + w 3 + w 1) && decide (u 3 + u 1 + w 3 + w 1 ≤ 10) &&
      decide (8 ≤ u 4 + u 2 + w 4 + w 2) && decide (u 4 + u 2 + w 4 + w 2 ≤ 10) &&
      decide (8 ≤ u 0 + u 3 + w 0 + w 3) && decide (u 0 + u 3 + w 0 + w 3 ≤ 10)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  rw [if_pos hcond] at h3
  have he' : c0 * rem +
      (u 0 * (w 1 + w 4) + u 1 * (w 2 + w 0) + u 2 * (w 3 + w 1) + u 3 * (w 4 + w 2) + u 4 * (w 0 + w 3)) +
      (w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0) ≤ 112 := by
    rw [← hrem]; exact he
  rw [if_pos he'] at h3
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
  rcases h3 with (((h | h) | h) | h) | h <;> simp [h]

private def grCheckOneW (w0 w1 w2 w3 w4 : ℕ) : Bool :=
  let W := w0 + w1 + w2 + w3 + w4
  if w0 * w1 + w1 * w2 + w2 * w3 + w3 * w4 + w4 * w0 < 22 then true
  else if w1 + w4 > 10 || w2 + w0 > 10 || w3 + w1 > 10 || w4 + w2 > 10 || w0 + w3 > 10 then true
  else if !(w0 ≤ w1 && w0 ≤ w2 && w0 ≤ w3 && w0 ≤ w4 && w1 ≤ w4) then true
  else
    let checkC (c : ℕ) : Bool :=
      let U := 24 - c - W
      if 8 ≤ U && U ≤ 10 then grCheckU c w0 w1 w2 w3 w4 U else true
    checkC 2 && checkC 3 && checkC 4 && checkC 5

private def grCheckForW (W w0 : ℕ) : Bool :=
  allThrough (fun a1 =>
    let w1 := w0 + a1
    allThrough (fun a2 =>
      let w2 := w0 + a2
      allThrough (fun a3 =>
        let w3 := w0 + a3
        if w0 + w1 + w2 + w3 + w1 ≤ W then
          grCheckOneW w0 w1 w2 w3 (W - (w0 + w1 + w2 + w3))
        else true) (W - (w0 + w1 + w2 + w0 + w1)))
      (W - (w0 + w1 + w0 + w0 + w1)))
    (W - (w0 + w0 + w0 + w0 + w0))

private lemma grChk_11_1 : grCheckForW 11 1 = true := by decide +kernel
private lemma grChk_11_2 : grCheckForW 11 2 = true := by decide +kernel
private lemma grChk_12_1 : grCheckForW 12 1 = true := by decide +kernel
private lemma grChk_12_2 : grCheckForW 12 2 = true := by decide +kernel
private lemma grChk_13_1 : grCheckForW 13 1 = true := by decide +kernel
private lemma grChk_13_2 : grCheckForW 13 2 = true := by decide +kernel
private lemma grChk_14_1 : grCheckForW 14 1 = true := by decide +kernel
private lemma grChk_14_2 : grCheckForW 14 2 = true := by decide +kernel

private lemma c5_small_sum_le21 (w0 w1 w2 w3 w4 : ℕ) (h0 : 1 ≤ w0) (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    (h3 : 1 ≤ w3) (h4 : 1 ≤ w4) (hs : w0 + w1 + w2 + w3 + w4 ≤ 10) :
    w0 * w1 + w1 * w2 + w2 * w3 + w3 * w4 + w4 * w0 ≤ 21 := by
  have hb0 : w0 ≤ 6 := by omega
  have hb1 : w1 ≤ 6 := by omega
  have hb3 : w3 ≤ 6 := by omega
  interval_cases w0 <;> interval_cases w1 <;> interval_cases w3 <;> omega

private lemma ar_not_gt {a b c d n : ℕ} (h : a + b + c + d ≤ n) : ¬ c + d > n := by omega
private lemma ar_sub_sub {a b c : ℕ} (h : a + b + c = 24) : 24 - a - c = b := by omega
private lemma ar_c0_cases {a b c : ℕ} (h : a + b + c = 24) (ha : 2 ≤ a) (hb : 8 ≤ b) (hc : 11 ≤ c) :
    a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
private lemma ar_cut_absurd {x : ℕ} (h : x ≤ 21) (h1 : 42 < 2 * x) : False := by omega

private lemma no_grotzsch_hom {H : SimpleGraph (Fin 24)}
    (hmax : H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H)
    (h8 : ∀ v : Fin 24, 8 ≤ H.degree v)
    (h10 : ∀ v : Fin 24, H.degree v ≤ 10)
    (hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u)
    (hnoW8 : ¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
      (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5))
    (h112 : H.edgeFinset.card ≤ 112)
    (hind : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card)
    (hbad : ∀ c : Fin 24 → Bool, 42 < bad24 H c) :
    ¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v → GrotzschAdj (f u) (f v) = true := by
  rintro ⟨f, hf⟩
  have hiff : ∀ u v : Fin 24, H.Adj u v ↔ GrotzschAdj (f u) (f v) = true := by
    let K : SimpleGraph (Fin 24) :=
      { Adj := fun u v => GrotzschAdj (f u) (f v) = true
        symm := ⟨fun u v h => by rw [grotzsch_symm]; exact h⟩
        loopless := ⟨fun u h => by rw [grotzsch_irrefl] at h; exact Bool.noConfusion h⟩ }
    have hKcf : K.CliqueFree 3 := by
      intro s hs; rw [SimpleGraph.isNClique_iff] at hs
      rcases card_eq_three.1 hs.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
      have h1 : GrotzschAdj (f a) (f b) = true := hs.1 (by simp) (by simp) hab
      have h2 : GrotzschAdj (f b) (f c) = true := hs.1 (by simp) (by simp) hbc
      have h3 : GrotzschAdj (f a) (f c) = true := hs.1 (by simp) (by simp) hac
      have htf := grotzsch_tf (f a) (f b) (f c); simp [h1, h2, h3] at htf
    have heq : K = H := hmax.2 K (fun u v huv => hf u v huv) hKcf
    intro u v; rw [← heq]
  let cls (a : Fin 11) : Finset (Fin 24) := univ.filter (fun v => f v = a)
  have hC0_ge2 : 2 ≤ (cls 10).card := by
    by_contra hlt; push Not at hlt
    have hy : ∃ y : Fin 24, ∀ v : Fin 24, v ≠ y → f v ≠ 10 := by
      by_cases h0 : (cls 10).card = 0
      · refine ⟨0, fun v _ hv => ?_⟩
        have hmem : v ∈ cls 10 := mem_filter.2 ⟨mem_univ _, hv⟩
        rw [card_eq_zero.1 h0] at hmem; simp at hmem
      · obtain ⟨y, hy⟩ := card_eq_one.1 (by omega : (cls 10).card = 1)
        refine ⟨y, fun v hvy hv => ?_⟩
        have hmem : v ∈ cls 10 := mem_filter.2 ⟨mem_univ _, hv⟩
        rw [hy, mem_singleton] at hmem; exact hvy hmem
    obtain ⟨y, hy⟩ := hy
    apply hnoC5 y
    refine ⟨fun v => ⟨(f v).val % 5, Nat.mod_lt _ (by omega)⟩, fun u v huy hvy huv => ?_⟩
    exact gr_c5_proj (f u) (f v) (fun h => hy u huy (Fin.ext h)) (fun h => hy v hvy (Fin.ext h)) (hf u v huv)
  have hw_pos : ∀ i : Fin 5, 1 ≤ (cls ⟨i.val, by omega⟩).card := by
    intro i; by_contra h0
    have hemp : cls ⟨i.val, by omega⟩ = ∅ := card_eq_zero.1 (by omega)
    apply hnoW8
    refine ⟨fun v => grToW8 (grRot (-i) (f v)), fun u v huv => ?_⟩
    have hadj : GrotzschAdj (grRot (-i) (f u)) (grRot (-i) (f v)) = true := by
      rw [← grRot_adj_iff (-i)]; exact hf u v huv
    have hne0 : ∀ z : Fin 24, (grRot (-i) (f z)).val ≠ 0 := by
      intro z hz
      have hfz : f z = ⟨i.val, by omega⟩ := grRot_zero_iff i (f z) hz
      have hmem : z ∈ cls ⟨i.val, by omega⟩ := mem_filter.2 ⟨mem_univ _, hfz⟩
      rw [hemp] at hmem; simp at hmem
    exact grToW8_hom _ _ (hne0 u) (hne0 v) hadj
  obtain ⟨i0, -, hi0_min⟩ := exists_min_image (univ : Finset (Fin 5)) (fun i => (cls ⟨i.val, by omega⟩).card) univ_nonempty
  let f1 (v : Fin 24) : Fin 11 := grRot (-i0) (f v)
  have hf1_iff : ∀ u v : Fin 24, H.Adj u v ↔ GrotzschAdj (f1 u) (f1 v) = true := by
    intro u v; rw [hiff, grRot_adj_iff (-i0)]
  let cls1 (a : Fin 11) : Finset (Fin 24) := univ.filter (fun v => f1 v = a)
  let f2 (v : Fin 24) : Fin 11 := if (cls1 1).card ≤ (cls1 4).card then f1 v else grRefl (f1 v)
  have hf2_iff : ∀ u v : Fin 24, H.Adj u v ↔ GrotzschAdj (f2 u) (f2 v) = true := by
    intro u v; rw [hf1_iff]; dsimp only [f2]; split_ifs
    · rfl
    · rw [grRefl_adj_iff]
  let cls2 (a : Fin 11) : Finset (Fin 24) := univ.filter (fun v => f2 v = a)
  let val (a : Fin 11) : ℕ := (cls2 a).card
  let c0 : ℕ := val 10
  let w (i : Fin 5) : ℕ := val ⟨i.val, by omega⟩
  let u (i : Fin 5) : ℕ := val ⟨5 + i.val, by omega⟩
  have hcls1_eq : ∀ a : Fin 11, (cls1 (grRot (-i0) a)).card = (cls a).card := by
    intro a; congr 1; ext v; simp only [cls1, cls, mem_filter, mem_univ, true_and, f1]
    exact ⟨fun h => grRot_inj (-i0) _ _ h, fun h => congrArg (grRot (-i0)) h⟩
  have hcls2_c0 : c0 = (cls 10).card := by
    have hc1 : (cls1 10).card = (cls 10).card := by simpa [grRot] using hcls1_eq 10
    dsimp only [c0, val, cls2, f2]; split_ifs
    · exact hc1
    · rw [← hc1]; congr 1; ext v; simp only [cls1, mem_filter, mem_univ, true_and]; exact grRefl_eq10 (f1 v)
  have hc0_ge2 : 2 ≤ c0 := by rw [hcls2_c0]; exact hC0_ge2
  have hw2_bij : ∀ i : Fin 5, ∃ j : Fin 5, w i = (cls ⟨j.val, by omega⟩).card := by
    intro i; dsimp only [w, val, cls2, f2]; split_ifs
    · refine ⟨i + i0, ?_⟩; rw [← grRot_cancel_w i0 i]; exact hcls1_eq _
    · refine ⟨-i + i0, ?_⟩
      have heq : univ.filter (fun v => grRefl (f1 v) = ⟨i.val, by omega⟩) = cls ⟨(-i + i0).val, by omega⟩ := by
        ext v; simp only [cls, mem_filter, mem_univ, true_and, f1]; exact grReflRot_w i0 i (f v)
      rw [heq]
  have hw2_pos : ∀ i : Fin 5, 1 ≤ w i := fun i => by obtain ⟨j, hj⟩ := hw2_bij i; rw [hj]; exact hw_pos j
  have hw2_min : ∀ i : Fin 5, w 0 ≤ w i := by
    have h0_eq : w 0 = (cls ⟨i0.val, by omega⟩).card := by
      have h10' : (cls1 0).card = (cls ⟨i0.val, by omega⟩).card := by rw [← grRot_cancel_0 i0]; exact hcls1_eq _
      dsimp only [w, val, cls2, f2]; split_ifs
      · exact h10'
      · rw [← h10']; congr 1; ext v; simp only [cls1, mem_filter, mem_univ, true_and]; exact grRefl_eq0 (f1 v)
    intro i; obtain ⟨j, hj⟩ := hw2_bij i; rw [h0_eq, hj]; exact hi0_min j (mem_univ j)
  have hw1_le_w4 : w 1 ≤ w 4 := by
    dsimp only [w, val, cls2, f2]; split_ifs with hle
    · exact hle
    · have h14 : univ.filter (fun v => grRefl (f1 v) = 1) = cls1 4 := by
        ext v; simp only [cls1, mem_filter, mem_univ, true_and]; exact grRefl_eq1 (f1 v)
      have h41 : univ.filter (fun v => grRefl (f1 v) = 4) = cls1 1 := by
        ext v; simp only [cls1, mem_filter, mem_univ, true_and]; exact grRefl_eq4 (f1 v)
      change (univ.filter (fun v => grRefl (f1 v) = 1)).card ≤ (univ.filter (fun v => grRefl (f1 v) = 4)).card
      rw [h14, h41]; omega
  have hpart24 : c0 + (u 0 + u 1 + u 2 + u 3 + u 4) + (w 0 + w 1 + w 2 + w 3 + w 4) = 24 := by
    have hsum11 : ∑ a : Fin 11, val a = 24 := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 24)))
        (t := (univ : Finset (Fin 11))) (f := f2) (fun _ _ => mem_univ _)
      simpa [val, cls2] using h.symm
    rw [fin11_sum] at hsum11
    change val 10 + (val 5 + val 6 + val 7 + val 8 + val 9) + (val 0 + val 1 + val 2 + val 3 + val 4) = 24
    omega
  have hdeg_formula : ∀ z : Fin 24, H.degree z =
      ∑ b : Fin 11, if GrotzschAdj (f2 z) b = true then val b else 0 := by
    intro z
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := univ.filter (fun v => H.Adj z v)) (t := (univ : Finset (Fin 11))) (f := f2) (fun _ _ => mem_univ _)
    rw [hfib]
    apply sum_congr rfl; intro b _
    split_ifs with hb
    · congr 1; ext v; simp only [cls2, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun hfv => ⟨(hf2_iff z v).2 (hfv ▸ hb), hfv⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro v hv hfv; exact hb (hfv ▸ (hf2_iff z v).1 (mem_filter.1 hv).2)
  have hU_bounds : 8 ≤ u 0 + u 1 + u 2 + u 3 + u 4 ∧ u 0 + u 1 + u 2 + u 3 + u 4 ≤ 10 := by
    have hc0_pos : 0 < (cls2 10).card := by dsimp only [c0, val] at hc0_ge2; omega
    obtain ⟨z, hz⟩ := card_pos.1 hc0_pos
    have hdz := hdeg_formula z
    rw [(mem_filter.1 hz).2, gr_row_sum] at hdz
    change H.degree z = val 5 + val 6 + val 7 + val 8 + val 9 at hdz
    change 8 ≤ val 5 + val 6 + val 7 + val 8 + val 9 ∧ val 5 + val 6 + val 7 + val 8 + val 9 ≤ 10
    exact ⟨by have := h8 z; omega, by have := h10 z; omega⟩
  have hu_deg : ∀ i : Fin 5, 0 < u i →
      8 ≤ c0 + w (i + 1) + w (i + 4) ∧ c0 + w (i + 1) + w (i + 4) ≤ 10 := by
    intro i hi
    obtain ⟨z, hz⟩ := card_pos.1 hi
    have hdz := hdeg_formula z
    rw [(mem_filter.1 hz).2, gr_row_sum] at hdz
    fin_cases i
    · change H.degree z = val 10 + val 1 + val 4 at hdz
      change 8 ≤ val 10 + val 1 + val 4 ∧ val 10 + val 1 + val 4 ≤ 10; have := h8 z; have := h10 z; omega
    · change H.degree z = val 10 + val 2 + val 0 at hdz
      change 8 ≤ val 10 + val 2 + val 0 ∧ val 10 + val 2 + val 0 ≤ 10; have := h8 z; have := h10 z; omega
    · change H.degree z = val 10 + val 3 + val 1 at hdz
      change 8 ≤ val 10 + val 3 + val 1 ∧ val 10 + val 3 + val 1 ≤ 10; have := h8 z; have := h10 z; omega
    · change H.degree z = val 10 + val 4 + val 2 at hdz
      change 8 ≤ val 10 + val 4 + val 2 ∧ val 10 + val 4 + val 2 ≤ 10; have := h8 z; have := h10 z; omega
    · change H.degree z = val 10 + val 0 + val 3 at hdz
      change 8 ≤ val 10 + val 0 + val 3 ∧ val 10 + val 0 + val 3 ≤ 10; have := h8 z; have := h10 z; omega
  have hw_deg : ∀ i : Fin 5,
      8 ≤ u (i + 1) + u (i + 4) + w (i + 1) + w (i + 4) ∧
      u (i + 1) + u (i + 4) + w (i + 1) + w (i + 4) ≤ 10 := by
    intro i
    obtain ⟨z, hz⟩ := card_pos.1 (hw2_pos i)
    have hdz := hdeg_formula z
    rw [(mem_filter.1 hz).2, gr_row_sum] at hdz
    fin_cases i
    · change H.degree z = val 1 + val 4 + val 6 + val 9 at hdz
      change 8 ≤ val 6 + val 9 + val 1 + val 4 ∧ val 6 + val 9 + val 1 + val 4 ≤ 10; have := h8 z; have := h10 z; omega
    · change H.degree z = val 2 + val 0 + val 7 + val 5 at hdz
      change 8 ≤ val 7 + val 5 + val 2 + val 0 ∧ val 7 + val 5 + val 2 + val 0 ≤ 10; have := h8 z; have := h10 z; omega
    · change H.degree z = val 3 + val 1 + val 8 + val 6 at hdz
      change 8 ≤ val 8 + val 6 + val 3 + val 1 ∧ val 8 + val 6 + val 3 + val 1 ≤ 10; have := h8 z; have := h10 z; omega
    · change H.degree z = val 4 + val 2 + val 9 + val 7 at hdz
      change 8 ≤ val 9 + val 7 + val 4 + val 2 ∧ val 9 + val 7 + val 4 + val 2 ≤ 10; have := h8 z; have := h10 z; omega
    · change H.degree z = val 0 + val 3 + val 5 + val 8 at hdz
      change 8 ≤ val 5 + val 8 + val 0 + val 3 ∧ val 5 + val 8 + val 0 + val 3 ≤ 10; have := h8 z; have := h10 z; omega
  have hdeg_cls2 : ∀ a : Fin 11,
      (∑ z ∈ cls2 a, H.degree z) =
        val a * (∑ b : Fin 11, if GrotzschAdj a b = true then val b else 0) := by
    intro a
    have hconst : ∀ z ∈ cls2 a, H.degree z =
        ∑ b : Fin 11, if GrotzschAdj a b = true then val b else 0 := by
      intro z hz; rw [hdeg_formula z, (mem_filter.1 hz).2]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  have hedge_eq : H.edgeFinset.card = grEdgeCount c0 u w := by
    have h2e : 2 * H.edgeFinset.card = ∑ a : Fin 11, val a *
        (∑ b : Fin 11, if GrotzschAdj a b = true then val b else 0) := by
      rw [← H.sum_degrees_eq_twice_card_edges]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 24))) (t := (univ : Finset (Fin 11)))
        (g := f2) (fun _ _ => mem_univ _) (fun z => H.degree z)]
      exact sum_congr rfl fun a _ => hdeg_cls2 a
    rw [fin11_sum] at h2e
    simp only [gr_row_sum] at h2e
    change H.edgeFinset.card = val 10 * (val 5 + val 6 + val 7 + val 8 + val 9) +
      (val 5 * (val 1 + val 4) + val 6 * (val 2 + val 0) + val 7 * (val 3 + val 1) +
       val 8 * (val 4 + val 2) + val 9 * (val 0 + val 3)) +
      (val 0 * val 1 + val 1 * val 2 + val 2 * val 3 + val 3 * val 4 + val 4 * val 0)
    have hring : val 0 * (val 1 + val 4 + val 6 + val 9) +
        val 1 * (val 2 + val 0 + val 7 + val 5) +
        val 2 * (val 3 + val 1 + val 8 + val 6) +
        val 3 * (val 4 + val 2 + val 9 + val 7) +
        val 4 * (val 0 + val 3 + val 5 + val 8) +
        val 5 * (val 10 + val 1 + val 4) +
        val 6 * (val 10 + val 2 + val 0) +
        val 7 * (val 10 + val 3 + val 1) +
        val 8 * (val 10 + val 4 + val 2) +
        val 9 * (val 10 + val 0 + val 3) +
        val 10 * (val 5 + val 6 + val 7 + val 8 + val 9) =
        2 * (val 10 * (val 5 + val 6 + val 7 + val 8 + val 9) +
          (val 5 * (val 1 + val 4) + val 6 * (val 2 + val 0) + val 7 * (val 3 + val 1) +
           val 8 * (val 4 + val 2) + val 9 * (val 0 + val 3)) +
          (val 0 * val 1 + val 1 * val 2 + val 2 * val 3 + val 3 * val 4 + val 4 * val 0)) := by ring
    change 2 * H.edgeFinset.card =
        val 0 * (val 1 + val 4 + val 6 + val 9) +
        val 1 * (val 2 + val 0 + val 7 + val 5) +
        val 2 * (val 3 + val 1 + val 8 + val 6) +
        val 3 * (val 4 + val 2 + val 9 + val 7) +
        val 4 * (val 0 + val 3 + val 5 + val 8) +
        val 5 * (val 10 + val 1 + val 4) +
        val 6 * (val 10 + val 2 + val 0) +
        val 7 * (val 10 + val 3 + val 1) +
        val 8 * (val 10 + val 4 + val 2) +
        val 9 * (val 10 + val 0 + val 3) +
        val 10 * (val 5 + val 6 + val 7 + val 8 + val 9) at h2e
    omega
  have heWW_ge22 : 22 ≤ w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0 := by
    let Iu : Finset (Fin 24) := univ.filter (fun v => 5 ≤ (f2 v).val ∧ (f2 v).val < 10)
    have hIu_ind : ∀ a ∈ Iu, ∀ b ∈ Iu, ¬ H.Adj a b := fun a ha b hb hab => by
      have hfa := (mem_filter.1 ha).2; have hfb := (mem_filter.1 hb).2
      have hadj := (hf2_iff a b).1 hab
      rw [gr_u_indep (f2 a) (f2 b) hfa.1 hfa.2 hfb.1 hfb.2] at hadj
      exact Bool.noConfusion hadj
    have hIu_sum : ∑ z ∈ Iu, H.degree z =
        c0 * (u 0 + u 1 + u 2 + u 3 + u 4) +
        (u 0 * (w 1 + w 4) + u 1 * (w 2 + w 0) + u 2 * (w 3 + w 1) + u 3 * (w 4 + w 2) + u 4 * (w 0 + w 3)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Iu) (t := ({5, 6, 7, 8, 9} : Finset (Fin 11)))
        (g := f2) (fun z hz => by
          have h := (mem_filter.1 hz).2
          have hval : (f2 z).val = 5 ∨ (f2 z).val = 6 ∨ (f2 z).val = 7 ∨ (f2 z).val = 8 ∨ (f2 z).val = 9 := by omega
          rcases hval with h | h | h | h | h <;> simp [Fin.ext_iff, h]) (fun z => H.degree z)]
      have hfilt : ∀ a ∈ ({5, 6, 7, 8, 9} : Finset (Fin 11)), Iu.filter (fun z => f2 z = a) = cls2 a := by
        intro a ha; ext z; simp only [Iu, cls2, mem_filter, mem_univ, true_and]
        refine ⟨fun h => h.2, fun hfz => ⟨?_, hfz⟩⟩; rw [hfz]
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [sum_congr rfl fun a ha => by rw [hfilt a ha, hdeg_cls2 a]]
      simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_singleton,
        gr_row_sum]
      change val 5 * (val 10 + val 1 + val 4) + (val 6 * (val 10 + val 2 + val 0) +
        (val 7 * (val 10 + val 3 + val 1) + (val 8 * (val 10 + val 4 + val 2) +
        val 9 * (val 10 + val 0 + val 3)))) =
        val 10 * (val 5 + val 6 + val 7 + val 8 + val 9) +
        (val 5 * (val 1 + val 4) + val 6 * (val 2 + val 0) + val 7 * (val 3 + val 1) +
         val 8 * (val 4 + val 2) + val 9 * (val 0 + val 3))
      ring
    have hcap := hind Iu hIu_ind
    rw [hedge_eq, hIu_sum] at hcap
    dsimp only [grEdgeCount] at hcap
    omega
  have hW_bounds : 11 ≤ w 0 + w 1 + w 2 + w 3 + w 4 ∧ w 0 + w 1 + w 2 + w 3 + w 4 ≤ 14 := by
    refine ⟨?_, by omega⟩
    by_contra hlt
    have h10' : w 0 + w 1 + w 2 + w 3 + w 4 ≤ 10 := by omega
    have hw0_pos := hw2_pos 0; have hw1_pos := hw2_pos 1; have hw2_pos' := hw2_pos 2
    have hw3_pos := hw2_pos 3; have hw4_pos := hw2_pos 4
    have hle := c5_small_sum_le21 (w 0) (w 1) (w 2) (w 3) (w 4) hw0_pos hw1_pos hw2_pos' hw3_pos hw4_pos h10'
    exact absurd (Nat.le_trans heWW_ge22 hle) (by decide)
  have hw0_cases : w 0 = 1 ∨ w 0 = 2 := by
    have := hw2_pos 0; have := hw2_min 1; have := hw2_min 2; have := hw2_min 3; have := hw2_min 4; omega
  have hW_cases : w 0 + w 1 + w 2 + w 3 + w 4 = 11 ∨ w 0 + w 1 + w 2 + w 3 + w 4 = 12 ∨
      w 0 + w 1 + w 2 + w 3 + w 4 = 13 ∨ w 0 + w 1 + w 2 + w 3 + w 4 = 14 := by omega
  have hgr_forW : grCheckForW (w 0 + w 1 + w 2 + w 3 + w 4) (w 0) = true := by
    rcases hW_cases with hW | hW | hW | hW <;> rcases hw0_cases with h0 | h0 <;> rw [hW, h0]
    · exact grChk_11_1
    · exact grChk_11_2
    · exact grChk_12_1
    · exact grChk_12_2
    · exact grChk_13_1
    · exact grChk_13_2
    · exact grChk_14_1
    · exact grChk_14_2
  have hgr_u : grCheckU c0 (w 0) (w 1) (w 2) (w 3) (w 4) (u 0 + u 1 + u 2 + u 3 + u 4) = true := by
    set W := w 0 + w 1 + w 2 + w 3 + w 4
    have hmin1 := hw2_min 1; have hmin2 := hw2_min 2; have hmin3 := hw2_min 3; have hmin4 := hw2_min 4
    unfold grCheckForW at hgr_forW
    have h1 := allThrough_sound hgr_forW (by omega : w 1 - w 0 ≤ W - (w 0 + w 0 + w 0 + w 0 + w 0))
    have hp1 : w 0 + (w 1 - w 0) = w 1 := by omega
    dsimp only at h1; rw [hp1] at h1
    have h2 := allThrough_sound h1 (by omega : w 2 - w 0 ≤ W - (w 0 + w 1 + w 0 + w 0 + w 1))
    have hp2 : w 0 + (w 2 - w 0) = w 2 := by omega
    rw [hp2] at h2
    have h3 := allThrough_sound h2 (by omega : w 3 - w 0 ≤ W - (w 0 + w 1 + w 2 + w 0 + w 1))
    have hp3 : w 0 + (w 3 - w 0) = w 3 := by omega
    rw [hp3] at h3
    have hleW : w 0 + w 1 + w 2 + w 3 + w 1 ≤ W := by omega
    rw [if_pos hleW] at h3
    have hw4_eq : W - (w 0 + w 1 + w 2 + w 3) = w 4 := by omega
    rw [hw4_eq] at h3
    unfold grCheckOneW at h3; dsimp only at h3
    have hwd0 : 8 ≤ u 1 + u 4 + w 1 + w 4 ∧ u 1 + u 4 + w 1 + w 4 ≤ 10 := hw_deg 0
    have hwd1 : 8 ≤ u 2 + u 0 + w 2 + w 0 ∧ u 2 + u 0 + w 2 + w 0 ≤ 10 := hw_deg 1
    have hwd2 : 8 ≤ u 3 + u 1 + w 3 + w 1 ∧ u 3 + u 1 + w 3 + w 1 ≤ 10 := hw_deg 2
    have hwd3 : 8 ≤ u 4 + u 2 + w 4 + w 2 ∧ u 4 + u 2 + w 4 + w 2 ≤ 10 := hw_deg 3
    have hwd4 : 8 ≤ u 0 + u 3 + w 0 + w 3 ∧ u 0 + u 3 + w 0 + w 3 ≤ 10 := hw_deg 4
    have hnot3 : (decide (w 1 + w 4 > 10) || decide (w 2 + w 0 > 10) || decide (w 3 + w 1 > 10) ||
        decide (w 4 + w 2 > 10) || decide (w 0 + w 3 > 10)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨⟨⟨ar_not_gt hwd0.2, ar_not_gt hwd1.2⟩, ar_not_gt hwd2.2⟩, ar_not_gt hwd3.2⟩, ar_not_gt hwd4.2⟩
    have hcanon : (decide (w 0 ≤ w 1) && decide (w 0 ≤ w 2) && decide (w 0 ≤ w 3) &&
        decide (w 0 ≤ w 4) && decide (w 1 ≤ w 4)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hmin1, hmin2⟩, hmin3⟩, hmin4⟩, hw1_le_w4⟩
    rw [if_neg (Nat.not_lt.2 heWW_ge22), if_neg (by rw [hnot3]; decide), if_neg (by rw [hcanon]; decide)] at h3
    simp only [Bool.and_eq_true] at h3
    have hUeq : 24 - c0 - (w 0 + w 1 + w 2 + w 3 + w 4) = u 0 + u 1 + u 2 + u 3 + u 4 := ar_sub_sub hpart24
    have hUok : decide (8 ≤ u 0 + u 1 + u 2 + u 3 + u 4) = true ∧ decide (u 0 + u 1 + u 2 + u 3 + u 4 ≤ 10) = true :=
      ⟨decide_eq_true hU_bounds.1, decide_eq_true hU_bounds.2⟩
    have hc_cases : c0 = 2 ∨ c0 = 3 ∨ c0 = 4 ∨ c0 = 5 := ar_c0_cases hpart24 hc0_ge2 hU_bounds.1 hW_bounds.1
    rcases hc_cases with hc | hc | hc | hc
    · rw [hc] at hUeq ⊢; have h := h3.1.1.1; rw [hUeq, if_pos hUok] at h; exact h
    · rw [hc] at hUeq ⊢; have h := h3.1.1.2; rw [hUeq, if_pos hUok] at h; exact h
    · rw [hc] at hUeq ⊢; have h := h3.1.2; rw [hUeq, if_pos hUok] at h; exact h
    · rw [hc] at hUeq ⊢; have h := h3.2; rw [hUeq, if_pos hUok] at h; exact h
  have hcut_le21 := grCheckU_sound c0 w u (u 0 + u 1 + u 2 + u 3 + u 4) rfl hgr_u hu_deg hw_deg (hedge_eq ▸ h112)
  have hbad_grCut : ∀ k : Fin 5, bad24 H (fun z => grCut k (f2 z)) =
      ∑ a : Fin 11, ∑ b : Fin 11,
        if GrotzschAdj a b = true ∧ grCut k a = grCut k b then val a * val b else 0 := by
    intro k; unfold bad24
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 24))) (t := (univ : Finset (Fin 11)))
      (g := f2) (fun _ _ => mem_univ _)]
    apply sum_congr rfl; intro a _
    have hinner : ∀ x ∈ cls2 a,
        (∑ y : Fin 24, if H.Adj x y ∧ grCut k (f2 x) = grCut k (f2 y) then (1 : ℕ) else 0) =
        ∑ b : Fin 11, if GrotzschAdj a b = true ∧ grCut k a = grCut k b then val b else 0 := by
      intro x hx
      have hfx : f2 x = a := (mem_filter.1 hx).2
      rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 24))) (t := (univ : Finset (Fin 11)))
        (g := f2) (fun _ _ => mem_univ _)]
      apply sum_congr rfl; intro b _
      have hconst : ∀ y ∈ cls2 b,
          (if H.Adj x y ∧ grCut k (f2 x) = grCut k (f2 y) then (1 : ℕ) else 0) =
          if GrotzschAdj a b = true ∧ grCut k a = grCut k b then 1 else 0 := by
        intro y hy; simp only [hf2_iff, hfx, (mem_filter.1 hy).2]
      change (∑ y ∈ cls2 b, _) = _
      rw [sum_congr rfl hconst, sum_const, smul_eq_mul]; split_ifs <;> simp [val]
    change (∑ x ∈ cls2 a, _) = _
    rw [sum_congr rfl hinner, sum_const, smul_eq_mul, mul_sum]
    apply sum_congr rfl; intro b _; split_ifs <;> simp [val]
  rcases hcut_le21 with h | h | h | h | h
  · have h1 := hbad (fun z => grCut 0 (f2 z)); rw [hbad_grCut 0, gr_cut_sum] at h1
    change 42 < 2 * (val 10 * val 5 + val 7 * val 1 + val 8 * val 4 + val 2 * val 3) at h1
    change val 10 * val 5 + val 7 * val 1 + val 8 * val 4 + val 2 * val 3 ≤ 21 at h; exact ar_cut_absurd h h1
  · have h1 := hbad (fun z => grCut 1 (f2 z)); rw [hbad_grCut 1, gr_cut_sum] at h1
    change 42 < 2 * (val 10 * val 6 + val 8 * val 2 + val 9 * val 0 + val 3 * val 4) at h1
    change val 10 * val 6 + val 8 * val 2 + val 9 * val 0 + val 3 * val 4 ≤ 21 at h; exact ar_cut_absurd h h1
  · have h1 := hbad (fun z => grCut 2 (f2 z)); rw [hbad_grCut 2, gr_cut_sum] at h1
    change 42 < 2 * (val 10 * val 7 + val 9 * val 3 + val 5 * val 1 + val 4 * val 0) at h1
    change val 10 * val 7 + val 9 * val 3 + val 5 * val 1 + val 4 * val 0 ≤ 21 at h; exact ar_cut_absurd h h1
  · have h1 := hbad (fun z => grCut 3 (f2 z)); rw [hbad_grCut 3, gr_cut_sum] at h1
    change 42 < 2 * (val 10 * val 8 + val 5 * val 4 + val 6 * val 2 + val 0 * val 1) at h1
    change val 10 * val 8 + val 5 * val 4 + val 6 * val 2 + val 0 * val 1 ≤ 21 at h; exact ar_cut_absurd h h1
  · have h1 := hbad (fun z => grCut 4 (f2 z)); rw [hbad_grCut 4, gr_cut_sum] at h1
    change 42 < 2 * (val 10 * val 9 + val 6 * val 0 + val 7 * val 3 + val 1 * val 2) at h1
    change val 10 * val 9 + val 6 * val 0 + val 7 * val 3 + val 1 * val 2 ≤ 21 at h; exact ar_cut_absurd h h1

/- ### Kill 4: `|D(C)| ≥ 3` and `∑ deg(cyc i) ≤ 45` for EVERY 5-cycle `C` -/

private lemma fin5_ne_add : ∀ d k : Fin 5, d ≠ 0 → k ≠ k + d := by decide
private lemma fin5_ne_shift : ∀ d1 d2 k : Fin 5, d1 ≠ d2 → k + d1 ≠ k + d2 := by decide
private lemma fin5_adj_cancel : ∀ k d1 d2 : Fin 5,
    (k + d2 = k + d1 + 1 ∨ k + d1 = k + d2 + 1) → d2 = d1 + 1 ∨ d1 = d2 + 1 := by decide
private lemma fin5_sum_shift (f : Fin 5 → ℕ) (k : Fin 5) :
    f 0 + f 1 + f 2 + f 3 + f 4 = f k + f (k + 1) + f (k + 2) + f (k + 3) + f (k + 4) := by
  fin_cases k
  · change f 0 + f 1 + f 2 + f 3 + f 4 = f 0 + f 1 + f 2 + f 3 + f 4; ring
  · change f 0 + f 1 + f 2 + f 3 + f 4 = f 1 + f 2 + f 3 + f 4 + f 0; ring
  · change f 0 + f 1 + f 2 + f 3 + f 4 = f 2 + f 3 + f 4 + f 0 + f 1; ring
  · change f 0 + f 1 + f 2 + f 3 + f 4 = f 3 + f 4 + f 0 + f 1 + f 2; ring
  · change f 0 + f 1 + f 2 + f 3 + f 4 = f 4 + f 0 + f 1 + f 2 + f 3; ring

private lemma fin5_pair_unique (p : Fin 5 → Bool)
    (hno : ∀ i : Fin 5, ¬ (p i = true ∧ p (i + 1) = true)) :
    (univ.filter (fun i => p i = true)).card ≤ 2 ∧
    ((univ.filter (fun i => p i = true)).card = 2 →
      ∃ j : Fin 5, ∀ i : Fin 5, p i = true ↔ i = j - 1 ∨ i = j + 1) := by
  have h : ∀ (b0 b1 b2 b3 b4 : Bool),
      let q : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      (∀ i : Fin 5, ¬ (q i = true ∧ q (i + 1) = true)) →
      (univ.filter (fun i => q i = true)).card ≤ 2 ∧
      ((univ.filter (fun i => q i = true)).card = 2 →
        ∃ j : Fin 5, ∀ i : Fin 5, q i = true ↔ i = j - 1 ∨ i = j + 1) := by decide
  have heq : (![p 0, p 1, p 2, p 3, p 4] : Fin 5 → Bool) = p := by
    funext i; fin_cases i <;> rfl
  have := h (p 0) (p 1) (p 2) (p 3) (p 4)
  rw [heq] at this; exact this hno

private lemma fin5_no_adj_pair (p : Fin 5 → Bool)
    (hno : ∀ i : Fin 5, ¬ (p i = true ∧ p (i + 1) = true)) :
    ∃ a : Fin 5, ∀ i : Fin 5, p i = true → i = a - 1 ∨ i = a + 1 := by
  have h : ∀ (b0 b1 b2 b3 b4 : Bool),
      let q : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
      (∀ i : Fin 5, ¬ (q i = true ∧ q (i + 1) = true)) →
      ∃ a : Fin 5, ∀ i : Fin 5, q i = true → i = a - 1 ∨ i = a + 1 := by decide
  have heq : (![p 0, p 1, p 2, p 3, p 4] : Fin 5 → Bool) = p := by
    funext i; fin_cases i <;> rfl
  have := h (p 0) (p 1) (p 2) (p 3) (p 4)
  rw [heq] at this; exact this hno

private def d2ValidC1 (b0 b1 b2 b3 b4 eD s c0 : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range (min (b1 + 1) (s - c0 + 1))).flatMap fun c1 =>
  (List.range (min (b2 + 1) (s - c0 - c1 + 1))).flatMap fun c2 =>
  (List.range (min (b3 + 1) (s - c0 - c1 - c2 + 1))).filterMap fun c3 =>
    let c4 := s - (c0 + c1 + c2 + c3)
    if c4 > b4 then none
    else
      let hasAdj := (c0 ≥ 1 && c1 ≥ 1) || (c1 ≥ 1 && c2 ≥ 1) || (c2 ≥ 1 && c3 ≥ 1) ||
                    (c3 ≥ 1 && c4 ≥ 1) || (c4 ≥ 1 && c0 ≥ 1)
      let okF :=
        (!(c0 ≥ 1 && c1 ≥ 1) || (s + eD - 8) + (b3 - c3) + eD ≤ 2) &&
        (!(c1 ≥ 1 && c2 ≥ 1) || (s + eD - 8) + (b4 - c4) + eD ≤ 2) &&
        (!(c2 ≥ 1 && c3 ≥ 1) || (s + eD - 8) + (b0 - c0) + eD ≤ 2) &&
        (!(c3 ≥ 1 && c4 ≥ 1) || (s + eD - 8) + (b1 - c1) + eD ≤ 2) &&
        (!(c4 ≥ 1 && c0 ≥ 1) || (s + eD - 8) + (b2 - c2) + eD ≤ 2)
      let eqCnt := (if c0 == b0 then 1 else 0) + (if c1 == b1 then 1 else 0) +
        (if c2 == b2 then 1 else 0) + (if c3 == b3 then 1 else 0) + (if c4 == b4 then 1 else 0)
      if !(hasAdj && okF && eqCnt ≤ 1) then none
      else
        let cost0 := min (c0 + c2) (s - (c0 + c2))
        let cost1 := min (c1 + c3) (s - (c1 + c3))
        let cost2 := min (c2 + c4) (s - (c2 + c4))
        let cost3 := min (c3 + c0) (s - (c3 + c0))
        let cost4 := min (c4 + c1) (s - (c4 + c1))
        let killed1 :=
          (b3 * b4 - c3 * c4 + cost0 + 5 ≤ 21) ||
          (b4 * b0 - c4 * c0 + cost1 + 5 ≤ 21) ||
          (b0 * b1 - c0 * c1 + cost2 + 5 ≤ 21) ||
          (b1 * b2 - c1 * c2 + cost3 + 5 ≤ 21) ||
          (b2 * b3 - c2 * c3 + cost4 + 5 ≤ 21)
        if killed1 then none else some (c0, c1, c2, c3, c4)

private def d2ValidC (b0 b1 b2 b3 b4 eD : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let lo := 8 - eD
  let hi := 10 - eD
  ([lo, lo + 1, hi] : List ℕ).eraseDups.flatMap fun s =>
  (List.range (min (b0 + 1) (s + 1))).flatMap fun c0 => d2ValidC1 b0 b1 b2 b3 b4 eD s c0

private def d2PairKilled (b0 b1 b2 b3 b4 eD : ℕ)
    (x y : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x0, x1, x2, x3, x4) := x
  let (y0, y1, y2, y3, y4) := y
  if eD == 1 && (x0 + y0 > b0 || x1 + y1 > b1 || x2 + y2 > b2 || x3 + y3 > b3 || x4 + y4 > b4) then
    true
  else
    let sx := x0 + x1 + x2 + x3 + x4
    let sy := y0 + y1 + y2 + y3 + y4
    let cost (ax ay : ℕ) : ℕ :=
      min (min (ax + ay + eD) (ax + (sy - ay)))
          (min ((sx - ax) + ay) ((sx - ax) + (sy - ay) + eD))
    let k0 := cost (x0 + x2) (y0 + y2)
    let k1 := cost (x1 + x3) (y1 + y3)
    let k2 := cost (x2 + x4) (y2 + y4)
    let k3 := cost (x3 + x0) (y3 + y0)
    let k4 := cost (x4 + x1) (y4 + y1)
    let forb (a1 a2 c1 c2 : ℕ) : ℕ :=
      if eD == 1 then a1 * a2 + c1 * c2 else max (a1 * a2) (c1 * c2)
    let ub0 := b0 * b1 - forb x0 x1 y0 y1
    let ub1 := b1 * b2 - forb x1 x2 y1 y2
    let ub2 := b2 * b3 - forb x2 x3 y2 y3
    let ub3 := b3 * b4 - forb x3 x4 y3 y4
    let ub4 := b4 * b0 - forb x4 x0 y4 y0
    (ub3 + k0 ≤ 21) || (ub4 + k1 ≤ 21) || (ub0 + k2 ≤ 21) || (ub1 + k3 ≤ 21) || (ub2 + k4 ≤ 21) ||
    ((22 - k0) + (22 - k1) + (22 - k2) + (22 - k3) + (22 - k4) > 112 - sx - sy - eD)

private def d2CheckOneB (b0 b1 b2 b3 b4 eD : ℕ) : Bool :=
  let cs := d2ValidC b0 b1 b2 b3 b4 eD
  cs.all fun x => cs.all fun y => d2PairKilled b0 b1 b2 b3 b4 eD x y

private def d2ChunkOK (b0 b1 b2 b3 b4 s c0 : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (d2ValidC1 b0 b1 b2 b3 b4 0 s c0).all fun x =>
    L.contains x && L.all fun y => d2PairKilled b0 b1 b2 b3 b4 0 x y

private lemma d2Check_of_chunks (b0 b1 b2 b3 b4 : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (h : ∀ s c0 : ℕ, (s = 8 ∨ s = 9 ∨ s = 10) → c0 ≤ b0 → d2ChunkOK b0 b1 b2 b3 b4 s c0 L = true) :
    d2CheckOneB b0 b1 b2 b3 b4 0 = true := by
  have key : ∀ z ∈ d2ValidC b0 b1 b2 b3 b4 0,
      z ∈ L ∧ ∀ y ∈ L, d2PairKilled b0 b1 b2 b3 b4 0 z y = true := by
    intro z hz
    unfold d2ValidC at hz
    simp only [List.mem_flatMap, List.mem_range, List.mem_eraseDups, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    obtain ⟨s, hs, c0, hc0, hz⟩ := hz
    have hs' : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    have hch := h s c0 hs' (by omega)
    unfold d2ChunkOK at hch
    rw [List.all_eq_true] at hch
    have hz' := hch z hz
    rw [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hz'
    exact hz'
  unfold d2CheckOneB
  simp only [List.all_eq_true]
  intro x hx y hy
  exact (key x hx).2 y (key y hy).1

private lemma d2Ck_1_8_0 : d2ChunkOK 3 4 3 6 6 8 0 [] = true := by decide +kernel
private lemma d2Ck_1_8_1 : d2ChunkOK 3 4 3 6 6 8 1 [] = true := by decide +kernel
private lemma d2Ck_1_8_2 : d2ChunkOK 3 4 3 6 6 8 2 [] = true := by decide +kernel
private lemma d2Ck_1_8_3 : d2ChunkOK 3 4 3 6 6 8 3 [] = true := by decide +kernel
private lemma d2Ck_1_9_0 : d2ChunkOK 3 4 3 6 6 9 0 [] = true := by decide +kernel
private lemma d2Ck_1_9_1 : d2ChunkOK 3 4 3 6 6 9 1 [] = true := by decide +kernel
private lemma d2Ck_1_9_2 : d2ChunkOK 3 4 3 6 6 9 2 [] = true := by decide +kernel
private lemma d2Ck_1_9_3 : d2ChunkOK 3 4 3 6 6 9 3 [] = true := by decide +kernel
private lemma d2Ck_1_10_0 : d2ChunkOK 3 4 3 6 6 10 0 [] = true := by decide +kernel
private lemma d2Ck_1_10_1 : d2ChunkOK 3 4 3 6 6 10 1 [] = true := by decide +kernel
private lemma d2Ck_1_10_2 : d2ChunkOK 3 4 3 6 6 10 2 [] = true := by decide +kernel
private lemma d2Ck_1_10_3 : d2ChunkOK 3 4 3 6 6 10 3 [] = true := by decide +kernel
private lemma d2Chk_1_0 : d2CheckOneB 3 4 3 6 6 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ [] fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_1_8_0, d2Ck_1_8_1, d2Ck_1_8_2, d2Ck_1_8_3, d2Ck_1_9_0, d2Ck_1_9_1, d2Ck_1_9_2, d2Ck_1_9_3, d2Ck_1_10_0, d2Ck_1_10_1, d2Ck_1_10_2, d2Ck_1_10_3]
private lemma d2Chk_1_1 : d2CheckOneB 3 4 3 6 6 1 = true := by decide +kernel

private def d2L_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 4, 0, 1, 5)]

private lemma d2Ck_2_8_0 : d2ChunkOK 3 4 4 5 6 8 0 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_8_1 : d2ChunkOK 3 4 4 5 6 8 1 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_8_2 : d2ChunkOK 3 4 4 5 6 8 2 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_8_3 : d2ChunkOK 3 4 4 5 6 8 3 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_9_0 : d2ChunkOK 3 4 4 5 6 9 0 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_9_1 : d2ChunkOK 3 4 4 5 6 9 1 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_9_2 : d2ChunkOK 3 4 4 5 6 9 2 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_9_3 : d2ChunkOK 3 4 4 5 6 9 3 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_10_0 : d2ChunkOK 3 4 4 5 6 10 0 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_10_1 : d2ChunkOK 3 4 4 5 6 10 1 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_10_2 : d2ChunkOK 3 4 4 5 6 10 2 d2L_2 = true := by decide +kernel
private lemma d2Ck_2_10_3 : d2ChunkOK 3 4 4 5 6 10 3 d2L_2 = true := by decide +kernel
private lemma d2Chk_2_0 : d2CheckOneB 3 4 4 5 6 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ d2L_2 fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_2_8_0, d2Ck_2_8_1, d2Ck_2_8_2, d2Ck_2_8_3, d2Ck_2_9_0, d2Ck_2_9_1, d2Ck_2_9_2, d2Ck_2_9_3, d2Ck_2_10_0, d2Ck_2_10_1, d2Ck_2_10_2, d2Ck_2_10_3]
private lemma d2Chk_2_1 : d2CheckOneB 3 4 4 5 6 1 = true := by decide +kernel

private lemma d2Ck_3_8_0 : d2ChunkOK 3 4 4 6 5 8 0 [] = true := by decide +kernel
private lemma d2Ck_3_8_1 : d2ChunkOK 3 4 4 6 5 8 1 [] = true := by decide +kernel
private lemma d2Ck_3_8_2 : d2ChunkOK 3 4 4 6 5 8 2 [] = true := by decide +kernel
private lemma d2Ck_3_8_3 : d2ChunkOK 3 4 4 6 5 8 3 [] = true := by decide +kernel
private lemma d2Ck_3_9_0 : d2ChunkOK 3 4 4 6 5 9 0 [] = true := by decide +kernel
private lemma d2Ck_3_9_1 : d2ChunkOK 3 4 4 6 5 9 1 [] = true := by decide +kernel
private lemma d2Ck_3_9_2 : d2ChunkOK 3 4 4 6 5 9 2 [] = true := by decide +kernel
private lemma d2Ck_3_9_3 : d2ChunkOK 3 4 4 6 5 9 3 [] = true := by decide +kernel
private lemma d2Ck_3_10_0 : d2ChunkOK 3 4 4 6 5 10 0 [] = true := by decide +kernel
private lemma d2Ck_3_10_1 : d2ChunkOK 3 4 4 6 5 10 1 [] = true := by decide +kernel
private lemma d2Ck_3_10_2 : d2ChunkOK 3 4 4 6 5 10 2 [] = true := by decide +kernel
private lemma d2Ck_3_10_3 : d2ChunkOK 3 4 4 6 5 10 3 [] = true := by decide +kernel
private lemma d2Chk_3_0 : d2CheckOneB 3 4 4 6 5 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ [] fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_3_8_0, d2Ck_3_8_1, d2Ck_3_8_2, d2Ck_3_8_3, d2Ck_3_9_0, d2Ck_3_9_1, d2Ck_3_9_2, d2Ck_3_9_3, d2Ck_3_10_0, d2Ck_3_10_1, d2Ck_3_10_2, d2Ck_3_10_3]
private lemma d2Chk_3_1 : d2CheckOneB 3 4 4 6 5 1 = true := by decide +kernel

private lemma d2Ck_4_8_0 : d2ChunkOK 3 4 5 5 5 8 0 [] = true := by decide +kernel
private lemma d2Ck_4_8_1 : d2ChunkOK 3 4 5 5 5 8 1 [] = true := by decide +kernel
private lemma d2Ck_4_8_2 : d2ChunkOK 3 4 5 5 5 8 2 [] = true := by decide +kernel
private lemma d2Ck_4_8_3 : d2ChunkOK 3 4 5 5 5 8 3 [] = true := by decide +kernel
private lemma d2Ck_4_9_0 : d2ChunkOK 3 4 5 5 5 9 0 [] = true := by decide +kernel
private lemma d2Ck_4_9_1 : d2ChunkOK 3 4 5 5 5 9 1 [] = true := by decide +kernel
private lemma d2Ck_4_9_2 : d2ChunkOK 3 4 5 5 5 9 2 [] = true := by decide +kernel
private lemma d2Ck_4_9_3 : d2ChunkOK 3 4 5 5 5 9 3 [] = true := by decide +kernel
private lemma d2Ck_4_10_0 : d2ChunkOK 3 4 5 5 5 10 0 [] = true := by decide +kernel
private lemma d2Ck_4_10_1 : d2ChunkOK 3 4 5 5 5 10 1 [] = true := by decide +kernel
private lemma d2Ck_4_10_2 : d2ChunkOK 3 4 5 5 5 10 2 [] = true := by decide +kernel
private lemma d2Ck_4_10_3 : d2ChunkOK 3 4 5 5 5 10 3 [] = true := by decide +kernel
private lemma d2Chk_4_0 : d2CheckOneB 3 4 5 5 5 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ [] fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_4_8_0, d2Ck_4_8_1, d2Ck_4_8_2, d2Ck_4_8_3, d2Ck_4_9_0, d2Ck_4_9_1, d2Ck_4_9_2, d2Ck_4_9_3, d2Ck_4_10_0, d2Ck_4_10_1, d2Ck_4_10_2, d2Ck_4_10_3]
private lemma d2Chk_4_1 : d2CheckOneB 3 4 5 5 5 1 = true := by decide +kernel

private lemma d2Ck_5_8_0 : d2ChunkOK 3 4 5 6 4 8 0 [] = true := by decide +kernel
private lemma d2Ck_5_8_1 : d2ChunkOK 3 4 5 6 4 8 1 [] = true := by decide +kernel
private lemma d2Ck_5_8_2 : d2ChunkOK 3 4 5 6 4 8 2 [] = true := by decide +kernel
private lemma d2Ck_5_8_3 : d2ChunkOK 3 4 5 6 4 8 3 [] = true := by decide +kernel
private lemma d2Ck_5_9_0 : d2ChunkOK 3 4 5 6 4 9 0 [] = true := by decide +kernel
private lemma d2Ck_5_9_1 : d2ChunkOK 3 4 5 6 4 9 1 [] = true := by decide +kernel
private lemma d2Ck_5_9_2 : d2ChunkOK 3 4 5 6 4 9 2 [] = true := by decide +kernel
private lemma d2Ck_5_9_3 : d2ChunkOK 3 4 5 6 4 9 3 [] = true := by decide +kernel
private lemma d2Ck_5_10_0 : d2ChunkOK 3 4 5 6 4 10 0 [] = true := by decide +kernel
private lemma d2Ck_5_10_1 : d2ChunkOK 3 4 5 6 4 10 1 [] = true := by decide +kernel
private lemma d2Ck_5_10_2 : d2ChunkOK 3 4 5 6 4 10 2 [] = true := by decide +kernel
private lemma d2Ck_5_10_3 : d2ChunkOK 3 4 5 6 4 10 3 [] = true := by decide +kernel
private lemma d2Chk_5_0 : d2CheckOneB 3 4 5 6 4 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ [] fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_5_8_0, d2Ck_5_8_1, d2Ck_5_8_2, d2Ck_5_8_3, d2Ck_5_9_0, d2Ck_5_9_1, d2Ck_5_9_2, d2Ck_5_9_3, d2Ck_5_10_0, d2Ck_5_10_1, d2Ck_5_10_2, d2Ck_5_10_3]
private lemma d2Chk_5_1 : d2CheckOneB 3 4 5 6 4 1 = true := by decide +kernel

private def d2L_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 2, 1, 0, 5), (0, 3, 0, 1, 4), (0, 3, 0, 2, 3), (0, 3, 0, 3, 2), (0, 3, 1, 0, 4),
   (0, 4, 0, 1, 3), (0, 4, 0, 2, 2), (0, 5, 0, 1, 2), (0, 3, 1, 0, 5), (0, 4, 0, 1, 4),
   (0, 4, 0, 2, 3), (0, 4, 0, 3, 2), (0, 5, 0, 1, 3), (0, 5, 0, 2, 2), (0, 5, 0, 1, 4),
   (0, 5, 0, 2, 3), (0, 5, 0, 3, 2)]

private lemma d2Ck_6_8_0 : d2ChunkOK 3 5 4 5 5 8 0 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_8_1 : d2ChunkOK 3 5 4 5 5 8 1 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_8_2 : d2ChunkOK 3 5 4 5 5 8 2 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_8_3 : d2ChunkOK 3 5 4 5 5 8 3 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_9_0 : d2ChunkOK 3 5 4 5 5 9 0 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_9_1 : d2ChunkOK 3 5 4 5 5 9 1 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_9_2 : d2ChunkOK 3 5 4 5 5 9 2 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_9_3 : d2ChunkOK 3 5 4 5 5 9 3 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_10_0 : d2ChunkOK 3 5 4 5 5 10 0 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_10_1 : d2ChunkOK 3 5 4 5 5 10 1 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_10_2 : d2ChunkOK 3 5 4 5 5 10 2 d2L_6 = true := by decide +kernel
private lemma d2Ck_6_10_3 : d2ChunkOK 3 5 4 5 5 10 3 d2L_6 = true := by decide +kernel
private lemma d2Chk_6_0 : d2CheckOneB 3 5 4 5 5 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ d2L_6 fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_6_8_0, d2Ck_6_8_1, d2Ck_6_8_2, d2Ck_6_8_3, d2Ck_6_9_0, d2Ck_6_9_1, d2Ck_6_9_2, d2Ck_6_9_3, d2Ck_6_10_0, d2Ck_6_10_1, d2Ck_6_10_2, d2Ck_6_10_3]
private lemma d2Chk_6_1 : d2CheckOneB 3 5 4 5 5 1 = true := by decide +kernel

private def d2L_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 2, 0, 1, 5), (0, 3, 0, 1, 4), (0, 3, 0, 2, 3), (0, 3, 0, 3, 2), (0, 3, 0, 4, 1),
   (0, 4, 0, 1, 3), (0, 4, 0, 2, 2), (0, 4, 0, 3, 1), (1, 0, 2, 0, 5), (1, 0, 3, 0, 4),
   (1, 0, 4, 0, 3), (2, 0, 3, 0, 3), (2, 0, 4, 0, 2), (3, 0, 3, 0, 2), (3, 0, 4, 0, 1),
   (4, 0, 3, 0, 1), (0, 3, 0, 1, 5), (0, 4, 0, 1, 4), (0, 4, 0, 2, 3), (0, 4, 0, 3, 2),
   (1, 0, 3, 0, 5), (1, 0, 4, 0, 4), (2, 0, 4, 0, 3), (3, 0, 4, 0, 2), (0, 4, 0, 1, 5),
   (1, 0, 4, 0, 5)]

private lemma d2Ck_7_8_0 : d2ChunkOK 4 4 4 4 6 8 0 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_8_1 : d2ChunkOK 4 4 4 4 6 8 1 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_8_2 : d2ChunkOK 4 4 4 4 6 8 2 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_8_3 : d2ChunkOK 4 4 4 4 6 8 3 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_8_4 : d2ChunkOK 4 4 4 4 6 8 4 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_9_0 : d2ChunkOK 4 4 4 4 6 9 0 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_9_1 : d2ChunkOK 4 4 4 4 6 9 1 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_9_2 : d2ChunkOK 4 4 4 4 6 9 2 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_9_3 : d2ChunkOK 4 4 4 4 6 9 3 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_9_4 : d2ChunkOK 4 4 4 4 6 9 4 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_10_0 : d2ChunkOK 4 4 4 4 6 10 0 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_10_1 : d2ChunkOK 4 4 4 4 6 10 1 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_10_2 : d2ChunkOK 4 4 4 4 6 10 2 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_10_3 : d2ChunkOK 4 4 4 4 6 10 3 d2L_7 = true := by decide +kernel
private lemma d2Ck_7_10_4 : d2ChunkOK 4 4 4 4 6 10 4 d2L_7 = true := by decide +kernel
private lemma d2Chk_7_0 : d2CheckOneB 4 4 4 4 6 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ d2L_7 fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_7_8_0, d2Ck_7_8_1, d2Ck_7_8_2, d2Ck_7_8_3, d2Ck_7_8_4, d2Ck_7_9_0, d2Ck_7_9_1, d2Ck_7_9_2, d2Ck_7_9_3, d2Ck_7_9_4, d2Ck_7_10_0, d2Ck_7_10_1, d2Ck_7_10_2, d2Ck_7_10_3, d2Ck_7_10_4]
private lemma d2Chk_7_1 : d2CheckOneB 4 4 4 4 6 1 = true := by decide +kernel

private def d2L_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 2, 0, 1, 5), (0, 2, 0, 2, 4), (0, 2, 0, 4, 2), (0, 2, 0, 5, 1), (0, 3, 0, 1, 4),
   (0, 3, 0, 2, 3), (0, 3, 0, 3, 2), (0, 3, 0, 4, 1), (0, 4, 0, 1, 3), (0, 4, 0, 2, 2),
   (0, 4, 0, 3, 1), (1, 0, 4, 0, 3), (3, 0, 4, 0, 1), (4, 0, 1, 3, 0), (4, 0, 3, 1, 0),
   (0, 3, 0, 1, 5), (0, 3, 0, 2, 4), (0, 3, 0, 4, 2), (0, 3, 0, 5, 1), (0, 4, 0, 1, 4),
   (0, 4, 0, 2, 3), (0, 4, 0, 3, 2), (0, 4, 0, 4, 1), (0, 4, 0, 2, 4), (0, 4, 0, 4, 2)]

private lemma d2Ck_8_8_0 : d2ChunkOK 4 4 4 5 5 8 0 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_8_1 : d2ChunkOK 4 4 4 5 5 8 1 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_8_2 : d2ChunkOK 4 4 4 5 5 8 2 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_8_3 : d2ChunkOK 4 4 4 5 5 8 3 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_8_4 : d2ChunkOK 4 4 4 5 5 8 4 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_9_0 : d2ChunkOK 4 4 4 5 5 9 0 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_9_1 : d2ChunkOK 4 4 4 5 5 9 1 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_9_2 : d2ChunkOK 4 4 4 5 5 9 2 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_9_3 : d2ChunkOK 4 4 4 5 5 9 3 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_9_4 : d2ChunkOK 4 4 4 5 5 9 4 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_10_0 : d2ChunkOK 4 4 4 5 5 10 0 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_10_1 : d2ChunkOK 4 4 4 5 5 10 1 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_10_2 : d2ChunkOK 4 4 4 5 5 10 2 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_10_3 : d2ChunkOK 4 4 4 5 5 10 3 d2L_8 = true := by decide +kernel
private lemma d2Ck_8_10_4 : d2ChunkOK 4 4 4 5 5 10 4 d2L_8 = true := by decide +kernel
private lemma d2Chk_8_0 : d2CheckOneB 4 4 4 5 5 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ d2L_8 fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_8_8_0, d2Ck_8_8_1, d2Ck_8_8_2, d2Ck_8_8_3, d2Ck_8_8_4, d2Ck_8_9_0, d2Ck_8_9_1, d2Ck_8_9_2, d2Ck_8_9_3, d2Ck_8_9_4, d2Ck_8_10_0, d2Ck_8_10_1, d2Ck_8_10_2, d2Ck_8_10_3, d2Ck_8_10_4]
private lemma d2Chk_8_1 : d2CheckOneB 4 4 4 5 5 1 = true := by decide +kernel

private def d2L_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 2, 0, 5), (0, 1, 3, 0, 4), (0, 2, 1, 0, 5), (0, 3, 1, 0, 4), (0, 4, 0, 1, 3),
   (0, 4, 0, 3, 1), (1, 0, 4, 0, 3), (1, 0, 5, 0, 2), (2, 0, 5, 0, 1), (3, 0, 4, 0, 1),
   (4, 0, 1, 3, 0), (4, 0, 3, 1, 0), (0, 1, 3, 0, 5), (0, 3, 1, 0, 5), (1, 0, 5, 0, 3),
   (3, 0, 5, 0, 1)]

private lemma d2Ck_9_8_0 : d2ChunkOK 4 4 5 4 5 8 0 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_8_1 : d2ChunkOK 4 4 5 4 5 8 1 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_8_2 : d2ChunkOK 4 4 5 4 5 8 2 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_8_3 : d2ChunkOK 4 4 5 4 5 8 3 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_8_4 : d2ChunkOK 4 4 5 4 5 8 4 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_9_0 : d2ChunkOK 4 4 5 4 5 9 0 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_9_1 : d2ChunkOK 4 4 5 4 5 9 1 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_9_2 : d2ChunkOK 4 4 5 4 5 9 2 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_9_3 : d2ChunkOK 4 4 5 4 5 9 3 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_9_4 : d2ChunkOK 4 4 5 4 5 9 4 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_10_0 : d2ChunkOK 4 4 5 4 5 10 0 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_10_1 : d2ChunkOK 4 4 5 4 5 10 1 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_10_2 : d2ChunkOK 4 4 5 4 5 10 2 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_10_3 : d2ChunkOK 4 4 5 4 5 10 3 d2L_9 = true := by decide +kernel
private lemma d2Ck_9_10_4 : d2ChunkOK 4 4 5 4 5 10 4 d2L_9 = true := by decide +kernel
private lemma d2Chk_9_0 : d2CheckOneB 4 4 5 4 5 0 = true := by
  refine d2Check_of_chunks _ _ _ _ _ d2L_9 fun s c0 hs hc0 => ?_
  rcases hs with rfl | rfl | rfl <;> interval_cases c0
  exacts [d2Ck_9_8_0, d2Ck_9_8_1, d2Ck_9_8_2, d2Ck_9_8_3, d2Ck_9_8_4, d2Ck_9_9_0, d2Ck_9_9_1, d2Ck_9_9_2, d2Ck_9_9_3, d2Ck_9_9_4, d2Ck_9_10_0, d2Ck_9_10_1, d2Ck_9_10_2, d2Ck_9_10_3, d2Ck_9_10_4]
private lemma d2Chk_9_1 : d2CheckOneB 4 4 5 4 5 1 = true := by decide +kernel

private def isCanonB (a0 a1 a2 a3 a4 : ℕ) : Bool :=
  (a0 == 3 && a1 == 4 && a2 == 3 && a3 == 6 && a4 == 6) ||
  (a0 == 3 && a1 == 4 && a2 == 4 && a3 == 5 && a4 == 6) ||
  (a0 == 3 && a1 == 4 && a2 == 4 && a3 == 6 && a4 == 5) ||
  (a0 == 3 && a1 == 4 && a2 == 5 && a3 == 5 && a4 == 5) ||
  (a0 == 3 && a1 == 4 && a2 == 5 && a3 == 6 && a4 == 4) ||
  (a0 == 3 && a1 == 5 && a2 == 4 && a3 == 5 && a4 == 5) ||
  (a0 == 4 && a1 == 4 && a2 == 4 && a3 == 4 && a4 == 6) ||
  (a0 == 4 && a1 == 4 && a2 == 4 && a3 == 5 && a4 == 5) ||
  (a0 == 4 && a1 == 4 && a2 == 5 && a3 == 4 && a4 == 5)

private def hasCanonDihedral (b0 b1 b2 b3 b4 : ℕ) : Bool :=
  isCanonB b0 b1 b2 b3 b4 || isCanonB b1 b2 b3 b4 b0 || isCanonB b2 b3 b4 b0 b1 ||
  isCanonB b3 b4 b0 b1 b2 || isCanonB b4 b0 b1 b2 b3 ||
  isCanonB b0 b4 b3 b2 b1 || isCanonB b1 b0 b4 b3 b2 || isCanonB b2 b1 b0 b4 b3 ||
  isCanonB b3 b2 b1 b0 b4 || isCanonB b4 b3 b2 b1 b0

private def d2CanonBCheck : Bool :=
  allThrough (fun b0 =>
    allThrough (fun b1 =>
      allThrough (fun b2 =>
        allThrough (fun b3 =>
          if b0 + b1 + b2 + b3 < 22 then
            let b4 := 22 - (b0 + b1 + b2 + b3)
            if 1 ≤ b0 && 1 ≤ b1 && 1 ≤ b2 && 1 ≤ b3 && 1 ≤ b4 &&
               b4 + b1 ≤ 10 && b0 + b2 ≤ 10 && b1 + b3 ≤ 10 && b2 + b4 ≤ 10 && b3 + b0 ≤ 10 &&
               (8 - (b4 + b1)) + (8 - (b0 + b2)) + (8 - (b1 + b3)) + (8 - (b2 + b4)) + (8 - (b3 + b0)) ≤ 2 &&
               12 ≤ b0 * b1 && 12 ≤ b1 * b2 && 12 ≤ b2 * b3 && 12 ≤ b3 * b4 && 12 ≤ b4 * b0 then
              hasCanonDihedral b0 b1 b2 b3 b4
            else true
          else true) 9) 9) 9) 9

private lemma d2CanonBCheck_true : d2CanonBCheck = true := by decide +kernel

private lemma d2Chk_of_isCanonB {a0 a1 a2 a3 a4 : ℕ} (h : isCanonB a0 a1 a2 a3 a4 = true) :
    d2CheckOneB a0 a1 a2 a3 a4 0 = true ∧ d2CheckOneB a0 a1 a2 a3 a4 1 = true := by
  unfold isCanonB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((((⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) |
    ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) |
    ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) |
    ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) |
    ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨d2Chk_1_0, d2Chk_1_1⟩
  · exact ⟨d2Chk_2_0, d2Chk_2_1⟩
  · exact ⟨d2Chk_3_0, d2Chk_3_1⟩
  · exact ⟨d2Chk_4_0, d2Chk_4_1⟩
  · exact ⟨d2Chk_5_0, d2Chk_5_1⟩
  · exact ⟨d2Chk_6_0, d2Chk_6_1⟩
  · exact ⟨d2Chk_7_0, d2Chk_7_1⟩
  · exact ⟨d2Chk_8_0, d2Chk_8_1⟩
  · exact ⟨d2Chk_9_0, d2Chk_9_1⟩

-- Helper: C_5 cut cost lemma for |D| = 2 (separated for fast elaboration)
private lemma d2_cut_k {H : SimpleGraph (Fin 24)}
    (hbad : ∀ c : Fin 24 → Bool, 42 < bad24 H c)
    (B' : Fin 5 → Finset (Fin 24)) (D' : Finset (Fin 24)) (x y : Fin 24)
    (hxy_ne : x ≠ y) (hD_eq : D' = {x, y})
    (hB_disj : ∀ {i j : Fin 5}, i ≠ j → Disjoint (B' i) (B' j))
    (hBD_disj : ∀ j : Fin 5, Disjoint (B' j) D')
    (hmem_B_or_D : ∀ u : Fin 24, (∃ j : Fin 5, u ∈ B' j) ∨ u ∈ D')
    (hB_adj : ∀ {i j : Fin 5} {u w : Fin 24}, u ∈ B' i → w ∈ B' j → H.Adj u w → j = i + 1 ∨ i = j + 1)
    (k : Fin 5) (bx by_ : Bool) :
    let ePair (j : Fin 5) : ℕ := ∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if H.Adj u v then 1 else 0
    let cx (j : Fin 5) : ℕ := (B' j ∩ H.neighborFinset x).card
    let cy (j : Fin 5) : ℕ := (B' j ∩ H.neighborFinset y).card
    let eD : ℕ := if H.Adj x y then 1 else 0
    let ax := cx k + cx (k + 2)
    let ay := cy k + cy (k + 2)
    let sx := cx 0 + cx 1 + cx 2 + cx 3 + cx 4
    let sy := cy 0 + cy 1 + cy 2 + cy 3 + cy 4
    22 ≤ ePair (k + 3) +
      ((if bx then ax else sx - ax) + (if by_ then ay else sy - ay) + (if bx = by_ then eD else 0)) := by
  intro ePair cx cy eD ax ay sx sy
  have hxD : x ∈ D' := by rw [hD_eq]; simp
  have hyD : y ∈ D' := by rw [hD_eq]; simp
  let c (u : Fin 24) : Bool :=
    if u = x then bx else if u = y then by_ else decide (u ∈ B' k ∨ u ∈ B' (k + 2))
  have h44 := bad24_ge44 hbad c
  set B0 := B' k ∪ B' (k + 2)
  set B1 := B' (k + 1) ∪ B' (k + 3) ∪ B' (k + 4)
  have hdisB0B1 : Disjoint B0 B1 := by
    refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
    · refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
        ⟨hB_disj (fin5_ne_add 1 k (by decide)), hB_disj (fin5_ne_add 3 k (by decide))⟩,
        hB_disj (fin5_ne_add 4 k (by decide))⟩
    · refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
        ⟨hB_disj (fin5_ne_shift 2 1 k (by decide)), hB_disj (fin5_ne_shift 2 3 k (by decide))⟩,
        hB_disj (fin5_ne_shift 2 4 k (by decide))⟩
  have hU_all : B0 ∪ B1 ∪ D' = univ := by
    ext u; simp only [mem_union, mem_univ, iff_true, B0, B1]
    rcases hmem_B_or_D u with ⟨j, hj⟩ | huD
    · left
      have h5 : ∀ a b : Fin 5, b = a ∨ b = a + 2 ∨ b = a + 1 ∨ b = a + 3 ∨ b = a + 4 := by decide
      rcases h5 k j with rfl | rfl | rfl | rfl | rfl <;> simp [hj]
    · exact Or.inr huD
  have hdis_BD : Disjoint (B0 ∪ B1) D' := by
    simp only [B0, B1, Finset.disjoint_union_left]
    exact ⟨⟨hBD_disj _, hBD_disj _⟩, ⟨⟨hBD_disj _, hBD_disj _⟩, hBD_disj _⟩⟩
  have hc_B0 : ∀ u ∈ B0, c u = true := by
    intro u hu
    have huD : u ∉ D' := Finset.disjoint_left.1 hdis_BD (mem_union.2 (Or.inl hu))
    have hux : u ≠ x := fun h => huD (h ▸ hxD)
    have huy : u ≠ y := fun h => huD (h ▸ hyD)
    simp only [c, hux, huy, ↓reduceIte, decide_eq_true_eq]; exact mem_union.1 hu
  have hc_B1 : ∀ u ∈ B1, c u = false := by
    intro u hu
    have huD : u ∉ D' := Finset.disjoint_left.1 hdis_BD (mem_union.2 (Or.inr hu))
    have huB0 : u ∉ B0 := Finset.disjoint_right.1 hdisB0B1 hu
    have hux : u ≠ x := fun h => huD (h ▸ hxD)
    have huy : u ≠ y := fun h => huD (h ▸ hyD)
    simp only [c, hux, huy, ↓reduceIte, decide_eq_false_iff_not]; exact fun h => huB0 (mem_union.2 h)
  have hcx_val : c x = bx := by simp [c]
  have hcy_val : c y = by_ := by simp [c, hxy_ne.symm]
  have hB0_zero : ∀ u ∈ B0, ∀ v ∈ B0, ¬ H.Adj u v := by
    intro u hu v hv huv
    rcases mem_union.1 hu with hu1 | hu2 <;> rcases mem_union.1 hv with hv1 | hv2
    · exact (by decide : ∀ a : Fin 5, ¬ (a = a + 1 ∨ a = a + 1)) k (hB_adj hu1 hv1 huv)
    · exact (by decide : ∀ a : Fin 5, ¬ (a + 2 = a + 1 ∨ a = a + 2 + 1)) k (hB_adj hu1 hv2 huv)
    · exact (by decide : ∀ a : Fin 5, ¬ (a = a + 2 + 1 ∨ a + 2 = a + 1)) k (hB_adj hu2 hv1 huv)
    · exact (by decide : ∀ a : Fin 5, ¬ (a + 2 = a + 2 + 1 ∨ a + 2 = a + 2 + 1)) k (hB_adj hu2 hv2 huv)
  have h13 : Disjoint (B' (k + 1)) (B' (k + 3)) := hB_disj (fin5_ne_shift 1 3 k (by decide))
  have hd34 : Disjoint (B' (k + 3)) (B' (k + 4)) := hB_disj (fin5_ne_shift 3 4 k (by decide))
  have h134 : Disjoint (B' (k + 1) ∪ B' (k + 3)) (B' (k + 4)) :=
    Finset.disjoint_union_left.2 ⟨hB_disj (fin5_ne_shift 1 4 k (by decide)), hd34⟩
  have hsplitB1 : ∀ (f : Fin 24 → ℕ), ∑ u ∈ B1, f u =
      (∑ u ∈ B' (k + 1), f u) + (∑ u ∈ B' (k + 3), f u) + (∑ u ∈ B' (k + 4), f u) := by
    intro f; simp only [B1]; rw [sum_union h134, sum_union h13]
  have hsum_B1 : (∑ u ∈ B1, ∑ v ∈ B1, if H.Adj u v then (1 : ℕ) else 0) = 2 * ePair (k + 3) := by
    have hz_pair : ∀ (d1 d2 : Fin 5), (¬ (d2 = d1 + 1 ∨ d1 = d2 + 1)) →
        (∑ u ∈ B' (k + d1), ∑ v ∈ B' (k + d2), if H.Adj u v then (1 : ℕ) else 0) = 0 := by
      intro d1 d2 hno
      apply sum_eq_zero; intro u hu; apply sum_eq_zero; intro v hv
      split_ifs with huv
      · exact absurd (fin5_adj_cancel k d1 d2 (hB_adj hu hv huv)) hno
      · rfl
    rw [hsplitB1]
    have h1_0 : (∑ u ∈ B' (k + 1), ∑ v ∈ B1, if H.Adj u v then (1 : ℕ) else 0) = 0 := by
      rw [sum_congr rfl fun u _ => hsplitB1 _, sum_add_distrib, sum_add_distrib,
        hz_pair 1 1 (by decide), hz_pair 1 3 (by decide), hz_pair 1 4 (by decide)]
    have h3_eq : (∑ u ∈ B' (k + 3), ∑ v ∈ B1, if H.Adj u v then (1 : ℕ) else 0) = ePair (k + 3) := by
      rw [sum_congr rfl fun u _ => hsplitB1 _, sum_add_distrib, sum_add_distrib,
        hz_pair 3 1 (by decide), hz_pair 3 3 (by decide), zero_add, zero_add]
      have h4eq : k + 3 + 1 = k + 4 := (by decide : ∀ a : Fin 5, a + 3 + 1 = a + 4) k
      dsimp only [ePair]; rw [h4eq]
    have h4_eq : (∑ u ∈ B' (k + 4), ∑ v ∈ B1, if H.Adj u v then (1 : ℕ) else 0) = ePair (k + 3) := by
      rw [sum_congr rfl fun u _ => hsplitB1 _, sum_add_distrib, sum_add_distrib,
        hz_pair 4 1 (by decide), hz_pair 4 4 (by decide), zero_add, add_zero, sum_comm]
      have h4eq : k + 3 + 1 = k + 4 := (by decide : ∀ a : Fin 5, a + 3 + 1 = a + 4) k
      dsimp only [ePair]; rw [h4eq]
      apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _; simp [H.adj_comm u v]
    rw [h1_0, h3_eq, h4_eq]; ring
  have hN_B0 : ∀ z ∈ D', (∑ v ∈ B0, if H.Adj z v then (1 : ℕ) else 0) =
      (B' k ∩ H.neighborFinset z).card + (B' (k + 2) ∩ H.neighborFinset z).card := by
    intro z _; simp only [B0]; rw [sum_union (hB_disj (fin5_ne_add 2 k (by decide)))]
    congr 1 <;> (rw [← card_filter]; congr 1; ext v; simp [mem_neighborFinset])
  have hN_B1 : ∀ z ∈ D', (∑ v ∈ B1, if H.Adj z v then (1 : ℕ) else 0) =
      (B' (k + 1) ∩ H.neighborFinset z).card + (B' (k + 3) ∩ H.neighborFinset z).card +
      (B' (k + 4) ∩ H.neighborFinset z).card := by
    intro z _; rw [hsplitB1]
    congr 1; congr 1 <;> (rw [← card_filter]; congr 1; ext v; simp [mem_neighborFinset])
    rw [← card_filter]; congr 1; ext v; simp [mem_neighborFinset]
  have hbad_eq : bad24 H c = 2 * ePair (k + 3) +
      2 * ((if bx then ax else sx - ax) + (if by_ then ay else sy - ay) + (if bx = by_ then eD else 0)) := by
    unfold bad24
    rw [← hU_all, sum_union hdis_BD, sum_union hdisB0B1, hU_all]
    have h1_part : (∑ u ∈ B0, ∑ v : Fin 24, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) =
        (if bx then ax else 0) + (if by_ then ay else 0) := by
      have hstep : ∀ u ∈ B0, (∑ v : Fin 24, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) =
          (if H.Adj u x ∧ bx = true then 1 else 0) + (if H.Adj u y ∧ by_ = true then 1 else 0) := by
        intro u hu
        rw [← hU_all, sum_union hdis_BD, sum_union hdisB0B1]
        have hz0 : (∑ v ∈ B0, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) = 0 :=
          sum_eq_zero fun v hv => by simp [hB0_zero u hu v hv]
        have hz1 : (∑ v ∈ B1, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) = 0 :=
          sum_eq_zero fun v hv => by rw [hc_B0 u hu, hc_B1 v hv]; simp
        rw [hz0, hz1, zero_add, zero_add, hD_eq, sum_pair hxy_ne, hc_B0 u hu, hcx_val, hcy_val]
        simp [eq_comm]
      rw [sum_congr rfl hstep, sum_add_distrib]
      congr 1
      · cases bx
        · simp
        · simp only [and_true, ↓reduceIte]; dsimp only [ax, cx]; rw [← hN_B0 x hxD]
          apply sum_congr rfl; intro u _; simp [H.adj_comm u x]
      · cases by_
        · simp
        · simp only [and_true, ↓reduceIte]; dsimp only [ay, cy]; rw [← hN_B0 y hyD]
          apply sum_congr rfl; intro u _; simp [H.adj_comm u y]
    have h2_part : (∑ u ∈ B1, ∑ v : Fin 24, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) =
        2 * ePair (k + 3) + (if bx then 0 else sx - ax) + (if by_ then 0 else sy - ay) := by
      have hstep : ∀ u ∈ B1, (∑ v : Fin 24, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) =
          (∑ v ∈ B1, if H.Adj u v then (1 : ℕ) else 0) +
          (if H.Adj u x ∧ bx = false then 1 else 0) +
          (if H.Adj u y ∧ by_ = false then 1 else 0) := by
        intro u hu
        rw [← hU_all, sum_union hdis_BD, sum_union hdisB0B1]
        have hz0 : (∑ v ∈ B0, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) = 0 :=
          sum_eq_zero fun v hv => by rw [hc_B1 u hu, hc_B0 v hv]; simp
        have h11 : (∑ v ∈ B1, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) =
            ∑ v ∈ B1, if H.Adj u v then (1 : ℕ) else 0 :=
          sum_congr rfl fun v hv => by rw [hc_B1 u hu, hc_B1 v hv]; simp
        rw [hz0, zero_add, h11, hD_eq, sum_pair hxy_ne, hc_B1 u hu, hcx_val, hcy_val]
        simp [eq_comm, add_assoc]
      rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, hsum_B1]
      have hx2 : (∑ u ∈ B1, if H.Adj u x ∧ bx = false then (1 : ℕ) else 0) = if bx then 0 else sx - ax := by
        cases bx
        · simp only [and_true]
          have hxsh := fin5_sum_shift cx k; have hnb := hN_B1 x hxD
          have hcomm : (∑ u ∈ B1, if H.Adj u x then (1 : ℕ) else 0) = ∑ u ∈ B1, if H.Adj x u then 1 else 0 :=
            sum_congr rfl fun u _ => by simp [H.adj_comm u x]
          rw [hcomm, hnb]; dsimp only [sx, ax, cx] at hxsh ⊢; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp
      have hy2 : (∑ u ∈ B1, if H.Adj u y ∧ by_ = false then (1 : ℕ) else 0) = if by_ then 0 else sy - ay := by
        cases by_
        · simp only [and_true]
          have hysh := fin5_sum_shift cy k; have hnb := hN_B1 y hyD
          have hcomm : (∑ u ∈ B1, if H.Adj u y then (1 : ℕ) else 0) = ∑ u ∈ B1, if H.Adj y u then 1 else 0 :=
            sum_congr rfl fun u _ => by simp [H.adj_comm u y]
          rw [hcomm, hnb]; dsimp only [sy, ay, cy] at hysh ⊢; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp
      rw [hx2, hy2]
    have h3_part : (∑ u ∈ D', ∑ v : Fin 24, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) =
        (if bx then ax else sx - ax) + (if by_ then ay else sy - ay) + 2 * (if bx = by_ then eD else 0) := by
      rw [hD_eq, sum_pair hxy_ne]
      have hzx : (∑ v : Fin 24, if H.Adj x v ∧ c x = c v then (1 : ℕ) else 0) =
          (if bx then ax else sx - ax) + (if bx = by_ then eD else 0) := by
        rw [← hU_all, sum_union hdis_BD, sum_union hdisB0B1, hD_eq, sum_pair hxy_ne]
        have hxself : (if H.Adj x x ∧ c x = c x then (1 : ℕ) else 0) = 0 := by simp
        have hxy_t : (if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = if bx = by_ then eD else 0 := by
          rw [hcx_val, hcy_val]; dsimp only [eD]; by_cases hxy : H.Adj x y <;> by_cases hbe : bx = by_ <;> simp [hxy, hbe]
        have hBx : (∑ v ∈ B0, if H.Adj x v ∧ c x = c v then (1 : ℕ) else 0) +
            (∑ v ∈ B1, if H.Adj x v ∧ c x = c v then (1 : ℕ) else 0) = if bx then ax else sx - ax := by
          cases bx
          · have hz0 : (∑ v ∈ B0, if H.Adj x v ∧ c x = c v then (1 : ℕ) else 0) = 0 :=
              sum_eq_zero fun v hv => by rw [hcx_val, hc_B0 v hv]; simp
            have h11 : (∑ v ∈ B1, if H.Adj x v ∧ c x = c v then (1 : ℕ) else 0) =
                ∑ v ∈ B1, if H.Adj x v then 1 else 0 :=
              sum_congr rfl fun v hv => by rw [hcx_val, hc_B1 v hv]; simp
            rw [hz0, zero_add, h11, hN_B1 x hxD]
            have hxsh := fin5_sum_shift cx k; dsimp only [sx, ax, cx] at hxsh ⊢
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · have h00 : (∑ v ∈ B0, if H.Adj x v ∧ c x = c v then (1 : ℕ) else 0) =
                ∑ v ∈ B0, if H.Adj x v then 1 else 0 :=
              sum_congr rfl fun v hv => by rw [hcx_val, hc_B0 v hv]; simp
            have hz1 : (∑ v ∈ B1, if H.Adj x v ∧ c x = c v then (1 : ℕ) else 0) = 0 :=
              sum_eq_zero fun v hv => by rw [hcx_val, hc_B1 v hv]; simp
            rw [h00, hz1, add_zero, hN_B0 x hxD]; simp [ax, cx]
        rw [hxself, zero_add, hxy_t, hBx]
      have hzy : (∑ v : Fin 24, if H.Adj y v ∧ c y = c v then (1 : ℕ) else 0) =
          (if by_ then ay else sy - ay) + (if bx = by_ then eD else 0) := by
        rw [← hU_all, sum_union hdis_BD, sum_union hdisB0B1, hD_eq, sum_pair hxy_ne]
        have hyself : (if H.Adj y y ∧ c y = c y then (1 : ℕ) else 0) = 0 := by simp
        have hyx_t : (if H.Adj y x ∧ c y = c x then (1 : ℕ) else 0) = if bx = by_ then eD else 0 := by
          rw [hcx_val, hcy_val]; dsimp only [eD]
          by_cases hxy : H.Adj x y <;> by_cases hbe : bx = by_ <;> simp [hxy, hbe, H.adj_comm y x, eq_comm]
        have hBy : (∑ v ∈ B0, if H.Adj y v ∧ c y = c v then (1 : ℕ) else 0) +
            (∑ v ∈ B1, if H.Adj y v ∧ c y = c v then (1 : ℕ) else 0) = if by_ then ay else sy - ay := by
          cases by_
          · have hz0 : (∑ v ∈ B0, if H.Adj y v ∧ c y = c v then (1 : ℕ) else 0) = 0 :=
              sum_eq_zero fun v hv => by rw [hcy_val, hc_B0 v hv]; simp
            have h11 : (∑ v ∈ B1, if H.Adj y v ∧ c y = c v then (1 : ℕ) else 0) =
                ∑ v ∈ B1, if H.Adj y v then 1 else 0 :=
              sum_congr rfl fun v hv => by rw [hcy_val, hc_B1 v hv]; simp
            rw [hz0, zero_add, h11, hN_B1 y hyD]
            have hysh := fin5_sum_shift cy k; dsimp only [sy, ay, cy] at hysh ⊢
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · have h00 : (∑ v ∈ B0, if H.Adj y v ∧ c y = c v then (1 : ℕ) else 0) =
                ∑ v ∈ B0, if H.Adj y v then 1 else 0 :=
              sum_congr rfl fun v hv => by rw [hcy_val, hc_B0 v hv]; simp
            have hz1 : (∑ v ∈ B1, if H.Adj y v ∧ c y = c v then (1 : ℕ) else 0) = 0 :=
              sum_eq_zero fun v hv => by rw [hcy_val, hc_B1 v hv]; simp
            rw [h00, hz1, add_zero, hN_B0 y hyD]; simp [ay, cy]
        rw [hyself, add_zero, hyx_t, hBy]
      rw [hzx, hzy]; ring
    rw [h1_part, h2_part, h3_part]
    cases bx <;> cases by_ <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;> ring
  omega

private lemma d2_edge_sum_le {H : SimpleGraph (Fin 24)}
    (h112 : H.edgeFinset.card ≤ 112)
    (B' : Fin 5 → Finset (Fin 24)) (D' : Finset (Fin 24)) (x y : Fin 24)
    (hxy_ne : x ≠ y) (hD_eq : D' = {x, y})
    (hB_disj : ∀ {i j : Fin 5}, i ≠ j → Disjoint (B' i) (B' j))
    (hBD_disj : ∀ j : Fin 5, Disjoint (B' j) D')
    (hmem_B_or_D : ∀ u : Fin 24, (∃ j : Fin 5, u ∈ B' j) ∨ u ∈ D')
    (hB_adj : ∀ {i j : Fin 5} {u w : Fin 24}, u ∈ B' i → w ∈ B' j → H.Adj u w → j = i + 1 ∨ i = j + 1)
    (hdeg_x : H.degree x = (B' 0 ∩ H.neighborFinset x).card + (B' 1 ∩ H.neighborFinset x).card +
      (B' 2 ∩ H.neighborFinset x).card + (B' 3 ∩ H.neighborFinset x).card +
      (B' 4 ∩ H.neighborFinset x).card + (if H.Adj x y then 1 else 0))
    (hdeg_y : H.degree y = (B' 0 ∩ H.neighborFinset y).card + (B' 1 ∩ H.neighborFinset y).card +
      (B' 2 ∩ H.neighborFinset y).card + (B' 3 ∩ H.neighborFinset y).card +
      (B' 4 ∩ H.neighborFinset y).card + (if H.Adj x y then 1 else 0)) :
    let ePair (j : Fin 5) : ℕ := ∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if H.Adj u v then 1 else 0
    let cx (j : Fin 5) : ℕ := (B' j ∩ H.neighborFinset x).card
    let cy (j : Fin 5) : ℕ := (B' j ∩ H.neighborFinset y).card
    let eD : ℕ := if H.Adj x y then 1 else 0
    ePair 0 + ePair 1 + ePair 2 + ePair 3 + ePair 4 +
      (cx 0 + cx 1 + cx 2 + cx 3 + cx 4) + (cy 0 + cy 1 + cy 2 + cy 3 + cy 4) + eD ≤ 112 := by
  intro ePair cx cy eD
  have hxD : x ∈ D' := by rw [hD_eq]; simp
  have hyD : y ∈ D' := by rw [hD_eq]; simp
  have h2e : 2 * H.edgeFinset.card =
      2 * (ePair 0 + ePair 1 + ePair 2 + ePair 3 + ePair 4) +
      2 * (cx 0 + cx 1 + cx 2 + cx 3 + cx 4) +
      2 * (cy 0 + cy 1 + cy 2 + cy 3 + cy 4) + 2 * eD := by
    rw [← double_sum_eq_twice_edges H]
    let Ball := (univ : Finset (Fin 5)).biUnion B'
    have hunion : Ball ∪ D' = univ := by
      ext u; simp only [Ball, mem_union, mem_biUnion, mem_univ, true_and, iff_true]; exact hmem_B_or_D u
    have hdisBD : Disjoint Ball D' := by
      rw [Finset.disjoint_biUnion_left]; intro j _; exact hBD_disj j
    rw [← hunion, sum_union hdisBD]
    have hD_part : (∑ u ∈ D', ∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0) =
        (cx 0 + cx 1 + cx 2 + cx 3 + cx 4) + (cy 0 + cy 1 + cy 2 + cy 3 + cy 4) + 2 * eD := by
      rw [hD_eq, sum_pair hxy_ne]
      have hd1 : (∑ v : Fin 24, if H.Adj x v then (1 : ℕ) else 0) = H.degree x := by
        rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
      have hd2 : (∑ v : Fin 24, if H.Adj y v then (1 : ℕ) else 0) = H.degree y := by
        rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
      rw [hd1, hd2, hdeg_x, hdeg_y]; ring
    have hB_part : (∑ u ∈ Ball, ∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0) =
        2 * (ePair 0 + ePair 1 + ePair 2 + ePair 3 + ePair 4) +
        (cx 0 + cx 1 + cx 2 + cx 3 + cx 4) + (cy 0 + cy 1 + cy 2 + cy 3 + cy 4) := by
      have hsplit : ∀ u ∈ Ball, (∑ v : Fin 24, if H.Adj u v then (1 : ℕ) else 0) =
          (∑ v ∈ Ball, if H.Adj u v then 1 else 0) + (∑ v ∈ D', if H.Adj u v then 1 else 0) := by
        intro u _; rw [← hunion, sum_union hdisBD]
      rw [sum_congr rfl hsplit, sum_add_distrib]
      have hBD_sum : (∑ u ∈ Ball, ∑ v ∈ D', if H.Adj u v then (1 : ℕ) else 0) =
          (cx 0 + cx 1 + cx 2 + cx 3 + cx 4) + (cy 0 + cy 1 + cy 2 + cy 3 + cy 4) := by
        rw [sum_comm, hD_eq, sum_pair hxy_ne]
        have hbi : ∀ z : Fin 24, (∑ u ∈ Ball, if H.Adj u z then (1 : ℕ) else 0) =
            (B' 0 ∩ H.neighborFinset z).card + (B' 1 ∩ H.neighborFinset z).card +
            (B' 2 ∩ H.neighborFinset z).card + (B' 3 ∩ H.neighborFinset z).card +
            (B' 4 ∩ H.neighborFinset z).card := by
          intro z
          rw [sum_biUnion (fun i _ j _ hij => hB_disj hij)]
          have hterm : ∀ i : Fin 5, (∑ u ∈ B' i, if H.Adj u z then (1 : ℕ) else 0) = (B' i ∩ H.neighborFinset z).card := by
            intro i; rw [← card_filter]; congr 1; ext u
            simp only [mem_filter, mem_inter, mem_neighborFinset]
            exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
          rw [sum_congr rfl (fun i _ => hterm i), Fin.sum_univ_five]
        rw [hbi x, hbi y]
      have hBB_sum : (∑ u ∈ Ball, ∑ v ∈ Ball, if H.Adj u v then (1 : ℕ) else 0) =
          2 * (ePair 0 + ePair 1 + ePair 2 + ePair 3 + ePair 4) := by
        rw [sum_biUnion (fun i _ j _ hij => hB_disj hij)]
        have hrow : ∀ i : Fin 5, (∑ u ∈ B' i, ∑ v ∈ Ball, if H.Adj u v then (1 : ℕ) else 0) =
            ePair i + ePair (i + 4) := by
          intro i
          have hinner : ∀ u ∈ B' i, (∑ v ∈ Ball, if H.Adj u v then (1 : ℕ) else 0) =
              (∑ v ∈ B' (i + 1), if H.Adj u v then 1 else 0) +
              (∑ v ∈ B' (i + 4), if H.Adj u v then 1 else 0) := by
            intro u hu
            rw [sum_biUnion (fun a _ b _ hab => hB_disj hab), Fin.sum_univ_five,
              fin5_sum_shift (fun j => ∑ v ∈ B' j, if H.Adj u v then 1 else 0) i]
            have hz : ∀ j : Fin 5, j ≠ i + 1 → j ≠ i + 4 →
                (∑ v ∈ B' j, if H.Adj u v then (1 : ℕ) else 0) = 0 := by
              intro j h1 h4; apply sum_eq_zero; intro v hv
              split_ifs with huv
              · exfalso
                have haux : ∀ a b : Fin 5, (b = a + 1 ∨ a = b + 1) → b = a + 1 ∨ b = a + 4 := by decide
                rcases haux i j (hB_adj hu hv huv) with rfl | rfl <;> contradiction
              · rfl
            rw [hz i (fin5_ne_add 1 i (by decide)) (fin5_ne_add 4 i (by decide)),
              hz (i + 2) (fin5_ne_shift 2 1 i (by decide)) (fin5_ne_shift 2 4 i (by decide)),
              hz (i + 3) (fin5_ne_shift 3 1 i (by decide)) (fin5_ne_shift 3 4 i (by decide))]
            ring
          rw [sum_congr rfl hinner, sum_add_distrib]
          have h4 : (∑ u ∈ B' i, ∑ v ∈ B' (i + 4), if H.Adj u v then (1 : ℕ) else 0) = ePair (i + 4) := by
            rw [sum_comm]
            have heq : i + 4 + 1 = i := (by decide : ∀ a : Fin 5, a + 4 + 1 = a) i
            dsimp only [ePair]; rw [heq]
            apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _; simp [H.adj_comm u v]
          rw [h4]
        rw [sum_congr rfl (fun i _ => hrow i), Fin.sum_univ_five]
        have h04 : (0 : Fin 5) + 4 = 4 := by decide
        have h14 : (1 : Fin 5) + 4 = 0 := by decide
        have h24 : (2 : Fin 5) + 4 = 1 := by decide
        have h34 : (3 : Fin 5) + 4 = 2 := by decide
        have h44 : (4 : Fin 5) + 4 = 3 := by decide
        rw [h04, h14, h24, h34, h44]; ring
      rw [hBD_sum, hBB_sum]; ring
    rw [hunion, hB_part, hD_part]; ring
  omega

private lemma ar_sub_max {e p q m : ℕ} (hx : e + p ≤ m) (hy : e + q ≤ m) : e ≤ m - max p q := by omega
private lemma ar_sub_add {e p q m : ℕ} (h : e + p + q ≤ m) : e ≤ m - (p + q) := by omega

private lemma ar_kill {e ub k : ℕ} (h : ub + k ≤ 21) (hc : 22 ≤ e + k) (hu : e ≤ ub) : False := by omega
private lemma ar_kill6 {k0 k1 k2 k3 k4 e0 e1 e2 e3 e4 a b c : ℕ}
    (h : (22 - k0) + (22 - k1) + (22 - k2) + (22 - k3) + (22 - k4) > 112 - a - b - c)
    (hc0 : 22 ≤ e3 + k0) (hc1 : 22 ≤ e4 + k1) (hc2 : 22 ≤ e0 + k2) (hc3 : 22 ≤ e1 + k3)
    (hc4 : 22 ≤ e2 + k4) (hs : e0 + e1 + e2 + e3 + e4 + a + b + c ≤ 112) : False := by omega

set_option maxHeartbeats 1000000 in
private lemma d2_kill_cyc {H : SimpleGraph (Fin 24)} (tri : H.CliqueFree 3)
    (h8 : ∀ v : Fin 24, 8 ≤ H.degree v)
    (h10 : ∀ v : Fin 24, H.degree v ≤ 10)
    (hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u)
    (h112 : H.edgeFinset.card ≤ 112)
    (hbad : ∀ c : Fin 24 → Bool, 42 < bad24 H c)
    (cyc' : Fin 5 → Fin 24) (hce' : ∀ i : Fin 5, H.Adj (cyc' i) (cyc' (i + 1)))
    (hDle2 : (univ.filter (fun u : Fin 24 =>
      (univ.filter (fun i : Fin 5 => H.Adj u (cyc' i))).card ≤ 1)).card ≤ 2)
    (hcheckB :
      let B' (j : Fin 5) : Finset (Fin 24) :=
        univ.filter (fun u => H.Adj u (cyc' (j - 1)) ∧ H.Adj u (cyc' (j + 1)))
      (univ.filter (fun u : Fin 24 =>
        (univ.filter (fun i : Fin 5 => H.Adj u (cyc' i))).card ≤ 1)).card = 2 →
      12 ≤ (B' 0).card * (B' 1).card → 12 ≤ (B' 1).card * (B' 2).card →
      12 ≤ (B' 2).card * (B' 3).card → 12 ≤ (B' 3).card * (B' 4).card →
      12 ≤ (B' 4).card * (B' 0).card →
      d2CheckOneB (B' 0).card (B' 1).card (B' 2).card (B' 3).card (B' 4).card 0 = true ∧
      d2CheckOneB (B' 0).card (B' 1).card (B' 2).card (B' 3).card (B' 4).card 1 = true) :
    False := by
  let S' (u : Fin 24) : Finset (Fin 5) := univ.filter (fun i => H.Adj u (cyc' i))
  let D' : Finset (Fin 24) := univ.filter (fun u => (S' u).card ≤ 1)
  let B' (j : Fin 5) : Finset (Fin 24) :=
    univ.filter (fun u => H.Adj u (cyc' (j - 1)) ∧ H.Adj u (cyc' (j + 1)))
  have hDle2' : D'.card ≤ 2 := hDle2
  have hS'_no_adj (u : Fin 24) (i : Fin 5) : ¬ (i ∈ S' u ∧ i + 1 ∈ S' u) := by
    rintro ⟨h1, h2⟩; exact tf24 tri (mem_filter.1 h1).2 (mem_filter.1 h2).2 (hce' i)
  have hS'_le2 (u : Fin 24) : (S' u).card ≤ 2 := by
    have h := (fin5_pair_unique (fun i => decide (H.Adj u (cyc' i))) (fun i hi =>
      tf24 tri (of_decide_eq_true hi.1) (of_decide_eq_true hi.2) (hce' i))).1
    simpa [S'] using h
  have hS'_eq2 (u : Fin 24) (h2 : (S' u).card = 2) :
      ∃ j : Fin 5, ∀ i : Fin 5, i ∈ S' u ↔ i = j - 1 ∨ i = j + 1 := by
    have h := (fin5_pair_unique (fun i => decide (H.Adj u (cyc' i))) (fun i hi =>
      tf24 tri (of_decide_eq_true hi.1) (of_decide_eq_true hi.2) (hce' i))).2 (by simpa [S'] using h2)
    obtain ⟨j, hj⟩ := h; exact ⟨j, fun i => by simpa [S'] using hj i⟩
  have hB_mem (j : Fin 5) (u : Fin 24) : u ∈ B' j ↔ H.Adj u (cyc' (j - 1)) ∧ H.Adj u (cyc' (j + 1)) := by
    simp [B']
  have hB_card2 (j : Fin 5) {u : Fin 24} (hu : u ∈ B' j) : (S' u).card = 2 := by
    rw [hB_mem] at hu
    have hsub : ({j - 1, j + 1} : Finset (Fin 5)) ⊆ S' u := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi
      simp only [S', mem_filter, mem_univ, true_and]; rcases hi with rfl | rfl; exact hu.1; exact hu.2
    have hne : j - 1 ≠ j + 1 := (by decide : ∀ k : Fin 5, k - 1 ≠ k + 1) j
    have hge : 2 ≤ (S' u).card := by
      calc 2 = ({j - 1, j + 1} : Finset (Fin 5)).card := (card_pair hne).symm
        _ ≤ (S' u).card := card_le_card hsub
    have hle := hS'_le2 u; omega
  have hB_disj {i j : Fin 5} (hij : i ≠ j) : Disjoint (B' i) (B' j) := by
    rw [Finset.disjoint_left]; intro u hui huj; rw [hB_mem] at hui huj
    have h3 : ∀ a b : Fin 5, a ≠ b →
        ∃ k : Fin 5, (k = a - 1 ∨ k = a + 1 ∨ k = b - 1 ∨ k = b + 1) ∧
          (k + 1 = a - 1 ∨ k + 1 = a + 1 ∨ k + 1 = b - 1 ∨ k + 1 = b + 1) := by decide
    obtain ⟨k, hk1, hk2⟩ := h3 i j hij
    have hm : ∀ r : Fin 5, (r = i - 1 ∨ r = i + 1 ∨ r = j - 1 ∨ r = j + 1) → r ∈ S' u := by
      intro r hr; simp only [S', mem_filter, mem_univ, true_and]
      rcases hr with rfl | rfl | rfl | rfl; exact hui.1; exact hui.2; exact huj.1; exact huj.2
    exact hS'_no_adj u k ⟨hm k hk1, hm (k + 1) hk2⟩
  have hBD_disj (j : Fin 5) : Disjoint (B' j) D' := by
    rw [Finset.disjoint_left]; intro u hu huD
    have h2 := hB_card2 j hu; have h1 := (mem_filter.1 huD).2; omega
  have hmem_B_or_D (u : Fin 24) : (∃ j : Fin 5, u ∈ B' j) ∨ u ∈ D' := by
    by_cases h1 : (S' u).card ≤ 1
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, h1⟩)
    · left
      have h2 : (S' u).card = 2 := by have := hS'_le2 u; omega
      obtain ⟨j, hj⟩ := hS'_eq2 u h2
      exact ⟨j, (hB_mem j u).2 ⟨(mem_filter.1 ((hj _).2 (Or.inl rfl))).2,
        (mem_filter.1 ((hj _).2 (Or.inr rfl))).2⟩⟩
  have hcyc_in_B (j : Fin 5) : cyc' j ∈ B' j := by
    rw [hB_mem]; refine ⟨?_, hce' j⟩
    have h := hce' (j - 1); rw [sub_add_cancel] at h; exact h.symm
  have hB_adj {i j : Fin 5} {u w : Fin 24} (hu : u ∈ B' i) (hw : w ∈ B' j) (hadj : H.Adj u w) :
      j = i + 1 ∨ i = j + 1 := by
    rw [hB_mem] at hu hw; by_contra hnot
    have hcommon : ∀ a b : Fin 5, ¬ (b = a + 1 ∨ a = b + 1) →
        ∃ k : Fin 5, (k = a - 1 ∨ k = a + 1) ∧ (k = b - 1 ∨ k = b + 1) := by decide
    obtain ⟨k, hka, hkb⟩ := hcommon i j hnot
    have huk : H.Adj u (cyc' k) := by rcases hka with rfl | rfl; exact hu.1; exact hu.2
    have hwk : H.Adj w (cyc' k) := by rcases hkb with rfl | rfl; exact hw.1; exact hw.2
    exact tf24 tri hadj huk hwk
  -- Case |D'| <= 1 -> contradicts hnoC5
  by_cases hD1 : D'.card ≤ 1
  · have hy : ∃ y : Fin 24, ∀ u : Fin 24, u ≠ y → u ∉ D' := by
      by_cases h0 : D'.card = 0
      · refine ⟨0, fun u _ hu => ?_⟩; rw [card_eq_zero.1 h0] at hu; simp at hu
      · obtain ⟨y, hy⟩ := card_eq_one.1 (by omega : D'.card = 1)
        exact ⟨y, fun u huy hu => huy (by rw [hy, mem_singleton] at hu; exact hu)⟩
    obtain ⟨y, hy⟩ := hy
    apply hnoC5 y
    let g (u : Fin 24) : Fin 5 :=
      if u ∈ B' 0 then 0 else if u ∈ B' 1 then 1 else if u ∈ B' 2 then 2 else if u ∈ B' 3 then 3 else 4
    have hgB : ∀ j : Fin 5, ∀ u ∈ B' j, g u = j := by
      intro j u hu
      have hne : ∀ a b : Fin 5, a ≠ b → u ∈ B' a → u ∉ B' b := fun a b hab ha hb =>
        Finset.disjoint_left.1 (hB_disj hab) ha hb
      fin_cases j
      · change u ∈ B' 0 at hu; simp [g, hu]
      · change u ∈ B' 1 at hu; simp [g, hu, hne 1 0 (by decide) hu]
      · change u ∈ B' 2 at hu; simp [g, hu, hne 2 0 (by decide) hu, hne 2 1 (by decide) hu]
      · change u ∈ B' 3 at hu; simp [g, hu, hne 3 0 (by decide) hu, hne 3 1 (by decide) hu, hne 3 2 (by decide) hu]
      · change u ∈ B' 4 at hu; simp [g, hne 4 0 (by decide) hu, hne 4 1 (by decide) hu, hne 4 2 (by decide) hu, hne 4 3 (by decide) hu]
    refine ⟨g, fun u v huy hvy huv => ?_⟩
    obtain ⟨i, hi⟩ := (hmem_B_or_D u).resolve_right (hy u huy)
    obtain ⟨j, hj⟩ := (hmem_B_or_D v).resolve_right (hy v hvy)
    rw [hgB i u hi, hgB j v hj]
    rcases hB_adj hi hj huv with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  -- Now |D'| = 2
  have hD2 : D'.card = 2 := by omega
  obtain ⟨x, y, hxy_ne, hD_eq⟩ := card_eq_two.1 hD2
  have hxD : x ∈ D' := by rw [hD_eq]; simp
  have hyD : y ∈ D' := by rw [hD_eq]; simp
  have hpart_card : (B' 0).card + (B' 1).card + (B' 2).card + (B' 3).card + (B' 4).card = 22 := by
    have hunion : (univ : Finset (Fin 5)).biUnion B' ∪ D' = univ := by
      ext u; simp only [mem_union, mem_biUnion, mem_univ, true_and, iff_true]; exact hmem_B_or_D u
    have hdis1 : Disjoint ((univ : Finset (Fin 5)).biUnion B') D' := by
      rw [Finset.disjoint_biUnion_left]; intro j _; exact hBD_disj j
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdis1, card_biUnion (fun i _ j _ hij => hB_disj hij),
      card_univ, Fintype.card_fin, Fin.sum_univ_five] at hcard; omega
  let ePair (j : Fin 5) : ℕ := ∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if H.Adj u v then 1 else 0
  let cx (j : Fin 5) : ℕ := (B' j ∩ H.neighborFinset x).card
  let cy (j : Fin 5) : ℕ := (B' j ∩ H.neighborFinset y).card
  let eD : ℕ := if H.Adj x y then 1 else 0
  have hdeg_split : ∀ z ∈ D', H.degree z =
      (B' 0 ∩ H.neighborFinset z).card + (B' 1 ∩ H.neighborFinset z).card +
      (B' 2 ∩ H.neighborFinset z).card + (B' 3 ∩ H.neighborFinset z).card +
      (B' 4 ∩ H.neighborFinset z).card + (D' ∩ H.neighborFinset z).card := by
    intro z _
    let Nz := H.neighborFinset z
    have hunion : Nz = ((univ : Finset (Fin 5)).biUnion (fun k => B' k ∩ Nz)) ∪ (D' ∩ Nz) := by
      ext w; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun hw => by rcases hmem_B_or_D w with ⟨k, hk⟩ | hwD; exact Or.inl ⟨k, hk, hw⟩; exact Or.inr ⟨hwD, hw⟩,
        fun h => by rcases h with ⟨_, _, hw⟩ | ⟨_, hw⟩ <;> exact hw⟩
    have hdisB : ∀ a ∈ (univ : Finset (Fin 5)), ∀ b ∈ (univ : Finset (Fin 5)), a ≠ b →
        Disjoint (B' a ∩ Nz) (B' b ∩ Nz) := fun a _ b _ hab =>
      (hB_disj hab).mono inter_subset_left inter_subset_left
    have hdisD : Disjoint ((univ : Finset (Fin 5)).biUnion (fun k => B' k ∩ Nz)) (D' ∩ Nz) := by
      rw [Finset.disjoint_biUnion_left]; intro k _; exact (hBD_disj k).mono inter_subset_left inter_subset_left
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisD, card_biUnion hdisB, Fin.sum_univ_five] at hcard
    rw [← H.card_neighborFinset_eq_degree]; exact hcard
  have hDx_inter : (D' ∩ H.neighborFinset x).card = eD := by
    rw [hD_eq]; dsimp only [eD]
    by_cases hxy : H.Adj x y
    · have : ({x, y} ∩ H.neighborFinset x) = {y} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton, mem_neighborFinset]
        exact ⟨by rintro ⟨rfl | rfl, hz⟩; exact absurd hz (H.loopless.irrefl _); rfl,
          by rintro rfl; exact ⟨Or.inr rfl, hxy⟩⟩
      rw [this, if_pos hxy]; simp
    · have : ({x, y} ∩ H.neighborFinset x) = ∅ := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton, mem_neighborFinset, notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hz⟩; exact H.loopless.irrefl _ hz; exact hxy hz
      rw [this, if_neg hxy]; simp
  have hDy_inter : (D' ∩ H.neighborFinset y).card = eD := by
    rw [hD_eq]; dsimp only [eD]
    by_cases hxy : H.Adj x y
    · have : ({x, y} ∩ H.neighborFinset y) = {x} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton, mem_neighborFinset]
        exact ⟨by rintro ⟨rfl | rfl, hz⟩; rfl; exact absurd hz (H.loopless.irrefl _),
          by rintro rfl; exact ⟨Or.inl rfl, hxy.symm⟩⟩
      rw [this, if_pos hxy]; simp
    · have : ({x, y} ∩ H.neighborFinset y) = ∅ := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton, mem_neighborFinset, notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hz⟩; exact hxy hz.symm; exact H.loopless.irrefl _ hz
      rw [this, if_neg hxy]; simp
  have hdeg_x : H.degree x = cx 0 + cx 1 + cx 2 + cx 3 + cx 4 + eD := by
    have := hdeg_split x hxD; rwa [hDx_inter] at this
  have hdeg_y : H.degree y = cy 0 + cy 1 + cy 2 + cy 3 + cy 4 + eD := by
    have := hdeg_split y hyD; rwa [hDy_inter] at this
  have hcut_k := fun k bx by_ => d2_cut_k hbad B' D' x y hxy_ne hD_eq hB_disj hBD_disj hmem_B_or_D hB_adj k bx by_
  have hb_prod_ge12 : ∀ j : Fin 5, 12 ≤ (B' j).card * (B' (j + 1)).card := by
    intro j; by_contra hle11
    have h1 := hcut_k (j + 2) true true; have h2 := hcut_k (j + 2) true false
    have h3 := hcut_k (j + 2) false true; have h4 := hcut_k (j + 2) false false
    have he_le : ePair (j + 2 + 3) ≤ (B' j).card * (B' (j + 1)).card := by
      have hjeq : j + 2 + 3 = j := (by decide : ∀ a : Fin 5, a + 2 + 3 = a) j
      rw [hjeq]; dsimp only [ePair]
      calc (∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if H.Adj u v then (1 : ℕ) else 0)
          ≤ ∑ _u ∈ B' j, ∑ _v ∈ B' (j + 1), (1 : ℕ) :=
            sum_le_sum fun u _ => sum_le_sum fun v _ => by split_ifs <;> omega
        _ = (B' j).card * (B' (j + 1)).card := by simp
    have hdx := h10 x; have hdy := h10 y
    have hax_le : cx (j + 2) + cx (j + 2 + 2) ≤ cx 0 + cx 1 + cx 2 + cx 3 + cx 4 := by
      have := fin5_sum_shift cx (j + 2); omega
    have hay_le : cy (j + 2) + cy (j + 2 + 2) ≤ cy 0 + cy 1 + cy 2 + cy 3 + cy 4 := by
      have := fin5_sum_shift cy (j + 2); omega
    dsimp only [ePair, cx, cy, eD] at *
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at h1 h2 h3 h4
    omega
  have hadj_D : ∀ z ∈ D', ∃ i : Fin 5, 1 ≤ (B' i ∩ H.neighborFinset z).card ∧
      1 ≤ (B' (i + 1) ∩ H.neighborFinset z).card := by
    intro z hz; by_contra hno; push Not at hno
    let q (i : Fin 5) : Bool := decide (1 ≤ (B' i ∩ H.neighborFinset z).card)
    have hq_no : ∀ i : Fin 5, ¬ (q i = true ∧ q (i + 1) = true) := fun i ⟨h1, h2⟩ => by
      have hlt := hno i (of_decide_eq_true h1); have h2' := of_decide_eq_true h2; omega
    obtain ⟨a, ha⟩ := fin5_no_adj_pair q hq_no
    let w := if z = x then y else x
    have hnotD : ∀ u : Fin 24, u ≠ w → u ≠ z → u ∉ D' := by
      intro u huw huz huD
      rw [hD_eq, mem_insert, mem_singleton] at hz huD; dsimp only [w] at huw
      rcases hz with rfl | rfl <;> rcases huD with rfl | rfl <;> simp_all
    apply hnoC5 w
    let g (u : Fin 24) : Fin 5 :=
      if u = z then a
      else if u ∈ B' 0 then 0 else if u ∈ B' 1 then 1 else if u ∈ B' 2 then 2 else if u ∈ B' 3 then 3 else 4
    have hgB : ∀ j : Fin 5, ∀ u ∈ B' j, g u = j := by
      intro j u hu
      have huz : u ≠ z := fun h => Finset.disjoint_left.1 (hBD_disj j) hu (h ▸ hz)
      have hne : ∀ r s : Fin 5, r ≠ s → u ∈ B' r → u ∉ B' s := fun r s hrs hr hs =>
        Finset.disjoint_left.1 (hB_disj hrs) hr hs
      fin_cases j
      · change u ∈ B' 0 at hu; simp [g, huz, hu]
      · change u ∈ B' 1 at hu; simp [g, huz, hu, hne 1 0 (by decide) hu]
      · change u ∈ B' 2 at hu; simp [g, huz, hu, hne 2 0 (by decide) hu, hne 2 1 (by decide) hu]
      · change u ∈ B' 3 at hu; simp [g, huz, hu, hne 3 0 (by decide) hu, hne 3 1 (by decide) hu, hne 3 2 (by decide) hu]
      · change u ∈ B' 4 at hu; simp [g, huz, hne 4 0 (by decide) hu, hne 4 1 (by decide) hu, hne 4 2 (by decide) hu, hne 4 3 (by decide) hu]
    have hgz : g z = a := by simp [g]
    refine ⟨g, fun u v huw hvw huv => ?_⟩
    by_cases huz : u = z
    · subst u
      have hvz : v ≠ z := (H.ne_of_adj huv).symm
      obtain ⟨j, hj⟩ := (hmem_B_or_D v).resolve_right (hnotD v hvw hvz)
      rw [hgz, hgB j v hj]
      have hpos : 1 ≤ (B' j ∩ H.neighborFinset z).card :=
        card_pos.2 ⟨v, mem_inter.2 ⟨hj, (mem_neighborFinset _ _ _).2 huv⟩⟩
      rcases ha j (decide_eq_true hpos) with rfl | rfl
      · exact Or.inr (sub_add_cancel a 1)
      · exact Or.inl rfl
    · by_cases hvz : v = z
      · subst v
        obtain ⟨j, hj⟩ := (hmem_B_or_D u).resolve_right (hnotD u huw huz)
        rw [hgz, hgB j u hj]
        have hpos : 1 ≤ (B' j ∩ H.neighborFinset z).card :=
          card_pos.2 ⟨u, mem_inter.2 ⟨hj, (mem_neighborFinset _ _ _).2 huv.symm⟩⟩
        rcases ha j (decide_eq_true hpos) with rfl | rfl
        · exact Or.inl (sub_add_cancel a 1)
        · exact Or.inr rfl
      · obtain ⟨i, hi⟩ := (hmem_B_or_D u).resolve_right (hnotD u huw huz)
        obtain ⟨j, hj⟩ := (hmem_B_or_D v).resolve_right (hnotD v hvw hvz)
        rw [hgB i u hi, hgB j v hj]
        rcases hB_adj hi hj huv with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  have hforces : ∀ z ∈ D', ∀ i : Fin 5,
      1 ≤ (B' i ∩ H.neighborFinset z).card → 1 ≤ (B' (i + 1) ∩ H.neighborFinset z).card →
      (H.degree z - 8) + ((B' (i + 3)).card - (B' (i + 3) ∩ H.neighborFinset z).card) +
        (D' ∩ H.neighborFinset z).card ≤ 2 := by
    intro z hz i h0 h1
    obtain ⟨w0, hw0⟩ := card_pos.1 h0; obtain ⟨w1, hw1⟩ := card_pos.1 h1
    rw [mem_inter, mem_neighborFinset] at hw0 hw1
    let Nz := H.neighborFinset z
    have hsub_w0 : H.neighborFinset w0 ⊆ (B' (i + 4) \ Nz) ∪ (B' (i + 1) \ Nz) ∪ (D' \ Nz) := by
      intro q hq; rw [mem_neighborFinset] at hq
      have hqNz : q ∉ Nz := fun h => tf24 tri hw0.2 ((mem_neighborFinset _ _ _).1 h) hq
      rcases hmem_B_or_D q with ⟨k, hk⟩ | hqD
      · have hsh : ∀ a b : Fin 5, (b = a + 1 ∨ a = b + 1) → b = a + 4 ∨ b = a + 1 := by decide
        rcases hsh i k (hB_adj hw0.1 hk hq) with rfl | rfl
        · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_sdiff.2 ⟨hk, hqNz⟩))))
        · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_sdiff.2 ⟨hk, hqNz⟩))))
      · exact mem_union.2 (Or.inr (mem_sdiff.2 ⟨hqD, hqNz⟩))
    have hsub_w1 : H.neighborFinset w1 ⊆ (B' i \ Nz) ∪ (B' (i + 2) \ Nz) ∪ (D' \ Nz) := by
      intro q hq; rw [mem_neighborFinset] at hq
      have hqNz : q ∉ Nz := fun h => tf24 tri hw1.2 ((mem_neighborFinset _ _ _).1 h) hq
      rcases hmem_B_or_D q with ⟨k, hk⟩ | hqD
      · have hsh : ∀ a b : Fin 5, (b = a + 1 + 1 ∨ a + 1 = b + 1) → b = a ∨ b = a + 2 := by decide
        rcases hsh i k (hB_adj hw1.1 hk hq) with rfl | rfl
        · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_sdiff.2 ⟨hk, hqNz⟩))))
        · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_sdiff.2 ⟨hk, hqNz⟩))))
      · exact mem_union.2 (Or.inr (mem_sdiff.2 ⟨hqD, hqNz⟩))
    have hcard_w0 : H.degree w0 ≤ (B' (i + 4) \ Nz).card + (B' (i + 1) \ Nz).card + (D' \ Nz).card := by
      rw [← H.card_neighborFinset_eq_degree]
      calc (H.neighborFinset w0).card ≤ _ := card_le_card hsub_w0
        _ = _ := by
          rw [card_union_of_disjoint (Finset.disjoint_union_left.2
                ⟨(hBD_disj _).mono sdiff_subset sdiff_subset, (hBD_disj _).mono sdiff_subset sdiff_subset⟩),
              card_union_of_disjoint ((hB_disj (fin5_ne_shift 4 1 i (by decide))).mono sdiff_subset sdiff_subset)]
    have hcard_w1 : H.degree w1 ≤ (B' i \ Nz).card + (B' (i + 2) \ Nz).card + (D' \ Nz).card := by
      rw [← H.card_neighborFinset_eq_degree]
      calc (H.neighborFinset w1).card ≤ _ := card_le_card hsub_w1
        _ = _ := by
          rw [card_union_of_disjoint (Finset.disjoint_union_left.2
                ⟨(hBD_disj _).mono sdiff_subset sdiff_subset, (hBD_disj _).mono sdiff_subset sdiff_subset⟩),
              card_union_of_disjoint ((hB_disj (fin5_ne_add 2 i (by decide))).mono sdiff_subset sdiff_subset)]
    have hdz := hdeg_split z hz
    have hsh_deg := fin5_sum_shift (fun k => (B' k ∩ Nz).card) i
    have hsh_B := fin5_sum_shift (fun k => (B' k).card) i
    have hs0 := card_sdiff_add_card_inter (B' i) Nz
    have hs1 := card_sdiff_add_card_inter (B' (i + 1)) Nz
    have hs2 := card_sdiff_add_card_inter (B' (i + 2)) Nz
    have hs3 := card_sdiff_add_card_inter (B' (i + 3)) Nz
    have hs4 := card_sdiff_add_card_inter (B' (i + 4)) Nz
    have hsD := card_sdiff_add_card_inter D' Nz
    have hdw0 := h8 w0; have hdw1 := h8 w1; have hdz8 := h8 z
    dsimp only [Nz] at *
    omega
  have heq_cnt_le1 : ∀ z ∈ D',
      (if (B' 0 ∩ H.neighborFinset z).card = (B' 0).card then 1 else 0) +
      (if (B' 1 ∩ H.neighborFinset z).card = (B' 1).card then 1 else 0) +
      (if (B' 2 ∩ H.neighborFinset z).card = (B' 2).card then 1 else 0) +
      (if (B' 3 ∩ H.neighborFinset z).card = (B' 3).card then 1 else 0) +
      (if (B' 4 ∩ H.neighborFinset z).card = (B' 4).card then 1 else 0) ≤ 1 := by
    intro z hz
    have hsub : univ.filter (fun i : Fin 5 => (B' i ∩ H.neighborFinset z).card = (B' i).card) ⊆ S' z := by
      intro i hi
      have heq := Finset.eq_of_subset_of_card_le inter_subset_left
        (by have := (mem_filter.1 hi).2; omega : (B' i).card ≤ (B' i ∩ H.neighborFinset z).card)
      have hc_in : cyc' i ∈ B' i ∩ H.neighborFinset z := heq.symm ▸ hcyc_in_B i
      exact mem_filter.2 ⟨mem_univ _, (mem_neighborFinset _ _ _).1 (mem_inter.1 hc_in).2⟩
    have hle := (card_le_card hsub).trans (mem_filter.1 hz).2
    rw [card_filter, Fin.sum_univ_five] at hle; exact hle
  have hePair_ub_z : ∀ z ∈ D', ∀ j : Fin 5,
      ePair j + (B' j ∩ H.neighborFinset z).card * (B' (j + 1) ∩ H.neighborFinset z).card ≤
      (B' j).card * (B' (j + 1)).card := by
    intro z _ j
    let A1 := B' j ∩ H.neighborFinset z; let A2 := B' (j + 1) ∩ H.neighborFinset z
    have hno : ∀ u ∈ A1, ∀ v ∈ A2, ¬ H.Adj u v := fun u hu v hv huv =>
      tf24 tri ((mem_neighborFinset _ _ _).1 (mem_inter.1 hu).2)
        ((mem_neighborFinset _ _ _).1 (mem_inter.1 hv).2) huv
    have htot : ePair j + (∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if u ∈ A1 ∧ v ∈ A2 then (1 : ℕ) else 0) ≤
        ∑ _u ∈ B' j, ∑ _v ∈ B' (j + 1), (1 : ℕ) := by
      dsimp only [ePair]; rw [← sum_add_distrib]
      apply sum_le_sum; intro u _; rw [← sum_add_distrib]
      apply sum_le_sum; intro v _
      split_ifs with h1 h2 h3
      · exact absurd h1 (hno u h2.1 v h2.2)
      · omega
      · omega
      · omega
    have hA : (∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if u ∈ A1 ∧ v ∈ A2 then (1 : ℕ) else 0) = A1.card * A2.card := by
      have h1 : ∀ u ∈ B' j, (∑ v ∈ B' (j + 1), if u ∈ A1 ∧ v ∈ A2 then (1 : ℕ) else 0) =
          if u ∈ A1 then A2.card else 0 := by
        intro u _; by_cases hu : u ∈ A1
        · simp only [hu, true_and, ↓reduceIte]; rw [← card_filter]; congr 1; ext v; simp [A2]
        · simp [hu]
      rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]; congr 2; ext u; simp [A1]
    have hB : (∑ _u ∈ B' j, ∑ _v ∈ B' (j + 1), (1 : ℕ)) = (B' j).card * (B' (j + 1)).card := by simp [smul_eq_mul]
    rw [hA, hB] at htot; exact htot
  have hdisj_xy : eD = 1 → ∀ j : Fin 5, cx j + cy j ≤ (B' j).card := by
    intro he1 j
    have hxy : H.Adj x y := by by_contra h; simp [eD, h] at he1
    have hdis : Disjoint (B' j ∩ H.neighborFinset x) (B' j ∩ H.neighborFinset y) := by
      rw [Finset.disjoint_left]; intro w hwx hwy
      exact tf24 tri hxy ((mem_neighborFinset _ _ _).1 (mem_inter.1 hwx).2)
        ((mem_neighborFinset _ _ _).1 (mem_inter.1 hwy).2)
    calc cx j + cy j = ((B' j ∩ H.neighborFinset x) ∪ (B' j ∩ H.neighborFinset y)).card :=
          (card_union_of_disjoint hdis).symm
      _ ≤ (B' j).card := card_le_card (union_subset inter_subset_left inter_subset_left)
  have hePair_ub_xy : eD = 1 → ∀ j : Fin 5,
      ePair j + cx j * cx (j + 1) + cy j * cy (j + 1) ≤ (B' j).card * (B' (j + 1)).card := by
    intro he1 j
    have hxy : H.Adj x y := by by_contra h; simp [eD, h] at he1
    let X1 := B' j ∩ H.neighborFinset x; let X2 := B' (j + 1) ∩ H.neighborFinset x
    let Y1 := B' j ∩ H.neighborFinset y; let Y2 := B' (j + 1) ∩ H.neighborFinset y
    have hdis1 : Disjoint X1 Y1 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact tf24 tri hxy ((mem_neighborFinset _ _ _).1 (mem_inter.1 h1).2) ((mem_neighborFinset _ _ _).1 (mem_inter.1 h2).2)
    have hnoX : ∀ u ∈ X1, ∀ v ∈ X2, ¬ H.Adj u v := fun u hu v hv huv =>
      tf24 tri ((mem_neighborFinset _ _ _).1 (mem_inter.1 hu).2) ((mem_neighborFinset _ _ _).1 (mem_inter.1 hv).2) huv
    have hnoY : ∀ u ∈ Y1, ∀ v ∈ Y2, ¬ H.Adj u v := fun u hu v hv huv =>
      tf24 tri ((mem_neighborFinset _ _ _).1 (mem_inter.1 hu).2) ((mem_neighborFinset _ _ _).1 (mem_inter.1 hv).2) huv
    have htot : ePair j +
        (∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if u ∈ X1 ∧ v ∈ X2 then (1 : ℕ) else 0) +
        (∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if u ∈ Y1 ∧ v ∈ Y2 then (1 : ℕ) else 0) ≤
        ∑ _u ∈ B' j, ∑ _v ∈ B' (j + 1), (1 : ℕ) := by
      dsimp only [ePair]; rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum; intro u _; rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum; intro v _
      by_cases h1 : H.Adj u v <;> by_cases h2 : u ∈ X1 ∧ v ∈ X2 <;> by_cases h3 : u ∈ Y1 ∧ v ∈ Y2
      · exact absurd h1 (hnoX u h2.1 v h2.2)
      · exact absurd h1 (hnoX u h2.1 v h2.2)
      · exact absurd h1 (hnoY u h3.1 v h3.2)
      · simp [h1, h2, h3]
      · exact absurd h3.1 (Finset.disjoint_left.1 hdis1 h2.1)
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    have hX : (∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if u ∈ X1 ∧ v ∈ X2 then (1 : ℕ) else 0) = cx j * cx (j + 1) := by
      have h1 : ∀ u ∈ B' j, (∑ v ∈ B' (j + 1), if u ∈ X1 ∧ v ∈ X2 then (1 : ℕ) else 0) =
          if u ∈ X1 then X2.card else 0 := by
        intro u _; by_cases hu : u ∈ X1
        · simp only [hu, true_and, ↓reduceIte]; rw [← card_filter]; congr 1; ext v; simp [X2]
        · simp [hu]
      rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]; congr 2; ext u; simp [X1]
    have hY : (∑ u ∈ B' j, ∑ v ∈ B' (j + 1), if u ∈ Y1 ∧ v ∈ Y2 then (1 : ℕ) else 0) = cy j * cy (j + 1) := by
      have h1 : ∀ u ∈ B' j, (∑ v ∈ B' (j + 1), if u ∈ Y1 ∧ v ∈ Y2 then (1 : ℕ) else 0) =
          if u ∈ Y1 then Y2.card else 0 := by
        intro u _; by_cases hu : u ∈ Y1
        · simp only [hu, true_and, ↓reduceIte]; rw [← card_filter]; congr 1; ext v; simp [Y2]
        · simp [hu]
      rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]; congr 2; ext u; simp [Y1]
    have hB : (∑ _u ∈ B' j, ∑ _v ∈ B' (j + 1), (1 : ℕ)) = (B' j).card * (B' (j + 1)).card := by simp [smul_eq_mul]
    rw [hX, hY, hB] at htot; exact htot
  have heSum_le := d2_edge_sum_le h112 B' D' x y hxy_ne hD_eq hB_disj hBD_disj hmem_B_or_D hB_adj hdeg_x hdeg_y
  -- Invoke hcheckB
  have hchk := hcheckB hD2 (hb_prod_ge12 0) (hb_prod_ge12 1) (hb_prod_ge12 2) (hb_prod_ge12 3) (hb_prod_ge12 4)
  have heD_cases : eD = 0 ∨ eD = 1 := by dsimp only [eD]; split_ifs <;> simp
  have hchk_eD : ∀ p ∈ d2ValidC (B' 0).card (B' 1).card (B' 2).card (B' 3).card (B' 4).card eD,
      ∀ q ∈ d2ValidC (B' 0).card (B' 1).card (B' 2).card (B' 3).card (B' 4).card eD,
      d2PairKilled (B' 0).card (B' 1).card (B' 2).card (B' 3).card (B' 4).card eD p q = true := by
    rcases heD_cases with he0 | he1
    · rw [he0]; have h := hchk.1; unfold d2CheckOneB at h; simp only [List.all_eq_true] at h; exact h
    · rw [he1]; have h := hchk.2; unfold d2CheckOneB at h; simp only [List.all_eq_true] at h; exact h
  have hmem_valid : ∀ z ∈ D',
      let c (i : Fin 5) := (B' i ∩ H.neighborFinset z).card
      (c 0, c 1, c 2, c 3, c 4) ∈ d2ValidC (B' 0).card (B' 1).card (B' 2).card (B' 3).card (B' 4).card eD := by
    intro z hz c
    have hdz_inter : (D' ∩ H.neighborFinset z).card = eD := by
      rw [hD_eq, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hDx_inter; exact hDy_inter
    have hdz_eq : H.degree z = c 0 + c 1 + c 2 + c 3 + c 4 + eD := by
      have := hdeg_split z hz; rwa [hdz_inter] at this
    have hc_le : ∀ i : Fin 5, c i ≤ (B' i).card := fun i => card_le_card inter_subset_left
    have hs_b : 8 - eD ≤ c 0 + c 1 + c 2 + c 3 + c 4 ∧ c 0 + c 1 + c 2 + c 3 + c 4 ≤ 10 - eD := by
      have := h8 z; have := h10 z; omega
    obtain ⟨i_adj, hi0, hi1⟩ := hadj_D z hz
    have hhasAdj : (decide (c 0 ≥ 1) && decide (c 1 ≥ 1) || decide (c 1 ≥ 1) && decide (c 2 ≥ 1) ||
        decide (c 2 ≥ 1) && decide (c 3 ≥ 1) || decide (c 3 ≥ 1) && decide (c 4 ≥ 1) ||
        decide (c 4 ≥ 1) && decide (c 0 ≥ 1)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      fin_cases i_adj
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hi0, hi1⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hi0, hi1⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hi0, hi1⟩))
      · exact Or.inl (Or.inr ⟨hi0, hi1⟩)
      · exact Or.inr ⟨hi0, hi1⟩
    have hokF : ((!(decide (c 0 ≥ 1) && decide (c 1 ≥ 1)) || decide (c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 3).card - c 3) + eD ≤ 2)) &&
        (!(decide (c 1 ≥ 1) && decide (c 2 ≥ 1)) || decide (c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 4).card - c 4) + eD ≤ 2)) &&
        (!(decide (c 2 ≥ 1) && decide (c 3 ≥ 1)) || decide (c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 0).card - c 0) + eD ≤ 2)) &&
        (!(decide (c 3 ≥ 1) && decide (c 4 ≥ 1)) || decide (c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 1).card - c 1) + eD ≤ 2)) &&
        (!(decide (c 4 ≥ 1) && decide (c 0 ≥ 1)) || decide (c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 2).card - c 2) + eD ≤ 2))) = true := by
      have hf0 : 1 ≤ c 0 → 1 ≤ c 1 → c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 3).card - c 3) + eD ≤ 2 := by
        intro a b; have := hforces z hz 0 a b; rw [hdz_eq, hdz_inter] at this; exact this
      have hf1 : 1 ≤ c 1 → 1 ≤ c 2 → c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 4).card - c 4) + eD ≤ 2 := by
        intro a b; have := hforces z hz 1 a b; rw [hdz_eq, hdz_inter] at this; exact this
      have hf2 : 1 ≤ c 2 → 1 ≤ c 3 → c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 0).card - c 0) + eD ≤ 2 := by
        intro a b; have := hforces z hz 2 a b; rw [hdz_eq, hdz_inter] at this; exact this
      have hf3 : 1 ≤ c 3 → 1 ≤ c 4 → c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 1).card - c 1) + eD ≤ 2 := by
        intro a b; have := hforces z hz 3 a b; rw [hdz_eq, hdz_inter] at this; exact this
      have hf4 : 1 ≤ c 4 → 1 ≤ c 0 → c 0 + c 1 + c 2 + c 3 + c 4 + eD - 8 + ((B' 2).card - c 2) + eD ≤ 2 := by
        intro a b; have := hforces z hz 4 a b; rw [hdz_eq, hdz_inter] at this; exact this
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · by_cases h : c 0 ≥ 1 ∧ c 1 ≥ 1; exact Or.inr (hf0 h.1 h.2); exact Or.inl (by omega)
      · by_cases h : c 1 ≥ 1 ∧ c 2 ≥ 1; exact Or.inr (hf1 h.1 h.2); exact Or.inl (by omega)
      · by_cases h : c 2 ≥ 1 ∧ c 3 ≥ 1; exact Or.inr (hf2 h.1 h.2); exact Or.inl (by omega)
      · by_cases h : c 3 ≥ 1 ∧ c 4 ≥ 1; exact Or.inr (hf3 h.1 h.2); exact Or.inl (by omega)
      · by_cases h : c 4 ≥ 1 ∧ c 0 ≥ 1; exact Or.inr (hf4 h.1 h.2); exact Or.inl (by omega)
    have heq1 := heq_cnt_le1 z hz
    have hnot_kill1 : ∀ k : Fin 5,
        22 ≤ (B' (k + 3)).card * (B' (k + 4)).card - c (k + 3) * c (k + 4) +
          min (c k + c (k + 2)) ((c 0 + c 1 + c 2 + c 3 + c 4) - (c k + c (k + 2))) + 5 := by
      intro k
      have hub := hePair_ub_z z hz (k + 3)
      have h4eq : k + 3 + 1 = k + 4 := (by decide : ∀ a : Fin 5, a + 3 + 1 = a + 4) k
      rw [h4eq] at hub
      have h1 := hcut_k k true true; have h2 := hcut_k k true false
      have h3 := hcut_k k false true; have h4 := hcut_k k false false
      have hdx := h10 x; have hdy := h10 y
      have hax_le : cx k + cx (k + 2) ≤ cx 0 + cx 1 + cx 2 + cx 3 + cx 4 := by
        have := fin5_sum_shift cx k; omega
      have hay_le : cy k + cy (k + 2) ≤ cy 0 + cy 1 + cy 2 + cy 3 + cy 4 := by
        have := fin5_sum_shift cy k; omega
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at h1 h2 h3 h4
      rw [hD_eq, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · dsimp only [c, cx, cy, ePair, eD] at hub h1 h2 h3 h4 hax_le hay_le hdeg_x hdeg_y ⊢
        omega
      · dsimp only [c, cx, cy, ePair, eD] at hub h1 h2 h3 h4 hax_le hay_le hdeg_x hdeg_y ⊢
        omega
    unfold d2ValidC d2ValidC1
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, List.mem_eraseDups,
      List.mem_cons, List.not_mem_nil, or_false]
    set s := c 0 + c 1 + c 2 + c 3 + c 4
    refine ⟨s, by omega, c 0, by have := hc_le 0; omega, c 1, by have := hc_le 1; omega,
      c 2, by have := hc_le 2; omega, c 3, by have := hc_le 3; omega, ?_⟩
    have hc4_eq : s - (c 0 + c 1 + c 2 + c 3) = c 4 := by omega
    rw [hc4_eq]
    have hnot_gt : ¬ (c 4 > (B' 4).card) := by have := hc_le 4; omega
    have h2' : decide ((if (c 0 == (B' 0).card) = true then 1 else 0) +
        (if (c 1 == (B' 1).card) = true then 1 else 0) +
        (if (c 2 == (B' 2).card) = true then 1 else 0) +
        (if (c 3 == (B' 3).card) = true then 1 else 0) +
        (if (c 4 == (B' 4).card) = true then 1 else 0) ≤ 1) = true := by
      simp only [beq_iff_eq, decide_eq_true_eq]; exact heq1
    have hnk0 : 22 ≤ (B' 3).card * (B' 4).card - c 3 * c 4 + min (c 0 + c 2) (s - (c 0 + c 2)) + 5 := hnot_kill1 0
    have hnk1 : 22 ≤ (B' 4).card * (B' 0).card - c 4 * c 0 + min (c 1 + c 3) (s - (c 1 + c 3)) + 5 := hnot_kill1 1
    have hnk2 : 22 ≤ (B' 0).card * (B' 1).card - c 0 * c 1 + min (c 2 + c 4) (s - (c 2 + c 4)) + 5 := hnot_kill1 2
    have hnk3 : 22 ≤ (B' 1).card * (B' 2).card - c 1 * c 2 + min (c 3 + c 0) (s - (c 3 + c 0)) + 5 := hnot_kill1 3
    have hnk4 : 22 ≤ (B' 2).card * (B' 3).card - c 2 * c 3 + min (c 4 + c 1) (s - (c 4 + c 1)) + 5 := hnot_kill1 4
    have h3' : (decide ((B' 3).card * (B' 4).card - c 3 * c 4 + min (c 0 + c 2) (s - (c 0 + c 2)) + 5 ≤ 21) ||
        decide ((B' 4).card * (B' 0).card - c 4 * c 0 + min (c 1 + c 3) (s - (c 1 + c 3)) + 5 ≤ 21) ||
        decide ((B' 0).card * (B' 1).card - c 0 * c 1 + min (c 2 + c 4) (s - (c 2 + c 4)) + 5 ≤ 21) ||
        decide ((B' 1).card * (B' 2).card - c 1 * c 2 + min (c 3 + c 0) (s - (c 3 + c 0)) + 5 ≤ 21) ||
        decide ((B' 2).card * (B' 3).card - c 2 * c 3 + min (c 4 + c 1) (s - (c 4 + c 1)) + 5 ≤ 21)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    rw [if_neg hnot_gt, if_neg (by rw [hhasAdj, hokF, h2']; decide), if_neg (by rw [h3']; decide)]
  have hkill := hchk_eD (cx 0, cx 1, cx 2, cx 3, cx 4) (hmem_valid x hxD)
    (cy 0, cy 1, cy 2, cy 3, cy 4) (hmem_valid y hyD)
  unfold d2PairKilled at hkill; dsimp only at hkill
  have hnot_disj : (eD == 1 && (decide (cx 0 + cy 0 > (B' 0).card) || decide (cx 1 + cy 1 > (B' 1).card) ||
      decide (cx 2 + cy 2 > (B' 2).card) || decide (cx 3 + cy 3 > (B' 3).card) ||
      decide (cx 4 + cy 4 > (B' 4).card))) = false := by
    rcases heD_cases with he0 | he1
    · simp [he0]
    · simp only [he1, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      have h0 := hdisj_xy he1 0; have h1 := hdisj_xy he1 1; have h2 := hdisj_xy he1 2
      have h3 := hdisj_xy he1 3; have h4 := hdisj_xy he1 4
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  rw [if_neg (by rw [hnot_disj]; decide)] at hkill
  have hcost_ge : ∀ k : Fin 5,
      let sx := cx 0 + cx 1 + cx 2 + cx 3 + cx 4
      let sy := cy 0 + cy 1 + cy 2 + cy 3 + cy 4
      let ax := cx k + cx (k + 2)
      let ay := cy k + cy (k + 2)
      22 ≤ ePair (k + 3) +
        min (min (ax + ay + eD) (ax + (sy - ay)))
            (min ((sx - ax) + ay) ((sx - ax) + (sy - ay) + eD)) := by
    intro k
    have h1 := hcut_k k true true; have h2 := hcut_k k true false
    have h3 := hcut_k k false true; have h4 := hcut_k k false false
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at h1 h2 h3 h4
    dsimp only [ePair, cx, cy, eD] at h1 h2 h3 h4 ⊢; omega
  have hub_j : ∀ j : Fin 5,
      ePair j ≤ (B' j).card * (B' (j + 1)).card -
        (if eD == 1 then cx j * cx (j + 1) + cy j * cy (j + 1)
         else max (cx j * cx (j + 1)) (cy j * cy (j + 1))) := by
    intro j
    rcases heD_cases with he0 | he1
    · simp only [he0, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact ar_sub_max (hePair_ub_z x hxD j) (hePair_ub_z y hyD j)
    · simp only [he1, beq_self_eq_true, ↓reduceIte]
      exact ar_sub_add (hePair_ub_xy he1 j)
  set sx := cx 0 + cx 1 + cx 2 + cx 3 + cx 4
  set sy := cy 0 + cy 1 + cy 2 + cy 3 + cy 4
  have hc0 : 22 ≤ ePair 3 + min (min (cx 0 + cx 2 + (cy 0 + cy 2) + eD) (cx 0 + cx 2 + (sy - (cy 0 + cy 2))))
      (min (sx - (cx 0 + cx 2) + (cy 0 + cy 2)) (sx - (cx 0 + cx 2) + (sy - (cy 0 + cy 2)) + eD)) := hcost_ge 0
  have hc1 : 22 ≤ ePair 4 + min (min (cx 1 + cx 3 + (cy 1 + cy 3) + eD) (cx 1 + cx 3 + (sy - (cy 1 + cy 3))))
      (min (sx - (cx 1 + cx 3) + (cy 1 + cy 3)) (sx - (cx 1 + cx 3) + (sy - (cy 1 + cy 3)) + eD)) := hcost_ge 1
  have hc2 : 22 ≤ ePair 0 + min (min (cx 2 + cx 4 + (cy 2 + cy 4) + eD) (cx 2 + cx 4 + (sy - (cy 2 + cy 4))))
      (min (sx - (cx 2 + cx 4) + (cy 2 + cy 4)) (sx - (cx 2 + cx 4) + (sy - (cy 2 + cy 4)) + eD)) := hcost_ge 2
  have hc3 : 22 ≤ ePair 1 + min (min (cx 3 + cx 0 + (cy 3 + cy 0) + eD) (cx 3 + cx 0 + (sy - (cy 3 + cy 0))))
      (min (sx - (cx 3 + cx 0) + (cy 3 + cy 0)) (sx - (cx 3 + cx 0) + (sy - (cy 3 + cy 0)) + eD)) := hcost_ge 3
  have hc4 : 22 ≤ ePair 2 + min (min (cx 4 + cx 1 + (cy 4 + cy 1) + eD) (cx 4 + cx 1 + (sy - (cy 4 + cy 1))))
      (min (sx - (cx 4 + cx 1) + (cy 4 + cy 1)) (sx - (cx 4 + cx 1) + (sy - (cy 4 + cy 1)) + eD)) := hcost_ge 4
  have hu0 : ePair 0 ≤ (B' 0).card * (B' 1).card - (if eD == 1 then cx 0 * cx 1 + cy 0 * cy 1 else max (cx 0 * cx 1) (cy 0 * cy 1)) := hub_j 0
  have hu1 : ePair 1 ≤ (B' 1).card * (B' 2).card - (if eD == 1 then cx 1 * cx 2 + cy 1 * cy 2 else max (cx 1 * cx 2) (cy 1 * cy 2)) := hub_j 1
  have hu2 : ePair 2 ≤ (B' 2).card * (B' 3).card - (if eD == 1 then cx 2 * cx 3 + cy 2 * cy 3 else max (cx 2 * cx 3) (cy 2 * cy 3)) := hub_j 2
  have hu3 : ePair 3 ≤ (B' 3).card * (B' 4).card - (if eD == 1 then cx 3 * cx 4 + cy 3 * cy 4 else max (cx 3 * cx 4) (cy 3 * cy 4)) := hub_j 3
  have hu4 : ePair 4 ≤ (B' 4).card * (B' 0).card - (if eD == 1 then cx 4 * cx 0 + cy 4 * cy 0 else max (cx 4 * cx 0) (cy 4 * cy 0)) := hub_j 4
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hkill
  clear hchk hchk_eD hmem_valid hnot_disj hcost_ge hub_j hePair_ub_z hePair_ub_xy hdisj_xy hforces heq_cnt_le1 hadj_D hb_prod_ge12 hcut_k
  rcases hkill with ((((h | h) | h) | h) | h) | h
  · exact ar_kill h hc0 hu3
  · exact ar_kill h hc1 hu4
  · exact ar_kill h hc2 hu0
  · exact ar_kill h hc3 hu1
  · exact ar_kill h hc4 hu2
  · exact ar_kill6 h hc0 hc1 hc2 hc3 hc4 heSum_le

private lemma ar_le9 {a b : ℕ} (h : a + b ≤ 10) (hb : 1 ≤ b) : a ≤ 9 := by omega

set_option maxHeartbeats 1000000 in
private lemma c5_D_ge_3_and_degsum {H : SimpleGraph (Fin 24)} (tri : H.CliqueFree 3)
    (h8 : ∀ v : Fin 24, 8 ≤ H.degree v)
    (h10 : ∀ v : Fin 24, H.degree v ≤ 10)
    (hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u)
    (h112 : H.edgeFinset.card ≤ 112)
    (hbad : ∀ c : Fin 24 → Bool, 42 < bad24 H c)
    (cyc : Fin 5 → Fin 24) (hce : ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1))) :
    3 ≤ (univ.filter (fun u : Fin 24 =>
      (univ.filter (fun i : Fin 5 => H.Adj u (cyc i))).card ≤ 1)).card ∧
    (∑ i : Fin 5, H.degree (cyc i)) ≤ 45 := by
  let S (u : Fin 24) : Finset (Fin 5) := univ.filter (fun i => H.Adj u (cyc i))
  let D : Finset (Fin 24) := univ.filter (fun u => (S u).card ≤ 1)
  have hS_no_adj (u : Fin 24) (i : Fin 5) : ¬ (i ∈ S u ∧ i + 1 ∈ S u) := by
    rintro ⟨h1, h2⟩; exact tf24 tri (mem_filter.1 h1).2 (mem_filter.1 h2).2 (hce i)
  have hS_le2 (u : Fin 24) : (S u).card ≤ 2 := by
    have h := (fin5_pair_unique (fun i => decide (H.Adj u (cyc i))) (fun i hi =>
      tf24 tri (of_decide_eq_true hi.1) (of_decide_eq_true hi.2) (hce i))).1
    simpa [S] using h
  have hsum_S : ∑ u : Fin 24, (S u).card = ∑ i : Fin 5, H.degree (cyc i) := by
    simp only [S, card_filter]; rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
    apply sum_congr rfl; intro u _; simp [H.adj_comm u (cyc i)]
  have hsum_S_le : ∑ u : Fin 24, (S u).card ≤ 48 - D.card := by
    have hs := sum_filter_add_sum_filter_not (univ : Finset (Fin 24))
      (fun u => (S u).card ≤ 1) (fun u => (S u).card)
    have hnot : (univ.filter (fun u : Fin 24 => ¬ (S u).card ≤ 1)).card = 24 - D.card := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin 24)))
        (fun u => (S u).card ≤ 1)
      rw [card_univ, Fintype.card_fin] at htot; change D.card + _ = 24 at htot; omega
    have hle1 : ∑ u ∈ D, (S u).card ≤ D.card := by
      calc ∑ u ∈ D, (S u).card ≤ ∑ _u ∈ D, (1 : ℕ) := sum_le_sum fun u hu => (mem_filter.1 hu).2
        _ = D.card := by simp
    have heq2 : ∑ u ∈ univ.filter (fun u : Fin 24 => ¬ (S u).card ≤ 1), (S u).card = 2 * (24 - D.card) := by
      rw [← hnot, mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl; intro u hu
      have hgt := (mem_filter.1 hu).2; have hle := hS_le2 u; omega
    have hD24 : D.card ≤ 24 := by
      calc D.card ≤ (univ : Finset (Fin 24)).card := card_le_card (subset_univ D)
        _ = 24 := by simp
    change (∑ u ∈ D, (S u).card) + _ = _ at hs; rw [heq2] at hs; omega
  suffices hD3 : 3 ≤ D.card by exact ⟨hD3, by rw [← hsum_S]; omega⟩
  by_contra hlt3
  by_cases hD1 : D.card ≤ 1
  · exact d2_kill_cyc tri h8 h10 hnoC5 h112 hbad cyc hce (by change D.card ≤ 2; omega)
      (fun h2 => by change D.card = 2 at h2; omega)
  · have hD2 : D.card = 2 := by omega
    let B (j : Fin 5) : Finset (Fin 24) :=
      univ.filter (fun u => H.Adj u (cyc (j - 1)) ∧ H.Adj u (cyc (j + 1)))
    by_cases hprod : 12 ≤ (B 0).card * (B 1).card ∧ 12 ≤ (B 1).card * (B 2).card ∧
        12 ≤ (B 2).card * (B 3).card ∧ 12 ≤ (B 3).card * (B 4).card ∧ 12 ≤ (B 4).card * (B 0).card
    · have hB_pos : ∀ j : Fin 5, 1 ≤ (B j).card := fun j => by
        refine card_pos.2 ⟨cyc j, mem_filter.2 ⟨mem_univ _, ?_, hce j⟩⟩
        have h := hce (j - 1); rw [sub_add_cancel] at h; exact h.symm
      have hB_disj {i j : Fin 5} (hij : i ≠ j) : Disjoint (B i) (B j) := by
        rw [Finset.disjoint_left]; intro u hui huj; rw [mem_filter] at hui huj
        have h3 : ∀ a b : Fin 5, a ≠ b →
            ∃ k : Fin 5, (k = a - 1 ∨ k = a + 1 ∨ k = b - 1 ∨ k = b + 1) ∧
              (k + 1 = a - 1 ∨ k + 1 = a + 1 ∨ k + 1 = b - 1 ∨ k + 1 = b + 1) := by decide
        obtain ⟨k, hk1, hk2⟩ := h3 i j hij
        have hm : ∀ r : Fin 5, (r = i - 1 ∨ r = i + 1 ∨ r = j - 1 ∨ r = j + 1) → r ∈ S u := by
          intro r hr; simp only [S, mem_filter, mem_univ, true_and]
          rcases hr with rfl | rfl | rfl | rfl; exact hui.2.1; exact hui.2.2; exact huj.2.1; exact huj.2.2
        exact hS_no_adj u k ⟨hm k hk1, hm (k + 1) hk2⟩
      have hBD_disj (j : Fin 5) : Disjoint (B j) D := by
        rw [Finset.disjoint_left]; intro u hu huD
        have hu' := (mem_filter.1 hu).2
        have hsub : ({j - 1, j + 1} : Finset (Fin 5)) ⊆ S u := by
          intro i hi; simp only [mem_insert, mem_singleton] at hi
          simp only [S, mem_filter, mem_univ, true_and]; rcases hi with rfl | rfl; exact hu'.1; exact hu'.2
        have hge : 2 ≤ (S u).card := by
          calc 2 = ({j - 1, j + 1} : Finset (Fin 5)).card := (card_pair ((by decide : ∀ k : Fin 5, k - 1 ≠ k + 1) j)).symm
            _ ≤ (S u).card := card_le_card hsub
        have h1 := (mem_filter.1 huD).2; omega
      have hpart22 : (B 0).card + (B 1).card + (B 2).card + (B 3).card + (B 4).card = 22 := by
        have hunion : (univ : Finset (Fin 5)).biUnion B ∪ D = univ := by
          ext u; simp only [mem_union, mem_biUnion, mem_univ, true_and, iff_true]
          by_cases h1 : (S u).card ≤ 1
          · exact Or.inr (mem_filter.2 ⟨mem_univ _, h1⟩)
          · left
            have h2 : (S u).card = 2 := by have := hS_le2 u; omega
            have h := (fin5_pair_unique (fun i => decide (H.Adj u (cyc i))) (fun i hi =>
              tf24 tri (of_decide_eq_true hi.1) (of_decide_eq_true hi.2) (hce i))).2 (by simpa [S] using h2)
            obtain ⟨j, hj⟩ := h
            exact ⟨j, mem_filter.2 ⟨mem_univ _, of_decide_eq_true ((hj _).2 (Or.inl rfl)),
              of_decide_eq_true ((hj _).2 (Or.inr rfl))⟩⟩
        have hdis1 : Disjoint ((univ : Finset (Fin 5)).biUnion B) D := by
          rw [Finset.disjoint_biUnion_left]; intro j _; exact hBD_disj j
        have hcard := congrArg Finset.card hunion
        rw [card_union_of_disjoint hdis1, card_biUnion (fun i _ j _ hij => hB_disj hij),
          card_univ, Fintype.card_fin, Fin.sum_univ_five] at hcard; omega
      have hdeg_cyc : ∀ i : Fin 5, H.degree (cyc i) =
          (B (i - 1)).card + (B (i + 1)).card + (D ∩ H.neighborFinset (cyc i)).card := by
        intro i
        have hsub : H.neighborFinset (cyc i) = B (i - 1) ∪ B (i + 1) ∪ (D ∩ H.neighborFinset (cyc i)) := by
          ext u; simp only [mem_neighborFinset, mem_union, mem_inter]
          constructor
          · intro hu
            by_cases huD : u ∈ D
            · exact Or.inr ⟨huD, hu⟩
            · left
              have h2 : (S u).card = 2 := by
                have := hS_le2 u; simp only [D, mem_filter, mem_univ, true_and] at huD; omega
              have h := (fin5_pair_unique (fun k => decide (H.Adj u (cyc k))) (fun k hk =>
                tf24 tri (of_decide_eq_true hk.1) (of_decide_eq_true hk.2) (hce k))).2 (by simpa [S] using h2)
              obtain ⟨j, hj⟩ := h
              rcases (hj i).1 (decide_eq_true hu.symm) with hji | hji
              · right; have hje : j = i + 1 := (by decide : ∀ a b : Fin 5, a = b - 1 → b = a + 1) i j hji
                subst hje; exact mem_filter.2 ⟨mem_univ _, of_decide_eq_true ((hj _).2 (Or.inl rfl)),
                  of_decide_eq_true ((hj _).2 (Or.inr rfl))⟩
              · left; have hje : j = i - 1 := (by decide : ∀ a b : Fin 5, a = b + 1 → b = a - 1) i j hji
                subst hje; exact mem_filter.2 ⟨mem_univ _, of_decide_eq_true ((hj _).2 (Or.inl rfl)),
                  of_decide_eq_true ((hj _).2 (Or.inr rfl))⟩
          · rintro ((hu | hu) | ⟨_, hu⟩)
            · have h := (mem_filter.1 hu).2.2; rw [sub_add_cancel] at h; exact h.symm
            · have h := (mem_filter.1 hu).2.1; rw [add_sub_cancel_right] at h; exact h.symm
            · exact hu
        have hcard := congrArg Finset.card hsub
        rw [H.card_neighborFinset_eq_degree,
          card_union_of_disjoint (Finset.disjoint_union_left.2
            ⟨(hBD_disj _).mono Subset.rfl inter_subset_left, (hBD_disj _).mono Subset.rfl inter_subset_left⟩),
          card_union_of_disjoint (hB_disj ((by decide : ∀ a : Fin 5, a - 1 ≠ a + 1) i))] at hcard
        exact hcard
      have hsum_Di : ∑ i : Fin 5, (D ∩ H.neighborFinset (cyc i)).card ≤ 2 := by
        have h1 : ∀ i : Fin 5, (D ∩ H.neighborFinset (cyc i)).card = ∑ u ∈ D, if H.Adj u (cyc i) then 1 else 0 := by
          intro i
          rw [← card_filter]
          exact congrArg Finset.card (by
            ext u; simp only [mem_inter, mem_filter, mem_neighborFinset]
            exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩)
        have heq : ∑ i : Fin 5, (D ∩ H.neighborFinset (cyc i)).card = ∑ u ∈ D, (S u).card := by
          rw [sum_congr rfl (fun i _ => h1 i), sum_comm]
          apply sum_congr rfl; intro u _; simp only [S, card_filter]
        rw [heq]
        calc ∑ u ∈ D, (S u).card ≤ ∑ _u ∈ D, (1 : ℕ) := sum_le_sum fun u hu => (mem_filter.1 hu).2
          _ = 2 := by simp [hD2]
      have hbi_le10 : ∀ i : Fin 5, (B (i - 1)).card + (B (i + 1)).card ≤ 10 := fun i => by
        have := hdeg_cyc i; have := h10 (cyc i); omega
      have hbi_le9 : ∀ i : Fin 5, (B i).card ≤ 9 := fun i => by
        have h := hbi_le10 (i + 1)
        rw [(by decide : ∀ a : Fin 5, a + 1 - 1 = a) i, (by decide : ∀ a : Fin 5, a + 1 + 1 = a + 2) i] at h
        exact ar_le9 h (hB_pos (i + 2))
      have hsum_lo : (8 - ((B 4).card + (B 1).card)) + (8 - ((B 0).card + (B 2).card)) +
          (8 - ((B 1).card + (B 3).card)) + (8 - ((B 2).card + (B 4).card)) +
          (8 - ((B 3).card + (B 0).card)) ≤ 2 := by
        rw [Fin.sum_univ_five] at hsum_Di
        have d0 : H.degree (cyc 0) = (B 4).card + (B 1).card + (D ∩ H.neighborFinset (cyc 0)).card := hdeg_cyc 0
        have d1 : H.degree (cyc 1) = (B 0).card + (B 2).card + (D ∩ H.neighborFinset (cyc 1)).card := hdeg_cyc 1
        have d2 : H.degree (cyc 2) = (B 1).card + (B 3).card + (D ∩ H.neighborFinset (cyc 2)).card := hdeg_cyc 2
        have d3 : H.degree (cyc 3) = (B 2).card + (B 4).card + (D ∩ H.neighborFinset (cyc 3)).card := hdeg_cyc 3
        have d4 : H.degree (cyc 4) = (B 3).card + (B 0).card + (D ∩ H.neighborFinset (cyc 4)).card := hdeg_cyc 4
        have e0 := h8 (cyc 0); have e1 := h8 (cyc 1); have e2 := h8 (cyc 2); have e3 := h8 (cyc 3); have e4 := h8 (cyc 4)
        omega
      have hcanon : hasCanonDihedral (B 0).card (B 1).card (B 2).card (B 3).card (B 4).card = true := by
        have h0 := allThrough_sound d2CanonBCheck_true (hbi_le9 0)
        have h1 := allThrough_sound h0 (hbi_le9 1)
        have h2 := allThrough_sound h1 (hbi_le9 2)
        have h3 := allThrough_sound h2 (hbi_le9 3)
        have hlt22 : (B 0).card + (B 1).card + (B 2).card + (B 3).card < 22 := by have := hB_pos 4; omega
        rw [if_pos hlt22] at h3; dsimp only at h3
        have hb4_eq : 22 - ((B 0).card + (B 1).card + (B 2).card + (B 3).card) = (B 4).card := by omega
        rw [hb4_eq] at h3
        have hcond : (decide (1 ≤ (B 0).card) && decide (1 ≤ (B 1).card) && decide (1 ≤ (B 2).card) &&
            decide (1 ≤ (B 3).card) && decide (1 ≤ (B 4).card) &&
            decide ((B 4).card + (B 1).card ≤ 10) && decide ((B 0).card + (B 2).card ≤ 10) &&
            decide ((B 1).card + (B 3).card ≤ 10) && decide ((B 2).card + (B 4).card ≤ 10) &&
            decide ((B 3).card + (B 0).card ≤ 10) &&
            decide ((8 - ((B 4).card + (B 1).card)) + (8 - ((B 0).card + (B 2).card)) +
              (8 - ((B 1).card + (B 3).card)) + (8 - ((B 2).card + (B 4).card)) +
              (8 - ((B 3).card + (B 0).card)) ≤ 2) &&
            decide (12 ≤ (B 0).card * (B 1).card) && decide (12 ≤ (B 1).card * (B 2).card) &&
            decide (12 ≤ (B 2).card * (B 3).card) && decide (12 ≤ (B 3).card * (B 4).card) &&
            decide (12 ≤ (B 4).card * (B 0).card)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB_pos 0, hB_pos 1⟩, hB_pos 2⟩, hB_pos 3⟩, hB_pos 4⟩,
            hbi_le10 0⟩, hbi_le10 1⟩, hbi_le10 2⟩, hbi_le10 3⟩, hbi_le10 4⟩,
            hsum_lo⟩, hprod.1⟩, hprod.2.1⟩, hprod.2.2.1⟩, hprod.2.2.2.1⟩, hprod.2.2.2.2⟩
        rw [if_pos hcond] at h3; exact h3
      have hrun : ∀ (r : Fin 5) (rev : Bool),
          isCanonB (if rev then (B (r - 0)).card else (B (r + 0)).card)
                   (if rev then (B (r - 1)).card else (B (r + 1)).card)
                   (if rev then (B (r - 2)).card else (B (r + 2)).card)
                   (if rev then (B (r - 3)).card else (B (r + 3)).card)
                   (if rev then (B (r - 4)).card else (B (r + 4)).card) = true → False := by
        intro r rev hcan
        let cyc' (i : Fin 5) : Fin 24 := if rev then cyc (r - i) else cyc (r + i)
        have hce' : ∀ i : Fin 5, H.Adj (cyc' i) (cyc' (i + 1)) := by
          intro i; dsimp only [cyc']; split_ifs
          · have h := hce (r - (i + 1))
            have heq : r - (i + 1) + 1 = r - i := (by decide : ∀ a b : Fin 5, a - (b + 1) + 1 = a - b) r i
            rw [heq] at h; exact h.symm
          · have heq : r + (i + 1) = r + i + 1 := (by decide : ∀ a b : Fin 5, a + (b + 1) = a + b + 1) r i
            rw [heq]; exact hce (r + i)
        have hD'_eq : univ.filter (fun u : Fin 24 => (univ.filter (fun i : Fin 5 => H.Adj u (cyc' i))).card ≤ 1) = D := by
          ext u; simp only [D, S, mem_filter, mem_univ, true_and]
          have hcard_eq : (univ.filter (fun i : Fin 5 => H.Adj u (cyc' i))).card =
              (univ.filter (fun i : Fin 5 => H.Adj u (cyc i))).card := by
            let σ : Fin 5 ≃ Fin 5 := if rev then (Equiv.subLeft r) else (Equiv.addLeft r)
            refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
            · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
              dsimp only [σ, cyc'] at hi ⊢; split_ifs at hi ⊢ <;> exact hi
            · intro a _ b _ hab; exact σ.injective hab
            · intro j hj; refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
              simp only [mem_filter, mem_univ, true_and] at hj ⊢
              have hinv : cyc' (σ.symm j) = cyc j := by dsimp only [σ, cyc']; split_ifs <;> simp
              rwa [hinv]
          rw [hcard_eq]
        have hB'_eq : ∀ i : Fin 5,
            (univ.filter (fun u : Fin 24 => H.Adj u (cyc' (i - 1)) ∧ H.Adj u (cyc' (i + 1)))).card =
            (if rev then (B (r - i)).card else (B (r + i)).card) := by
          intro i; dsimp only [cyc']; split_ifs
          · have h1 : r - (i - 1) = r - i + 1 := (by decide : ∀ a b : Fin 5, a - (b - 1) = a - b + 1) r i
            have h2 : r - (i + 1) = r - i - 1 := (by decide : ∀ a b : Fin 5, a - (b + 1) = a - b - 1) r i
            rw [h1, h2]
            exact congrArg Finset.card (Finset.filter_congr fun u _ => and_comm)
          · have h1 : r + (i - 1) = r + i - 1 := (by decide : ∀ a b : Fin 5, a + (b - 1) = a + b - 1) r i
            have h2 : r + (i + 1) = r + i + 1 := (by decide : ∀ a b : Fin 5, a + (b + 1) = a + b + 1) r i
            rw [h1, h2]
        refine d2_kill_cyc tri h8 h10 hnoC5 h112 hbad cyc' hce' (by rw [hD'_eq]; omega) (fun _ _ _ _ _ _ => ?_)
        rw [hB'_eq 0, hB'_eq 1, hB'_eq 2, hB'_eq 3, hB'_eq 4]
        exact d2Chk_of_isCanonB hcan
      unfold hasCanonDihedral at hcanon
      simp only [Bool.or_eq_true] at hcanon
      rcases hcanon with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
      · exact hrun 0 false (by simpa using h)
      · exact hrun 1 false (by simpa using h)
      · exact hrun 2 false (by simpa using h)
      · exact hrun 3 false (by simpa using h)
      · exact hrun 4 false (by simpa using h)
      · exact hrun 0 true h
      · exact hrun 1 true h
      · exact hrun 2 true h
      · exact hrun 3 true h
      · exact hrun 4 true h
    · exact d2_kill_cyc tri h8 h10 hnoC5 h112 hbad cyc hce (by change D.card ≤ 2; omega)
        (fun _ h0 h1 h2 h3 h4 => absurd ⟨h0, h1, h2, h3, h4⟩ hprod)

/- ### Subgoals `H1` (`deg8_chi3`) and `H2` (`deg8_chi4`) -/

/-- Subgoal 1 (`Fin 24`, minimum degree 8, 3-colorable): maximal triangle-free 3-colorable graph on
24 vertices with degrees in `[8, 10]`, `δ = 8`, `d(u)+d(v) ≤ 19`, `96 ≤ e ≤ 112`, `α ≤ 10`,
every color class of size in `[5, 10]`, no deleted-`C_5` / `W_8` / `And(4)` hom,
every `C_5` has `|D| ≥ 3` and degree sum `≤ 45`, `≥ 3` neighborhood classes, independent-set cap,
and strengthened edge `R`-maxcut cap. -/
def H1 : Prop := ∀ H : SimpleGraph (Fin 24),
  (H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H) →
  (∀ v, 8 ≤ H.degree v) → (∃ v, H.degree v = 8) → (∀ v, H.degree v ≤ 10) →
  (∀ u v, H.Adj u v → H.degree u + H.degree v ≤ 19) →
  (∃ cyc : Fin 5 → Fin 24, ∀ i, H.Adj (cyc i) (cyc (i + 1))) →
  (∀ y, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
    f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7) →
  (∀ v, 3 ≤ ((H.neighborFinset v).image fun u => H.neighborFinset u).card) →
  96 ≤ H.edgeFinset.card → H.edgeFinset.card ≤ 112 →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) → I.card ≤ 10) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
    (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card) →
  (∀ u v, H.Adj u v → ∀ cR : Fin 24 → Bool,
    let R := univ \ (H.neighborFinset u ∪ H.neighborFinset v)
    44 + (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x ≠ cR y then 1 else 0) ≤ ∑ x ∈ R, H.degree x) →
  (∀ cyc : Fin 5 → Fin 24, (∀ i, H.Adj (cyc i) (cyc (i + 1))) →
    3 ≤ (univ.filter fun u => (univ.filter fun i => H.Adj u (cyc i)).card ≤ 1).card ∧
    (∑ i, H.degree (cyc i)) ≤ 45) →
  (∃ f : Fin 24 → Fin 3, (∀ u v, H.Adj u v → f u ≠ f v) ∧
    (∀ k, 5 ≤ (univ.filter fun v => f v = k).card)) →
  ∃ c : Fin 24 → Bool, (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 42

/-- Subgoal 2 (`Fin 24`, minimum degree 8, non-3-colorable): maximal triangle-free graph on 24
vertices with `χ ≥ 4`, degrees in `[8, 10]`, `δ = 8`, `d(u)+d(v) ≤ 19`, `96 ≤ e ≤ 112`, `α ≤ 10`,
no deleted-`C_5` / `W_8` / `And(4)` / Grötzsch hom, every `C_5` has `|D| ≥ 3` and degree sum `≤ 45`,
`≥ 3` neighborhood classes, independent-set cap, and strengthened edge `R`-maxcut cap. -/
def H2 : Prop := ∀ H : SimpleGraph (Fin 24),
  (H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H) →
  (∀ v, 8 ≤ H.degree v) → (∃ v, H.degree v = 8) → (∀ v, H.degree v ≤ 10) →
  (∀ u v, H.Adj u v → H.degree u + H.degree v ≤ 19) →
  (∃ cyc : Fin 5 → Fin 24, ∀ i, H.Adj (cyc i) (cyc (i + 1))) →
  (∀ y, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
    f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    ((f u).val = 10 ∧ 5 ≤ (f v).val ∧ (f v).val < 10) ∨
    ((f v).val = 10 ∧ 5 ≤ (f u).val ∧ (f u).val < 10) ∨
    ((f u).val < 10 ∧ (f v).val < 10 ∧ ((f u).val < 5 ∨ (f v).val < 5) ∧
      (((f u).val + 1) % 5 = (f v).val % 5 ∨ ((f v).val + 1) % 5 = (f u).val % 5))) →
  (∀ v, 3 ≤ ((H.neighborFinset v).image fun u => H.neighborFinset u).card) →
  96 ≤ H.edgeFinset.card → H.edgeFinset.card ≤ 112 →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) → I.card ≤ 10) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
    (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card) →
  (∀ u v, H.Adj u v → ∀ cR : Fin 24 → Bool,
    let R := univ \ (H.neighborFinset u ∪ H.neighborFinset v)
    44 + (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x ≠ cR y then 1 else 0) ≤ ∑ x ∈ R, H.degree x) →
  (∀ cyc : Fin 5 → Fin 24, (∀ i, H.Adj (cyc i) (cyc (i + 1))) →
    3 ≤ (univ.filter fun u => (univ.filter fun i => H.Adj u (cyc i)).card ≤ 1).card ∧
    (∑ i, H.degree (cyc i)) ≤ 45) →
  (¬ ∃ f : Fin 24 → Fin 3, ∀ u v, H.Adj u v → f u ≠ f v) →
  ∃ c : Fin 24 → Bool, (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 42

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro hchi3 hchi4 H hmax h8 hex8 h10 h19 hcyc hnoC5 hnoW8 hnoAnd4 h3cls h96 h112 hind _hecut
  by_contra hnone
  have hbad : ∀ c : Fin 24 → Bool, 42 < bad24 H c := by
    intro c; by_contra hle; unfold bad24 at hle; exact hnone ⟨c, by omega⟩
  have halpha10 := alpha_le_10 h8 h10 hind
  have hRcap : ∀ u v : Fin 24, H.Adj u v → ∀ cR : Fin 24 → Bool,
      let R := univ \ (H.neighborFinset u ∪ H.neighborFinset v)
      44 + (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x ≠ cR y then 1 else 0) ≤ ∑ x ∈ R, H.degree x :=
    fun u v huv cR => edge_R_maxcut_cap hmax.1 hbad huv cR
  have hDge3 : ∀ cyc : Fin 5 → Fin 24, (∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1))) →
      3 ≤ (univ.filter fun u => (univ.filter fun i => H.Adj u (cyc i)).card ≤ 1).card ∧
      (∑ i, H.degree (cyc i)) ≤ 45 :=
    fun cyc hce => c5_D_ge_3_and_degsum hmax.1 h8 h10 hnoC5 h112 hbad cyc hce
  by_cases h3 : ∃ f : Fin 24 → Fin 3, ∀ u v : Fin 24, H.Adj u v → f u ≠ f v
  · obtain ⟨f, hf⟩ := h3
    have hcls_ge5 : ∀ k : Fin 3, 5 ≤ (univ.filter fun v => f v = k).card := by
      intro k
      let C := univ.filter (fun v => f v = k)
      let A := univ.filter (fun v => f v = k + 1)
      let B := univ.filter (fun v => f v = k + 2)
      have hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v := fun u hu v hv huv =>
        hf u v huv ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
      have hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v := fun u hu v hv huv =>
        hf u v huv ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
      have hcapA := hind A hA_ind
      have hcapB := hind B hB_ind
      have hdisAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro v hvA hvB
        have h1 := (mem_filter.1 hvA).2; have h2 := (mem_filter.1 hvB).2
        rw [h1] at h2; exact (by decide : ∀ t : Fin 3, t + 1 ≠ t + 2) k h2
      have hdisC : Disjoint (A ∪ B) C := by
        rw [Finset.disjoint_union_left]; constructor <;>
        · rw [Finset.disjoint_left]; intro v hv1 hv2
          have h1 := (mem_filter.1 hv1).2; have h2 := (mem_filter.1 hv2).2
          rw [h1] at h2
          first | exact (by decide : ∀ t : Fin 3, t + 1 ≠ t) k h2 | exact (by decide : ∀ t : Fin 3, t + 2 ≠ t) k h2
      have hunion : A ∪ B ∪ C = univ := by
        ext v; simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, iff_true]
        have h3c : ∀ a b : Fin 3, b = a + 1 ∨ b = a + 2 ∨ b = a := by decide
        rcases h3c k (f v) with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hsum_deg : (∑ v ∈ A, H.degree v) + (∑ v ∈ B, H.degree v) + (∑ v ∈ C, H.degree v) =
          2 * H.edgeFinset.card := by
        rw [← sum_union hdisAB, ← sum_union hdisC, hunion, H.sum_degrees_eq_twice_card_edges]
      have hC_ub : ∑ v ∈ C, H.degree v ≤ 10 * C.card := by
        calc ∑ v ∈ C, H.degree v ≤ ∑ _v ∈ C, (10 : ℕ) := sum_le_sum fun v _ => h10 v
          _ = 10 * C.card := by rw [sum_const, smul_eq_mul]; ring
      change 5 ≤ C.card; omega
    obtain ⟨c, hc⟩ := hchi3 H hmax h8 hex8 h10 h19 hcyc hnoC5 hnoW8 hnoAnd4 h3cls h96 h112
      halpha10 hind hRcap hDge3 ⟨f, hf, hcls_ge5⟩
    exact hnone ⟨c, hc⟩
  · have hnoGr : ¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
        ((f u).val = 10 ∧ 5 ≤ (f v).val ∧ (f v).val < 10) ∨
        ((f v).val = 10 ∧ 5 ≤ (f u).val ∧ (f u).val < 10) ∨
        ((f u).val < 10 ∧ (f v).val < 10 ∧ ((f u).val < 5 ∨ (f v).val < 5) ∧
          (((f u).val + 1) % 5 = (f v).val % 5 ∨ ((f v).val + 1) % 5 = (f u).val % 5)) := by
      rintro ⟨f, hf⟩
      apply no_grotzsch_hom hmax h8 h10 hnoC5 hnoW8 h112 hind hbad
      refine ⟨f, fun u v huv => ?_⟩
      have h := hf u v huv
      unfold GrotzschAdj
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨c, hc⟩ := hchi4 H hmax h8 hex8 h10 h19 hcyc hnoC5 hnoW8 hnoAnd4 hnoGr h3cls h96 h112
      halpha10 hind hRcap hDge3 h3
    exact hnone ⟨c, hc⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R1
