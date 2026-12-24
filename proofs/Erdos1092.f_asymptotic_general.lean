import FormalConjectures.ErdosProblems.«1092»
import Mathlib.Tactic

open Finset SimpleGraph Filter Asymptotics
open scoped BigOperators Classical

namespace OMA.E1092

private abbrev R (t : ℕ) := Fin (t + 1)
private abbrev C (t : ℕ) := Fin (2 * t + 3)
private abbrev V (t : ℕ) := Option (R t × C t)

private def lv {t : ℕ} (i j : R t) : Prop := (i.1 = 0 ∧ j.1 = 0) ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
private def nr {t : ℕ} (x y : C t) : Prop := x + 1 = y ∨ y + 1 = x

private def adj {t : ℕ} : V t → V t → Prop
  | none, none => False
  | none, some (i, _) | some (i, _), none => i.1 = t
  | some (i, x), some (j, y) => lv i j ∧ nr x y

private def grid (t : ℕ) : SimpleGraph (V t) where
  Adj := adj
  symm.symm x y h := by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact ⟨by obtain ⟨hl, _⟩ := h; unfold lv at *; tauto, h.2.symm⟩
  loopless := ⟨fun x => by
    cases x with
    | none => exact id
    | some x =>
      rintro ⟨_, h | h⟩ <;>
        exact (by
          have h1 : (1 : C t) = 0 := add_left_cancel (a := x.2) (by rw [add_zero]; exact h)
          have := congrArg Fin.val h1; change 1 % (2 * t + 3) = 0 at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega)⟩

private def dc (a b : Fin 3) : ℤ := if a = b then 0 else if a + 1 = b then 1 else -1
private def dp (a c : Fin 3) : ℤ := -2 * dc a c

private lemma dc_opp (a b : Fin 3) : dc a b = -dc b a := by decide +revert
private lemma dc_two (a b c : Fin 3) (ab : a ≠ b) (bc : b ≠ c) : dp a c = dc a b + dc b c := by decide +revert
private lemma dc_odd (a b : Fin 3) (h : a ≠ b) : Odd (dc a b) := by decide +revert

private lemma sh_sum {t : ℕ} (f : C t → ℤ) : ∑ x, f (x + 1) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight (1 : C t)) f

private def wind {t : ℕ} (c : C t → Fin 3) : ℤ := ∑ i, dp (c i) (c (i + 1 + 1))

private lemma wind_eq {t : ℕ} (f g : C t → Fin 3)
    (fg : ∀ i, f i ≠ g (i + 1)) (gf : ∀ i, g i ≠ f (i + 1)) : wind f = wind g := by
  let A i := dc (f i) (g (i + 1)); let B i := dc (g i) (f (i + 1))
  calc _ = ∑ i, (A i + B (i + 1)) := sum_congr rfl fun i _ => dc_two _ _ _ (fg i) (gf (i + 1))
    _ = (∑ i, A i) + ∑ i, B i := by rw [sum_add_distrib, sh_sum B]
    _ = ∑ i, (B i + A (i + 1)) := by rw [sum_add_distrib, sh_sum A, add_comm]
    _ = _ := sum_congr rfl fun i _ => (dc_two _ _ _ (gf i) (fg (i + 1))).symm

private lemma not_three (t : ℕ) : ¬(grid t).Colorable 3 := by
  rintro ⟨K⟩
  let c (i : R t) (x : C t) := K (some (i, x))
  have same (i : R t) : wind (c i) = wind (c 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact (wind_eq _ _ (fun x => K.valid (show (grid t).Adj (some (i.succ, x)) (some (i.castSucc, x + 1)) from ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩))
        (fun x => K.valid (show (grid t).Adj (some (i.castSucc, x)) (some (i.succ, x + 1)) from ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩))).trans ih
  have ht : wind (c (Fin.last t)) = 0 := by
    let A i := dc (c (Fin.last t) i) (K none)
    have h x : c (Fin.last t) x ≠ K none := K.valid (show (grid t).Adj (some (Fin.last t, x)) none from rfl)
    calc _ = ∑ i, (A i - A (i + 1 + 1)) := sum_congr rfl fun i _ => by rw [dc_two _ _ _ (h i) (h _).symm, dc_opp (K none)]; rfl
      _ = 0 := by rw [sum_sub_distrib, sh_sum (fun i => A (i + 1)), sh_sum A, sub_self]
  have hf : ∀ x, c 0 x ≠ c 0 (x + 1) := fun x =>
    K.valid (show (grid t).Adj (some (0, x)) (some (0, x + 1)) from ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩)
  let A i := dc (c 0 i) (c 0 (i + 1))
  have heq : wind (c 0) = 2 * ∑ i, A i := by
    calc _ = ∑ i, (A i + A (i + 1)) := sum_congr rfl fun i _ => dc_two _ _ _ (hf i) (hf (i + 1))
      _ = _ := by rw [sum_add_distrib, sh_sum A]; ring
  have aux (s : Finset (C t)) : (∑ i ∈ s, A i) % 2 = (s.card : ℤ) % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨z, hz⟩ := dc_odd _ _ (hf i)
      change A i = _ at hz
      rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add_one, hz]; omega
  have h := aux univ
  simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  have h0 : wind (c 0) = 0 := (same (Fin.last t)).symm.trans ht
  omega

private lemma small_fiber {J : Type*} [Fintype J] {k : ℕ} (hk : 0 < k) (f : J → Fin k) :
    ∃ b, (univ.filter (f · = b)).card * k ≤ Fintype.card J := by
  obtain ⟨b, hb⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul f
    (n := Fintype.card J / k + 1) (by simpa using Nat.lt_mul_div_succ (Fintype.card J) hk)
  exact ⟨b, (Nat.mul_le_mul_right k (Nat.le_of_lt_succ hb)).trans (Nat.div_mul_le_self _ _)⟩

private lemma deg_grid {t : ℕ} (i : R t) (x : C t) : (grid t).degree (some (i, x)) ≤ 7 := by
  classical
  let Rs := univ.filter (lv i); let S : Finset (C t) := {x - 1, x + 1}
  have rsub : Rs.image Fin.val ⊆ {i.1 - 1, i.1, i.1 + 1} := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hj; have := (mem_filter.1 hk).2
    simp only [mem_insert, mem_singleton]; unfold lv at this; omega
  have rcard : Rs.card ≤ 3 := by
    have h := card_le_card rsub; rw [card_image_of_injective _ Fin.val_injective] at h
    exact h.trans ((card_insert_le _ _).trans (by have := card_le_two (a := i.1) (b := i.1 + 1); omega))
  have nt : (grid t).neighborFinset (some (i, x)) ⊆ insert none ((Rs ×ˢ S).image some) := fun z hz => by
    have ha := ((grid t).mem_neighborFinset _ _).1 hz
    cases z with
    | none => exact mem_insert_self _ _
    | some p =>
      refine mem_insert_of_mem (mem_image_of_mem _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ha.1⟩, ?_⟩))
      rcases ha.2 with h | h
      · exact mem_insert_of_mem (mem_singleton.2 h.symm)
      · exact mem_insert.2 (Or.inl (eq_sub_iff_add_eq.2 h))
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h := (card_image_le (s := Rs ×ˢ S) (f := some)).trans_eq (card_product Rs S)
  exact (card_le_card nt).trans ((card_insert_le _ _).trans (by nlinarith [Nat.mul_le_mul rcard (card_le_two (a := x - 1) (b := x + 1))]))

private def prot {t : ℕ} (k : R t) (b : C t) : V t → Prop
  | none => True
  | some (i, x) => i ≠ k ∧ x ≠ b

private def paint {t : ℕ} (k : R t) (b : C t) : V t → Fin 2
  | none => Fin.ofNat 2 (t + 1)
  | some (i, x) => Fin.ofNat 2 (if i.1 < k.1 then (x - b).1 else i.1)

private lemma paint_valid {t : ℕ} {k : R t} {b : C t} {u v : V t}
    (hu : prot k b u) (hv : prot k b v) (h : (grid t).Adj u v) : paint k b u ≠ paint k b v := by
  have col_s {x y : C t} (h : x + 1 = y) (hy : y ≠ b) : (y - b).1 = (x - b).1 + 1 := by
    have hv := congrArg Fin.val (show (x - b) + 1 = y - b by rw [← h]; abel)
    rw [Fin.val_add_one] at hv; split at hv
    · exact False.elim (sub_ne_zero.2 hy (Fin.ext hv.symm))
    · exact hv.symm
  have cap (i : R t) (x : C t) (ht : i.1 = t) : paint k b none ≠ paint k b (some (i, x)) := fun he => by
    have hg : ¬ i.1 < k.1 := by have := k.2; omega
    apply_fun Fin.val at he; simp only [paint, hg, if_false, Fin.ofNat] at he; omega
  cases u with
  | none => cases v with | none => exact False.elim h | some v => exact cap v.1 v.2 h
  | some u => cases v with
    | none => exact (cap u.1 u.2 h).symm
    | some v =>
      obtain ⟨i, x⟩ := u; obtain ⟨j, y⟩ := v; obtain ⟨hl, hn⟩ := h
      have hi : i.1 ≠ k.1 := fun h => hu.1 (Fin.ext h)
      have hj : j.1 ≠ k.1 := fun h => hv.1 (Fin.ext h)
      unfold lv at hl; intro he; apply_fun Fin.val at he
      by_cases hk : i.1 < k.1
      · have hjk : j.1 < k.1 := by omega
        simp only [paint, hk, hjk, if_true, Fin.ofNat] at he
        rcases hn with h | h
        · have := col_s h hv.2; omega
        · have := col_s h hu.2; omega
      · have hjk : ¬ j.1 < k.1 := by omega
        simp only [paint, hk, hjk, if_false, Fin.ofNat] at he; omega

private lemma del_small {t : ℕ} {J : Type*} [Fintype J]
    (F : SimpleGraph J) (f : J → V t) (hf : Function.Injective f)
    (hadj : ∀ ⦃v w⦄, F.Adj v w → (grid t).Adj (f v) (f w)) :
    ∃ E : Finset (Sym2 J), E ⊆ F.edgeFinset ∧ E.card * (t + 1) ≤ 14 * Fintype.card J ∧
      (F.deleteEdges E).Colorable 2 := by
  classical
  let rOf (v : V t) : R t := v.elim 0 Prod.fst
  let cOf (v : V t) : C t := v.elim 0 Prod.snd
  obtain ⟨k, hk⟩ := small_fiber (by omega : 0 < t + 1) (fun v => rOf (f v))
  obtain ⟨b, hb⟩ := small_fiber (by omega : 0 < 2 * t + 3) (fun v => cOf (f v))
  let B := univ.filter (fun v => ¬prot k b (f v))
  let E := B.biUnion (F.incidenceFinset ·)
  have sub : B ⊆ univ.filter (fun v => rOf (f v) = k) ∪ univ.filter (fun v => cOf (f v) = b) := fun v hv => by
    have h := (mem_filter.1 hv).2; cases hfv : f v with
    | none => exact False.elim (h (by simp [hfv, prot]))
    | some p =>
      simp [hfv, prot] at h; rw [mem_union]
      by_cases hi : p.1 = k
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, by simp [rOf, hfv, hi]⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, by simp [cOf, hfv, h hi]⟩)
  have bcard : B.card * (t + 1) ≤ 2 * Fintype.card J := by
    have hl := Nat.mul_le_mul_right (t + 1) ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.add_mul] at hl
    have hc := (Nat.mul_le_mul_left (univ.filter (fun v => cOf (f v) = b)).card (by omega : t + 1 ≤ 2 * t + 3)).trans hb
    omega
  have deg v (hv : v ∈ B) : F.degree v ≤ 7 := by
    have h := (mem_filter.1 hv).2; cases hfv : f v with
    | none => exact False.elim (h (by simp [hfv, prot]))
    | some p =>
      have hs : (F.neighborFinset v).image f ⊆ (grid t).neighborFinset (some p) := fun _ hy => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
        exact ((grid t).mem_neighborFinset _ _).2 (hfv ▸ hadj ((F.mem_neighborFinset _ _).1 hw))
      have hle := card_le_card hs
      rw [card_image_of_injective _ hf, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle.trans (deg_grid p.1 p.2)
  have ec : E.card ≤ B.card * 7 :=
    card_biUnion_le.trans ((sum_le_sum (g := fun _ => 7) fun v hv => (F.card_incidenceFinset_eq_degree v).le.trans (deg v hv)).trans_eq (by simp))
  refine ⟨E, fun e he => by obtain ⟨v, _, he⟩ := mem_biUnion.1 he; exact F.incidenceFinset_subset v he, by nlinarith,
    ⟨SimpleGraph.Coloring.mk (fun v => paint k b (f v)) fun {v w} hva => by
      obtain ⟨hvw, hout⟩ := SimpleGraph.deleteEdges_adj.1 hva
      exact paint_valid
        (by by_contra hp; exact hout (mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hp⟩, (F.mem_incidenceFinset _ _).2 (F.mk'_mem_incidenceSet_left_iff.2 hvw)⟩))
        (by by_contra hp; exact hout (mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, hp⟩, (F.mem_incidenceFinset _ _).2 (F.mk'_mem_incidenceSet_right_iff.2 hvw)⟩))
        (hadj hvw)⟩⟩

end OMA.E1092

open OMA.E1092 in
theorem OMA.solution : type_of% @Erdos1092.f_asymptotic_general := fun h => by
  classical
  rcases h 2 (by decide) with ⟨g, hg, hbig⟩
  obtain ⟨C, hC⟩ := hbig.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨B, hB⟩ := exists_nat_ge C
  let t := 14 * (N + B + 1)
  let e := (Fintype.equivFin (V t)).symm
  have hcol : ((grid t).comap e).chromaticNumber ≤ (3 : ℕ∞) := hg _ _ fun H => by
    obtain ⟨E, hes, hee, hec⟩ := del_small H.coe (fun v => e v.1) (e.injective.comp Subtype.val_injective) (fun {_ _} h => H.adj_sub h)
    let m := Fintype.card H.verts
    refine ⟨E, hes, ?_, SimpleGraph.chromaticNumber_le_iff_colorable.2 hec⟩
    change E.card ≤ g m; change E.card * (t + 1) ≤ 14 * m at hee
    by_cases hn : N ≤ m
    · have h := hN m hn; simp only [Real.norm_eq_abs, Nat.abs_cast] at h
      have hnat : m ≤ B * g m := by exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hB (by positivity))
      exact (Nat.mul_le_mul_right_iff (by omega : 0 < t + 1)).1 (by nlinarith [show 14 * B ≤ t + 1 by dsimp [t]; omega])
    · have : E.card = 0 := by by_contra hz; have := Nat.mul_le_mul_right (t + 1) (show 1 ≤ E.card by omega); dsimp [t] at *; omega
      simp [this]
  obtain ⟨c⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := 3)).1 hcol
  exact not_three t ⟨SimpleGraph.Coloring.mk (fun v => c (e.symm v)) fun {_ _} hvw => c.valid (by simpa using hvw)⟩
