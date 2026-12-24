import FormalConjectures.ErdosProblems.«1092»

open Finset SimpleGraph Filter Asymptotics
open scoped BigOperators Classical

namespace E1092

private abbrev R (t : ℕ) := Fin (t + 1)
private abbrev C (t : ℕ) := Fin (2 * t + 3)
private abbrev V (t : ℕ) := Option (R t × C t)
private def lv {t : ℕ} (i j : R t) : Prop := (i.1 = 0 ∧ j.1 = 0) ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
private def nr {t : ℕ} (x y : C t) : Prop := x + 1 = y ∨ y + 1 = x

private def adj {t : ℕ} : V t → V t → Prop
  | none, none => False
  | none, some (i, _) | some (i, _), none => i.1 = t
  | some (i, x), some (j, y) => lv i j ∧ nr x y

private lemma sh_ne {t : ℕ} (x : C t) : x + 1 ≠ x := fun h => by
  have h1 : (1 : C t) = 0 := add_left_cancel (a := x) (by rw [add_zero]; exact h)
  have h' := congrArg Fin.val h1
  change 1 % (2 * t + 3) = 0 at h'; rw [Nat.mod_eq_of_lt (by omega)] at h'; omega

private def G (t : ℕ) : SimpleGraph (V t) where
  Adj := adj
  symm.symm
    | none, none, h | none, some _, h | some _, none, h => h
    | some (_, _), some (_, _), ⟨hl, hn⟩ => ⟨by unfold lv at *; tauto, hn.symm⟩
  loopless := ⟨by rintro (_ | x) h; exact h; exact h.2.elim (sh_ne x.2) (sh_ne x.2)⟩

private def ch (a b : Fin 3) : ℤ := if a = b then 0 else if a + 1 = b then 1 else -1
private def ch2 (a c : Fin 3) : ℤ := -2 * ch a c
private lemma opp (a b : Fin 3) : ch a b = -ch b a := by decide +revert
private lemma two (a b c : Fin 3) (ab : a ≠ b) (bc : b ≠ c) : ch2 a c = ch a b + ch b c := by decide +revert
private lemma shs {t : ℕ} (f : C t → ℤ) : ∑ x, f (x + 1) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (1 : C t)) f
private def wnd {t : ℕ} (c : C t → Fin 3) : ℤ := ∑ i, ch2 (c i) (c (i + 1 + 1))

private lemma wnd_eq {t : ℕ} (f g : C t → Fin 3) (fg : ∀ i, f i ≠ g (i + 1)) (gf : ∀ i, g i ≠ f (i + 1)) :
    wnd f = wnd g := by
  let A i := ch (f i) (g (i + 1)); let B i := ch (g i) (f (i + 1))
  calc _ = ∑ i, (A i + B (i + 1)) := sum_congr rfl fun i _ => two _ _ _ (fg i) (gf (i + 1))
    _ = (∑ i, A i) + ∑ i, B i := by rw [sum_add_distrib, shs B]
    _ = ∑ i, (B i + A (i + 1)) := by rw [sum_add_distrib, shs A, add_comm]
    _ = _ := sum_congr rfl fun i _ => (two _ _ _ (gf i) (fg (i + 1))).symm

private lemma not3 (t : ℕ) : ¬(G t).Colorable 3 := by
  rintro ⟨K⟩
  let c (i : R t) (x : C t) := K (some (i, x))
  have same (i : R t) : wnd (c i) = wnd (c 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact (wnd_eq _ _ (fun x => K.valid (show (G t).Adj (some (i.succ, x)) (some (i.castSucc, x + 1)) from ⟨.inr (.inr rfl), .inl rfl⟩))
        (fun x => K.valid (show (G t).Adj (some (i.castSucc, x)) (some (i.succ, x + 1)) from ⟨.inr (.inl rfl), .inl rfl⟩))).trans ih
  have htop : wnd (c (Fin.last t)) = 0 := by
    have h (x) : c (Fin.last t) x ≠ K none := K.valid (show (G t).Adj (some (Fin.last t, x)) none from rfl)
    let A i := ch (c (Fin.last t) i) (K none)
    calc _ = ∑ i, (A i - A (i + 1 + 1)) := sum_congr rfl fun i _ => by rw [two _ _ _ (h i) (h _).symm, opp (K none)]; rfl
      _ = 0 := by rw [sum_sub_distrib, shs (fun i => A (i + 1)), shs A, sub_self]
  have hf (x) : c 0 x ≠ c 0 (x + 1) := K.valid (show (G t).Adj (some (0, x)) (some (0, x + 1)) from ⟨.inl ⟨rfl, rfl⟩, .inl rfl⟩)
  let A i := ch (c 0 i) (c 0 (i + 1))
  have heq : wnd (c 0) = 2 * ∑ i, A i := by
    calc _ = ∑ i, (A i + A (i + 1)) := sum_congr rfl fun i _ => two _ _ _ (hf i) (hf (i + 1))
      _ = _ := by rw [sum_add_distrib, shs A]; ring
  have one (a b : Fin 3) (h : a ≠ b) : Odd (ch a b) := by decide +revert
  have aux (s : Finset (C t)) : (∑ i ∈ s, A i) % 2 = (s.card : ℤ) % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨z, hz⟩ := one _ _ (hf i); change A i = _ at hz
      rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add_one, hz]; omega
  have h := aux univ
  simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  have := (same (Fin.last t)).symm.trans htop; omega

private lemma deg_le {t : ℕ} (i : R t) (x : C t) : (G t).degree (some (i, x)) ≤ 7 := by
  let L := univ.filter (lv i); let S : Finset (C t) := {x - 1, x + 1}
  have rsub : L.image Fin.val ⊆ {i.1 - 1, i.1, i.1 + 1} := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj; have hk := (mem_filter.mp hk).2
    simp only [mem_insert, mem_singleton]; unfold lv at hk; omega
  have rcard : L.card ≤ 3 := by
    have h := card_le_card rsub; rw [card_image_of_injective _ Fin.val_injective] at h
    exact h.trans ((card_insert_le _ _).trans (by have := card_le_two (a := i.1) (b := i.1 + 1); omega))
  have nt : (G t).neighborFinset (some (i, x)) ⊆ insert none ((L ×ˢ S).image some) := by
    rintro (none | ⟨j, y⟩) hz
    · exact mem_insert_self _ _
    · obtain ⟨hl, hn⟩ := ((G t).mem_neighborFinset _ _).mp hz
      refine mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hl⟩, ?_⟩))
      rcases hn with h | h
      · exact mem_insert_of_mem (mem_singleton.mpr h.symm)
      · exact mem_insert.mpr (.inl (eq_sub_iff_add_eq.mpr h))
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 := (card_le_card nt).trans (card_insert_le _ _)
  have h2 := card_image_le (s := L ×ˢ S) (f := some); rw [card_product] at h2
  have h3 : S.card ≤ 2 := card_le_two
  nlinarith [Nat.mul_le_mul rcard h3]

private def prot {t : ℕ} (k : R t) (b : C t) : V t → Prop
  | none => True | some (i, x) => i ≠ k ∧ x ≠ b

private def pnt {t : ℕ} (k : R t) (b : C t) : V t → Fin 2
  | none => Fin.ofNat 2 (t + 1)
  | some (i, x) => Fin.ofNat 2 (if i.1 < k.1 then (x - b).1 else i.1)

private lemma pnt_ok {t : ℕ} {k : R t} {b : C t} {u v : V t} (hu : prot k b u) (hv : prot k b v) (h : (G t).Adj u v) :
    pnt k b u ≠ pnt k b v := by
  have cap (i : R t) (x : C t) (hi : i ≠ k) (ht : i.1 = t) : pnt k b none ≠ pnt k b (some (i, x)) := by
    have hk := k.isLt; have hg : ¬i.1 < k.1 := by omega
    intro he; have := congrArg Fin.val he; simp only [pnt, hg, if_false, Fin.ofNat] at this; rw [ht] at this; omega
  have csucc {x y : C t} (hxy : x + 1 = y) (hy : y ≠ b) : (y - b).1 = (x - b).1 + 1 := by
    have heq : (x - b) + 1 = y - b := by rw [← hxy, sub_add_eq_add_sub]
    have hv := congrArg Fin.val heq; rw [Fin.val_add_one] at hv
    split at hv
    · exact (sub_ne_zero.mpr hy (Fin.ext hv.symm)).elim
    · exact hv.symm
  rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩
  · exact h.elim
  · exact cap j y hv.1 h
  · exact (cap i x hu.1 h).symm
  · obtain ⟨hl, hn⟩ := h; obtain ⟨hik, hxb⟩ := hu; obtain ⟨hjk, hyb⟩ := hv
    have hi : i.1 ≠ k.1 := fun e => hik (Fin.ext e); have hj : j.1 ≠ k.1 := fun e => hjk (Fin.ext e)
    unfold lv at hl; intro he; have hv' := congrArg Fin.val he
    by_cases hk : i.1 < k.1
    · have hj' : j.1 < k.1 := by omega
      simp only [pnt, hk, hj', if_true, Fin.ofNat] at hv'
      rcases hn with e | e
      · have := csucc e hyb; omega
      · have := csucc e hxb; omega
    · have hj' : ¬j.1 < k.1 := by omega
      simp only [pnt, hk, hj', if_false, Fin.ofNat] at hv'; omega

private lemma del_small {t : ℕ} {J : Type*} [Fintype J] (F : SimpleGraph J) (f : J → V t) (hf : Function.Injective f)
    (hadj : ∀ ⦃v w⦄, F.Adj v w → (G t).Adj (f v) (f w)) :
    ∃ E : Finset (Sym2 J), E ⊆ F.edgeFinset ∧ E.card * (t + 1) ≤ 14 * Fintype.card J ∧ (F.deleteEdges E).Colorable 2 := by
  have sfib {k : ℕ} (hk : 0 < k) (g : J → Fin k) : ∃ b, (univ.filter (g · = b)).card * k ≤ Fintype.card J := by
    obtain ⟨b, hb⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul g (n := Fintype.card J / k + 1) (by simpa using Nat.lt_mul_div_succ _ hk)
    exact ⟨b, (Nat.mul_le_mul_right k (Nat.le_of_lt_succ hb)).trans (Nat.div_mul_le_self _ _)⟩
  obtain ⟨k, hk⟩ := sfib (by omega : 0 < t + 1) fun v => (f v).elim 0 Prod.fst
  obtain ⟨b, hb⟩ := sfib (by omega : 0 < 2 * t + 3) fun v => (f v).elim 0 Prod.snd
  let B := univ.filter fun v => ¬prot k b (f v)
  let E := B.biUnion fun v => F.incidenceFinset v
  have sub : B ⊆ univ.filter (fun v => (f v).elim 0 Prod.fst = k) ∪ univ.filter (fun v => (f v).elim 0 Prod.snd = b) := fun v hv => by
    have h := (mem_filter.mp hv).2; cases hfv : f v with
    | none => exact (h (by simp [hfv, prot])).elim
    | some p =>
      simp [hfv, prot] at h; rw [mem_union, mem_filter, mem_filter]
      by_cases hi : p.1 = k
      · exact .inl ⟨mem_univ _, by rw [hfv]; exact hi⟩
      · exact .inr ⟨mem_univ _, by rw [hfv]; exact h hi⟩
  have bc : B.card * (t + 1) ≤ 2 * Fintype.card J := by
    have h1 := Nat.mul_le_mul_right (t + 1) ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.add_mul] at h1
    have h2 := (Nat.mul_le_mul_left _ (by omega : t + 1 ≤ 2 * t + 3)).trans hb
    omega
  have deg (v) (hv : v ∈ B) : F.degree v ≤ 7 := by
    have h := (mem_filter.mp hv).2; cases hfv : f v with
    | none => exact (h (by simp [hfv, prot])).elim
    | some p =>
      have hs : (F.neighborFinset v).image f ⊆ (G t).neighborFinset (some p) := by
        rintro _ hy; obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
        exact ((G t).mem_neighborFinset _ _).mpr (hfv ▸ hadj ((F.mem_neighborFinset _ _).mp hw))
      have hle := card_le_card hs
      rw [card_image_of_injective _ hf, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle.trans (deg_le p.1 p.2)
  have ec : E.card ≤ B.card * 7 := card_biUnion_le.trans <| (sum_le_sum fun v hv => (F.card_incidenceFinset_eq_degree v).le.trans (deg v hv)).trans (by simp)
  refine ⟨E, fun e he => by obtain ⟨v, _, he⟩ := mem_biUnion.mp he; exact F.incidenceFinset_subset v he,
    by nlinarith, ⟨SimpleGraph.Coloring.mk (fun v => pnt k b (f v)) fun {v w} hva => ?_⟩⟩
  obtain ⟨hvw, hout⟩ := SimpleGraph.deleteEdges_adj.mp hva
  exact pnt_ok (by by_contra hp; exact hout (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hp⟩, (F.mem_incidenceFinset _ _).mpr (F.mk'_mem_incidenceSet_left_iff.mpr hvw)⟩))
    (by by_contra hp; exact hout (mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hp⟩, (F.mem_incidenceFinset _ _).mpr (F.mk'_mem_incidenceSet_right_iff.mpr hvw)⟩)) (hadj hvw)

theorem no_lin : ¬∃ g : ℕ → ℕ, Erdos1092.IsAdmissible 2 g ∧ (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (g n : ℝ)) := by
  rintro ⟨g, hg, hbig⟩
  obtain ⟨C, hC⟩ := hbig.bound; obtain ⟨N, hN⟩ := eventually_atTop.1 hC; obtain ⟨B, hB⟩ := exists_nat_ge C
  let t := 14 * (N + B + 1); let e := (Fintype.equivFin (V t)).symm
  have hcol : ((G t).comap e).chromaticNumber ≤ 3 := hg _ _ fun H => by
    obtain ⟨E, hes, hee, hec⟩ := del_small H.coe (fun v => e v.1) (e.injective.comp Subtype.val_injective) (fun {_ _} h => H.adj_sub h)
    let m := Fintype.card H.verts; change E.card * (t + 1) ≤ 14 * m at hee
    refine ⟨E, hes, ?_, SimpleGraph.chromaticNumber_le_iff_colorable.mpr hec⟩
    change E.card ≤ g m
    by_cases hn : N ≤ m
    · have h := hN m hn; simp only [Real.norm_eq_abs, Nat.abs_cast] at h
      have hnat : m ≤ B * g m := by exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hB (by positivity))
      exact (Nat.mul_le_mul_right_iff (by omega : 0 < t + 1)).mp (by nlinarith [show 14 * B ≤ t + 1 by dsimp [t]; omega])
    · have : E.card = 0 := by by_contra hz; have := Nat.mul_le_mul_right (t + 1) (show 1 ≤ E.card by omega); omega
      simp [this]
  obtain ⟨K⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := 3)).mp hcol
  exact not3 t ⟨SimpleGraph.Coloring.mk (fun v => K (e.symm v)) fun h => K.valid (show (G t).Adj (e (e.symm _)) (e (e.symm _)) by simpa using h)⟩

end E1092

theorem OMA.solution : type_of% @Erdos1092.f_asymptotic_2 := E1092.no_lin
