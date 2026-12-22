import FormalConjectures.ErdosProblems.«798»

section
open Finset
open Nat (mul_le_mul_left mul_le_mul_right)

private def G (n : ℕ) := Icc 1 n ×ˢ Icc 1 n
private def E (p : ℕ × ℕ) : ℝ × ℝ := (p.1, p.2)
private def D (p q : ℕ × ℕ) : ℤ × ℤ := (q.1 - p.1, q.2 - p.2)
private def ht (d : ℤ × ℤ) := max d.1.natAbs d.2.natAbs
private def o (d : ℤ × ℤ) (p : ℕ × ℕ) : ℤ := d.1 * p.2 - d.2 * p.1
private def L (n : ℕ) (d : ℤ × ℤ) (b : ℤ) := (G n).filter (o d · = b)
private def K (n H : ℕ) (d : ℤ × ℤ) (b : ℤ) :=
  if 0 < ht d ∧ ∀ p ∈ L n d b, ∀ q ∈ L n d b, p ≠ q → H ≤ ht (D p q) then L n d b else ∅
private def Sh (h : ℤ) : Finset (ℤ × ℤ) := (Icc (-h) h).biUnion fun k => {(h, k), (-h, k), (k, h), (k, -h)}

private lemma Dne {p q : ℕ × ℕ} (h : p ≠ q) : 0 < ht (D p q) := by simp [ht, D, Prod.ext_iff] at *; omega

private lemma kc {n H : ℕ} (d : ℤ × ℤ) (b : ℤ) (hH : 0 < H) : #(K n H d b) ≤ n / H + 1 := by
  rw [K]; split_ifs with h
  · obtain ⟨h0, hs⟩ := h
    have dv {a b} (e : a / H = b / H) : a < b + H := by
      have := Nat.div_add_mod a H; rw [e] at this; have := Nat.div_add_mod b H; have := Nat.mod_lt a hH; omega
    refine (card_le_card_of_injOn (t := range (n / H + 1)) (fun p : ℕ × ℕ => (if d.2.natAbs ≤ d.1.natAbs then p.1 else p.2) / H)
      (fun p hp => by simp [L, G] at hp; exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by split_ifs <;> omega))))
      fun p hp q hq e => by
        by_contra hne; have := hs p hp q hq hne
        have hp := (mem_filter.1 (mem_coe.1 hp)).2; have hq := (mem_filter.1 (mem_coe.1 hq)).2
        unfold o at hp hq
        have hab := congrArg Int.natAbs (show d.1 * (q.2 - p.2 : ℤ) = d.2 * (q.1 - p.1) by linear_combination hq - hp)
        simp only [Int.natAbs_mul, ht, D] at *
        split_ifs at e with hc
        · have := dv e; have := dv e.symm; have := le_of_mul_le_mul_left (hab.trans_le (mul_le_mul_right _ hc)) (by omega); omega
        · have := dv e; have := dv e.symm; have := le_of_mul_le_mul_left (hab.symm.trans_le (mul_le_mul_right _ (le_of_not_ge hc))) (by omega); omega).trans (by simp)
  · simp

private lemma sb {n : ℕ} {d : ℤ × ℤ} {b : ℤ} {a c x : ℕ × ℕ} (hd : 0 < ht d) (ha : a ∈ L n d b)
    (hc : c ∈ L n d b) (hx : x ∈ L n d b) : x ∈ L n (D a c) (o (D a c) a) := by
  rw [L, mem_filter] at *; simp only [o, D, ht] at *
  refine ⟨hx.1, sub_eq_zero.1 ?_⟩
  rcases (by omega : d.1 ≠ 0 ∨ d.2 ≠ 0) with h | h <;> apply mul_left_cancel₀ h
  · linear_combination (c.1 - a.1 : ℤ) * (hx.2 - ha.2) - (x.1 - a.1 : ℤ) * (hc.2 - ha.2)
  · linear_combination (c.2 - a.2 : ℤ) * (hx.2 - ha.2) - (x.2 - a.2 : ℤ) * (hc.2 - ha.2)

private lemma M {n R : ℕ} {A : Finset (ℕ × ℕ)} (hR : R ≤ n) (hA : A ⊆ G n)
    (hC : ∀ x ∈ G n, ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ o (D p q) x = o (D p q) p) :
    n ^ 2 ≤ R * (24 * n * #A) + #A * #A * (n / (R + 1) + 1) := by
  have hU : G n ⊆ (Icc 1 R).biUnion (fun h => (Sh h).biUnion fun e => (A.image (o e)).biUnion (K n h e)) ∪
      (A ×ˢ A).biUnion fun r => K n (R + 1) (D r.1 r.2) (o (D r.1 r.2) r.1) := fun x hx => by
    obtain ⟨p, hp, q, hq, hpq, hl⟩ := hC x hx; have hd := Dne hpq
    let Lp := L n (D p q) (o (D p q) p)
    have hpL : p ∈ Lp := mem_filter.2 ⟨hA hp, rfl⟩
    have hqL : q ∈ Lp := mem_filter.2 ⟨hA hq, by simp [o, D]; ring⟩
    have hxL : x ∈ Lp := mem_filter.2 ⟨hx, hl⟩
    have hex : ∃ h, ∃ a ∈ Lp, ∃ c ∈ Lp, a ≠ c ∧ ht (D a c) = h := ⟨_, _, hpL, _, hqL, hpq, rfl⟩
    obtain ⟨a, ha, c, hc, hac, hh⟩ := Nat.find_spec hex
    let e := D a c
    have hm y (hy : y ∈ Lp) z (hz : z ∈ Lp) (hyz : y ≠ z) : ht e ≤ ht (D y z) := hh.trans_le (Nat.find_min' hex ⟨y, hy, z, hz, hyz, rfl⟩)
    by_cases hr : ht e ≤ R
    · have hp' := sb hd ha hc hpL; have hq' := sb hd ha hc hqL
      refine mem_union_left _ (mem_biUnion.2 ⟨ht e, mem_Icc.2 ⟨Dne hac, hr⟩, mem_biUnion.2
        ⟨e, by simp only [Sh, ht, mem_biUnion, mem_Icc, mem_insert, mem_singleton, Prod.ext_iff, Nat.cast_max]; exact if h : e.2.natAbs ≤ e.1.natAbs then ⟨e.2, by omega⟩ else ⟨e.1, by omega⟩,
        mem_biUnion.2 ⟨_, mem_image.2 ⟨p, hp, (mem_filter.1 hp').2⟩, ?_⟩⟩⟩)
      rw [K, if_pos ⟨Dne hac, fun y hy z hz => hm y (sb (Dne hac) hp' hq' hy) z (sb (Dne hac) hp' hq' hz)⟩]
      exact sb hd ha hc hxL
    · refine mem_union_right _ (mem_biUnion.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, ?_⟩)
      dsimp only; rw [K, if_pos ⟨hd, fun y hy z hz hyz => (not_le.1 hr).trans_le (hm y hy z hz hyz)⟩]; exact hxL
  have h1 : #(G n) = n ^ 2 := by simp [G, sq]
  refine h1 ▸ (card_le_card hU).trans ((card_union_le _ _).trans (add_le_add ?_ ((card_biUnion_le_card_mul _ _ _ fun r _ => kc _ _ R.succ_pos).trans (by simp))))
  refine (card_biUnion_le_card_mul _ _ (24 * n * #A) fun h hh => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hh
    exact (card_biUnion_le_card_mul _ _ (#A * (n / h + 1)) fun e _ =>
      (card_biUnion_le_card_mul _ _ _ fun b _ => kc e b h1).trans (mul_le_mul_right _ card_image_le)).trans
      (by have : #(Sh h) ≤ 12 * h := (card_biUnion_le_card_mul _ _ 4 fun _ _ => card_le_four).trans (by simp; omega); nlinarith [mul_le_mul_right (#A * (n / h + 1)) this, mul_le_mul_left #A (Nat.mul_div_le n h), mul_le_mul_left #A (h2.trans hR)])).trans (by simp)

theorem OMA.solution : type_of% @Erdos798.erdos_798.variants.lower_bound := by
  refine Asymptotics.IsBigO.of_bound 9 (Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
  obtain ⟨S, hS, hc⟩ : Erdos798.t n ∈ _ := Nat.sInf_mem ⟨_, _, ⟨subset_rfl, fun x hx =>
    if h : x = (1, 1) then ⟨x, hx, (1, 2), ⟨1, 2, by norm_num; omega⟩, by norm_num [h], by simp [collinear_pair]⟩
    else ⟨x, hx, (1, 1), ⟨1, 1, by norm_num; omega⟩, h, by simp [collinear_pair]⟩⟩, rfl⟩
  classical
  obtain ⟨A, hA, rfl⟩ : ∃ A ⊆ G n, E '' ↑A = S := ⟨_, filter_subset (E · ∈ S) _, Set.ext fun x =>
    ⟨fun ⟨_, hp, h⟩ => h ▸ (mem_filter.1 hp).2, fun hx => by
      obtain ⟨i, j, _, _, _, _, rfl⟩ := hS.1 hx; exact ⟨(i, j), mem_filter.2 ⟨by simp [G, *], hx⟩, rfl⟩⟩⟩
  have hM := M ((Nat.sqrt_le_sqrt ((card_le_card hA).trans_eq (by simp [G, sq]))).trans_eq (Nat.sqrt_eq' n)) hA fun x hx => by
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hpq, h⟩ := hS.2 (E x) ⟨x.1, x.2, by simp [G, E] at hx ⊢; omega⟩
    refine ⟨p, hp, q, hq, hpq ∘ congrArg E, ?_⟩
    obtain ⟨_, hv⟩ := (collinear_iff_of_mem (p₀ := E p) (by simp)).1 h
    obtain ⟨_, hr⟩ := hv (E q) (by simp); obtain ⟨_, hs⟩ := hv (E x) (by simp)
    simp [E, Prod.ext_iff] at hr hs; simp only [o, D]; rify; rw [hr.1, hr.2, hs.1, hs.2]; ring
  have htA : Erdos798.t n = #A := by
    rw [← hc, Set.ncard_image_of_injective _ fun _ _ h => by simp_all [E, Prod.ext_iff], Set.ncard_coe_finset]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast, htA]
  set t := #A; have h1 := Nat.sqrt_le t; have h2 := Nat.lt_succ_sqrt t; have hk := Nat.mul_div_le n (t.sqrt + 1)
  generalize t.sqrt = s at *; generalize n / (s + 1) = k at *
  have hN : n ≤ 27 * t * s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have ht0 : t = 0 := by omega
      simp [ht0] at hM; nlinarith
    rcases le_total n t with htn | htn
    · nlinarith [mul_le_mul_left t hs]
    · exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_right (t * k) h2.le, mul_le_mul_left (t * (s + 1)) hk, mul_le_mul_right t htn, mul_le_mul_left (n * t) hs]) (by omega)
  have h3 : (n : ℝ) ^ 2 ≤ (9 * t) ^ 3 := by exact_mod_cast (by nlinarith [Nat.mul_le_mul hN hN, mul_le_mul_left (729 * t * t) h1] : n ^ 2 ≤ (9 * t) ^ 3)
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) ((show ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num).trans_le h3)

end
