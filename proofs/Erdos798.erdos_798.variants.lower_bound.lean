import FormalConjectures.ErdosProblems.«798»

/-!
Erdős–Purdy lower bound `t(n) ≫ n^(2/3)` (as recorded in Alon, Economical coverings of sets of
lattice points). Argument: take an optimal cover `S`, view it as a finset `A` of grid points. Every
grid point lies on a line through two points of `A`; let `h` be the minimal height of a difference
of two grid points on that line. Lines with `h ≤ √t` are indexed by a direction of height exactly `h`
(at most `12h` of them) and an offset coming from `A`, and hold at most `n/h+1` grid points; the other
lines are indexed by pairs of `A` and hold at most `n/(√t+1)+1` points. Hence
`n² ≤ 24 n t √t + t² (n/(√t+1)+1)`, so `n ≤ 27 t √t`, `n² ≤ (9t)³` and `n^(2/3) ≤ 9t`.

Reused from the incumbent proof: the whole counting strategy (grid embedding, line offsets, the
minimal-spacing / Nat.find choice of the relabelled direction, the dominant-coordinate injection
`p ↦ dom p / H` bounding a spaced line, height shells, short/tall split at `R = √t`, the collinearity
to offset translation, the explicit cover of the grid by itself, and Nat.sInf_mem for `t n`).
New here: shells as a biUnion of 4-point sets, card bounds via card_biUnion_le_card_mul, a
one-sided relabelling lemma used in both directions, and a natural-number final estimate
`n² ≤ (9t)³` with a short rpow step instead of the real-analytic one.
-/

open Finset

def G (n : ℕ) : Finset (ℕ × ℕ) := Icc 1 n ×ˢ Icc 1 n

def E (p : ℕ × ℕ) : ℝ × ℝ := (p.1, p.2)

def D (p q : ℕ × ℕ) : ℤ × ℤ := (q.1 - p.1, q.2 - p.2)

def ht (d : ℤ × ℤ) : ℕ := max d.1.natAbs d.2.natAbs

def o (d : ℤ × ℤ) (p : ℕ × ℕ) : ℤ := d.1 * p.2 - d.2 * p.1

def L (n : ℕ) (d : ℤ × ℤ) (b : ℤ) : Finset (ℕ × ℕ) := (G n).filter (o d · = b)

def K (n H : ℕ) (d : ℤ × ℤ) (b : ℤ) : Finset (ℕ × ℕ) :=
  if 0 < ht d ∧ ∀ p ∈ L n d b, ∀ q ∈ L n d b, p ≠ q → H ≤ ht (D p q) then L n d b else ∅

def Sh (h : ℤ) : Finset (ℤ × ℤ) := (Icc (-h) h).biUnion fun k => {(h, k), (-h, k), (k, h), (k, -h)}

theorem cG {n : ℕ} : #(G n) = n ^ 2 := by simp [G, sq]

theorem Dne {p q : ℕ × ℕ} (h : p ≠ q) : 0 < ht (D p q) := by
  simp [ht, D, Prod.ext_iff] at *; omega

theorem msh (e : ℤ × ℤ) : e ∈ Sh (ht e) := by
  simp only [Sh, ht, mem_biUnion, mem_Icc, mem_insert, mem_singleton, Prod.ext_iff, Nat.cast_max]
  by_cases h : e.2.natAbs ≤ e.1.natAbs
  · exact ⟨e.2, by omega⟩
  · exact ⟨e.1, by omega⟩

theorem shc {h : ℕ} (hh : 0 < h) : #(Sh h) ≤ 12 * h :=
  le_trans (card_biUnion_le_card_mul _ _ 4 fun _ _ => card_le_four) (by simp; omega)

theorem dv {a b H : ℕ} (hH : 0 < H) (e : a / H = b / H) : a < b + H := by
  have := Nat.div_add_mod a H; rw [e] at this
  have := Nat.div_add_mod b H; have := Nat.mod_lt a hH; omega

theorem kc {n H : ℕ} (d : ℤ × ℤ) (b : ℤ) (hH : 0 < H) : #(K n H d b) ≤ n / H + 1 := by
  rw [K]
  split_ifs with h
  · obtain ⟨h0, hs⟩ := h
    refine (card_le_card_of_injOn (t := range (n / H + 1))
      (fun p : ℕ × ℕ => (if d.2.natAbs ≤ d.1.natAbs then p.1 else p.2) / H)
      (fun p hp => ?_) fun p hp q hq e => ?_).trans (by simp)
    · simp [L, G] at hp
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by split_ifs <;> omega)))
    · by_contra hne
      have := hs p hp q hq hne
      have hp := (mem_filter.1 (mem_coe.1 hp)).2
      have hq := (mem_filter.1 (mem_coe.1 hq)).2
      unfold o at hp hq
      have := congrArg Int.natAbs
        (show d.1 * (q.2 - p.2 : ℤ) = d.2 * (q.1 - p.1) by linear_combination hq - hp)
      simp only [Int.natAbs_mul, ht, D] at *
      split_ifs at e with hc
      · have := Nat.le_of_mul_le_mul_left (this.trans_le (Nat.mul_le_mul_right _ hc)) (by omega)
        have := dv hH e; have := dv hH e.symm; omega
      · have := Nat.le_of_mul_le_mul_left
          (this.symm.trans_le (Nat.mul_le_mul_right _ (le_of_not_ge hc))) (by omega)
        have := dv hH e; have := dv hH e.symm; omega
  · simp

theorem sb {n : ℕ} {d : ℤ × ℤ} {b : ℤ} {a c x : ℕ × ℕ} (hd : 0 < ht d) (ha : a ∈ L n d b)
    (hc : c ∈ L n d b) (hx : x ∈ L n d b) : x ∈ L n (D a c) (o (D a c) a) := by
  rw [L, mem_filter] at *
  simp only [o, D, ht] at *
  refine ⟨hx.1, sub_eq_zero.1 ?_⟩
  rcases (by omega : d.1 ≠ 0 ∨ d.2 ≠ 0) with h | h <;> apply mul_left_cancel₀ h
  · linear_combination (c.1 - a.1 : ℤ) * (hx.2 - ha.2) - (x.1 - a.1 : ℤ) * (hc.2 - ha.2)
  · linear_combination (c.2 - a.2 : ℤ) * (hx.2 - ha.2) - (x.2 - a.2 : ℤ) * (hc.2 - ha.2)

theorem M {n R : ℕ} {A : Finset (ℕ × ℕ)} (hR : R ≤ n) (hA : A ⊆ G n)
    (hC : ∀ x ∈ G n, ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ o (D p q) x = o (D p q) p) :
    n ^ 2 ≤ R * (24 * n * #A) + #A * #A * (n / (R + 1) + 1) := by
  have hU : G n ⊆ (Icc 1 R).biUnion (fun h => (Sh h).biUnion fun e => (A.image (o e)).biUnion (K n h e)) ∪
      (A ×ˢ A).biUnion fun r => K n (R + 1) (D r.1 r.2) (o (D r.1 r.2) r.1) := by
    intro x hx
    obtain ⟨p, hp, q, hq, hpq, hl⟩ := hC x hx
    have hd := Dne hpq
    have hpL : p ∈ L n (D p q) (o (D p q) p) := mem_filter.2 ⟨hA hp, rfl⟩
    have hqL : q ∈ L n (D p q) (o (D p q) p) := mem_filter.2 ⟨hA hq, by simp only [o, D]; ring⟩
    have hxL : x ∈ L n (D p q) (o (D p q) p) := mem_filter.2 ⟨hx, hl⟩
    have hex : ∃ h, ∃ a ∈ L n (D p q) (o (D p q) p), ∃ c ∈ L n (D p q) (o (D p q) p),
        a ≠ c ∧ ht (D a c) = h := ⟨_, p, hpL, q, hqL, hpq, rfl⟩
    obtain ⟨a, ha, c, hc, hac, hh⟩ := Nat.find_spec hex
    have hm : ∀ y ∈ L n (D p q) (o (D p q) p), ∀ z ∈ L n (D p q) (o (D p q) p), y ≠ z →
        ht (D a c) ≤ ht (D y z) := fun y hy z hz hyz =>
      hh.trans_le (Nat.find_min' hex ⟨y, hy, z, hz, hyz, rfl⟩)
    by_cases hr : ht (D a c) ≤ R
    · have hp' := sb hd ha hc hpL
      have hq' := sb hd ha hc hqL
      refine mem_union_left _ (mem_biUnion.2 ⟨ht (D a c), mem_Icc.2 ⟨Dne hac, hr⟩, mem_biUnion.2
        ⟨_, msh _, mem_biUnion.2 ⟨_, mem_image.2 ⟨p, hp, (mem_filter.1 hp').2⟩, ?_⟩⟩⟩)
      rw [K, if_pos ⟨Dne hac, fun y hy z hz => hm y (sb (Dne hac) hp' hq' hy) z (sb (Dne hac) hp' hq' hz)⟩]
      exact sb hd ha hc hxL
    · refine mem_union_right _ (mem_biUnion.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, ?_⟩)
      dsimp only
      rw [K, if_pos ⟨hd, fun y hy z hz hyz => (not_le.1 hr).trans_le (hm y hy z hz hyz)⟩]
      exact hxL
  calc n ^ 2 = #(G n) := cG.symm
    _ ≤ _ := card_le_card hU
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := add_le_add
      (le_trans (card_biUnion_le_card_mul _ _ (24 * n * #A) fun h hh =>
        le_trans (card_biUnion_le_card_mul _ _ (#A * (n / h + 1)) fun e _ =>
          (card_biUnion_le_card_mul (A.image (o e)) (K n h e) _ fun b _ =>
            kc e b (mem_Icc.1 hh).1).trans (Nat.mul_le_mul_right _ card_image_le))
          (by nlinarith [Nat.mul_le_mul_right (#A * (n / h + 1)) (shc (mem_Icc.1 hh).1), Nat.mul_le_mul_left #A (Nat.mul_div_le n h), Nat.mul_le_mul_left #A ((mem_Icc.1 hh).2.trans hR)])) (by simp))
      (le_trans (card_biUnion_le_card_mul _ _ _ fun r _ => kc _ _ R.succ_pos) (by simp))

theorem co {p q x : ℕ × ℕ} (h : Collinear ℝ {E p, E q, E x}) : o (D p q) x = o (D p q) p := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := E p) (by simp)).1 h
  obtain ⟨r, hr⟩ := hv (E q) (by simp)
  obtain ⟨s, hs⟩ := hv (E x) (by simp)
  simp [E, Prod.ext_iff] at hr hs
  simp only [o, D]
  rify
  rw [hr.1, hr.2, hs.1, hs.2]
  ring

theorem ar {n t : ℕ} (hn : 0 < n)
    (h : n ^ 2 ≤ t.sqrt * (24 * n * t) + t * t * (n / (t.sqrt + 1) + 1)) :
    (n : ℝ) ^ (2 / 3 : ℝ) ≤ 9 * t := by
  have h1 := Nat.sqrt_le t
  have h2 := Nat.lt_succ_sqrt t
  have hk := Nat.mul_div_le n (t.sqrt + 1)
  generalize t.sqrt = s at *
  generalize n / (s + 1) = k at *
  have hN : n ≤ 27 * t * s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain rfl : t = 0 := by omega
      simp at h; omega
    rcases le_total n t with htn | htn
    · nlinarith [Nat.mul_le_mul_left t hs]
    · exact Nat.le_of_mul_le_mul_left (by nlinarith [Nat.mul_le_mul_right (t * k) h2.le, Nat.mul_le_mul_left (t * (s + 1)) hk, Nat.mul_le_mul_right t htn, Nat.mul_le_mul_left (n * t) hs]) hn
  have h3 : (n : ℝ) ^ 2 ≤ (9 * t) ^ 3 := by
    exact_mod_cast (by nlinarith [Nat.mul_le_mul hN hN, Nat.mul_le_mul_left (729 * t * t) h1] : n ^ 2 ≤ (9 * t) ^ 3)
  have h4 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (h4 ▸ h3)

theorem OMA.solution : type_of% @Erdos798.erdos_798.variants.lower_bound := by
  refine Asymptotics.IsBigO.of_bound 9 (Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
  obtain ⟨S, hS, hc⟩ : Erdos798.t n ∈ _ := Nat.sInf_mem ⟨_, _, ⟨subset_rfl, fun x hx => by
    by_cases h : x = (1, 1)
    · exact ⟨x, hx, (1, 2), ⟨1, 2, by norm_num; omega⟩, by norm_num [h], by simp [collinear_pair]⟩
    · exact ⟨x, hx, (1, 1), ⟨1, 1, by norm_num; omega⟩, h, by simp [collinear_pair]⟩⟩, rfl⟩
  classical
  obtain ⟨A, hA, rfl⟩ : ∃ A ⊆ G n, E '' ↑A = S := ⟨_, filter_subset (E · ∈ S) _, Set.ext fun x =>
    ⟨fun ⟨p, hp, h⟩ => h ▸ (mem_filter.1 hp).2, fun hx => by
      obtain ⟨i, j, h1, h2, h3, h4, rfl⟩ := hS.1 hx
      exact ⟨(i, j), mem_filter.2 ⟨by simp [G, *], hx⟩, rfl⟩⟩⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _), Nat.abs_cast, ← hc,
    Set.ncard_image_of_injective _ (f := E) fun p q h => by simp_all [E, Prod.ext_iff],
    Set.ncard_coe_finset] using ar (by omega) (M ((Nat.sqrt_le_sqrt ((card_le_card hA).trans_eq cG)).trans_eq
      (Nat.sqrt_eq' n)) hA fun x hx => by
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hpq, h⟩ := hS.2 (E x) ⟨x.1, x.2, by simp [G, E] at hx ⊢; omega⟩
    exact ⟨p, hp, q, hq, hpq ∘ congrArg E, co h⟩)
