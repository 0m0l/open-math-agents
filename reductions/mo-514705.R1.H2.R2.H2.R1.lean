import OMAReductions.R_mo_514705_R1_H2_R2
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H2.R1 of step mo-514705.R1.H2.R2.H2
-- Credit: @bigdegenenergy
-- The pair criterion (`face_nonneg`, `pair_excess_nonneg`) is taken from mo-514705.R1.H2.R1.

/-!
# Codimension four of the weighted union-closed inequality

Let `m` be the degree and `n` the size of the ground set, which is a member of `F`.
This file proves the inequality for `n ≤ m + 4`, for arbitrary natural coefficients on the
`m`-subsets (`codim_four`). The residual cases are `n = m + 5` and `n ≥ m + 6`.

Pass to complements: `D` is closed under intersection and contains the empty set. An `m`-subset `B`
sees only the members of `D` inside `Q = Bᶜ`, and `Q` has at most four points. The point `k` is good
at `B` if at least half of the members of `D` inside `Q` avoid `k`.

* If each member of `D` through `k` has at least four points, then `k` is good at every `B`.
* Otherwise each point is in a member with at most three points. If each member through `k` has
  at least three points, then `k` is good at every `B`.
* Otherwise each point is in a member with at most two points. If `{j}` and `{k, j}` are in `D`
  and `{k}` is not, then `k` is good at every `B`.
* Otherwise the sum of the excesses over all points outside `B` is nonnegative at every `B`.

The local claims concern intersection-closed families on four points. A pruned search over all
such families, coded as 16-bit numbers, checks them in the kernel (`go_ok`).

In every codimension the first two steps hold with `n - m` in place of four (`level`). So in
the residual cases each point is missed by a member with at least `m + 2` points. The residual
cases also exclude a point or a pair of points that can always be adjoined.

For `n = m + 5` the method cannot extend to arbitrary coefficients, so the product form of the
weights must be used.

The residual case `n ≥ m + 6` contains the general problem and remains open.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H2_R1

open Finset

private def bt (N s : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight N s) 1) 1
private theorem bt_eq (N s : ℕ) : bt N s = Nat.testBit N s := by
  have h : bt N s = decide ((N >>> s) &&& 1 = 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨Nat.eq_of_beq_eq_true, fun h => (congrArg (Nat.beq · 1) h).trans rfl⟩
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
private def pc (d : ℕ) : ℕ := (bt d 0).toNat + (bt d 1).toNat + (bt d 2).toNat + (bt d 3).toNat
private def all16 (p : ℕ → Bool) : Bool := (List.range 16).all p
private def all4 (p : ℕ → Bool) : Bool := (List.range 4).all p
private def cov (c N : ℕ) : Bool := all16 fun s => !bt N s || all4 fun i => !bt s i ||
  (List.range 16).any fun d => bt N d && (bt d i && Nat.ble (pc d) c)
private def big (c N i : ℕ) : Bool := all16 fun s => !(bt N s && bt s i) || Nat.ble c (pc s)
private def pend (N i : ℕ) : Bool := !bt N (1 <<< i) && all16 fun s => !(bt N s && bt s i) ||
  (List.range 4).any fun j => j != i && (bt s j && (bt N (1 <<< j) && bt N (1 <<< i ||| 1 <<< j)))
private def nopend (N : ℕ) : Bool := all4 fun i => all4 fun j => i == j || (!bt N (1 <<< j) || (!bt N (1 <<< i ||| 1 <<< j) || bt N (1 <<< i)))
private def sub0 (t a : ℕ) : ℕ := bif Nat.beq a 0 then 0 else t - a
private def fine (N t i a : ℕ) : Bool := Nat.ble (a + a) t || !(big 4 N i || (big 3 N i && cov 3 N) || (pend N i && cov 2 N))
private def good (N t a b c d : ℕ) : Bool :=
  (fine N t 0 a && (fine N t 1 b && (fine N t 2 c && fine N t 3 d))) &&
   (Nat.ble (a + b + c + d) (sub0 t a + sub0 t b + sub0 t c + sub0 t d) || !(cov 2 N && nopend N))
private def ok (N s : ℕ) : Bool := (List.range s).all fun t => !bt N t || bt N (s &&& t)
private def force (n : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (k 0) (fun m _ => k (m + 1)) n
private def go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, N, t, a, b, c, d => good N t a b c d
  | f + 1, s, N, t, a, b, c, d => go f (s + 1) N t a b c d &&
      (!ok N s || force (N + 2 ^ s) fun M => go f (s + 1) M (t + 1) (a + (bt s 0).toNat)
        (b + (bt s 1).toNat) (c + (bt s 2).toNat) (d + (bt s 3).toNat))
set_option maxRecDepth 100000 in
private theorem go_ok : go 15 1 1 1 0 0 0 0 = true := by decide +kernel

private theorem force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := by
  cases n <;> rfl

private def cnt (N s : ℕ) (q : ℕ → Bool) : ℕ := (List.range s).countP fun r => bt N r && q r

private theorem cnt_succ (N s : ℕ) (q : ℕ → Bool) : cnt N (s + 1) q = cnt N s q + (bt N s && q s).toNat := by
  simp only [cnt, List.range_succ, List.countP_append, List.countP_singleton]
  cases (bt N s && q s) <;> rfl

private theorem go_complete (N : ℕ) (hc : ∀ s t, t < s → s < 16 → N.testBit s = true → N.testBit t = true →
    N.testBit (s &&& t) = true) :
    ∀ f s, f + s = 16 → go f s (N % 2 ^ s) (cnt N s fun _ => true) (cnt N s fun r => bt r 0)
      (cnt N s fun r => bt r 1) (cnt N s fun r => bt r 2) (cnt N s fun r => bt r 3) = true →
      good (N % 2 ^ 16) (cnt N 16 fun _ => true) (cnt N 16 fun r => bt r 0)
      (cnt N 16 fun r => bt r 1) (cnt N 16 fun r => bt r 2) (cnt N 16 fun r => bt r 3) = true := by
  intro f
  induction f with
  | zero =>
    intro s hs h
    obtain rfl : s = 16 := by omega
    exact h
  | succ f ih =>
    intro s hs h
    rw [go, Bool.and_eq_true, Bool.or_eq_true, force_eq] at h
    apply ih (s + 1) (by omega)
    have hm : N % 2 ^ (s + 1) = N % 2 ^ s + 2 ^ s * (N.testBit s).toNat := by
      rw [Nat.mod_pow_succ, Nat.toNat_testBit]
    rw [hm]
    simp only [cnt_succ]
    by_cases hb : N.testBit s = true
    · have hk : ok (N % 2 ^ s) s = true := by
        rw [ok, List.all_eq_true]
        intro t ht
        have ht' := List.mem_range.mp ht
        have hlt : s &&& t < s := lt_of_le_of_lt Nat.and_le_right ht'
        by_cases h2 : N.testBit t = true
        · simp [bt_eq, Nat.testBit_mod_two_pow, hlt, hc s t ht' (by omega) hb h2]
        · simp [bt_eq, Nat.testBit_mod_two_pow, h2]
      have := h.2
      rw [hk] at this
      have hb' : bt N s = true := by rw [bt_eq]; exact hb
      simpa [hb, hb'] using this
    · have hb' : bt N s = false := by rw [bt_eq]; simpa using hb
      simpa [hb, hb'] using h.1

private theorem good_of_closed (N : ℕ) (h0 : N.testBit 0 = true) (hN : N < 2 ^ 16)
    (hc : ∀ s t, s < 16 → t < 16 → N.testBit s = true → N.testBit t = true →
    N.testBit (s &&& t) = true) : good N (cnt N 16 fun _ => true) (cnt N 16 fun r => bt r 0)
      (cnt N 16 fun r => bt r 1) (cnt N 16 fun r => bt r 2) (cnt N 16 fun r => bt r 3) = true := by
  have h := go_complete N (fun s t h1 h2 => hc s t h2 (by omega)) 15 1 rfl (by
    have : N % 2 ^ 1 = 1 := by
      rw [Nat.testBit_zero] at h0
      simpa using h0
    have hb : bt N 0 = true := by rw [bt_eq]; exact h0
    rw [this]
    simp only [cnt_succ, hb]
    exact go_ok)
  rwa [Nat.mod_eq_of_lt hN] at h

/-! bridge -/
private def dec (s : ℕ) : Finset (Fin 4) := univ.filter fun i => s.testBit i = true
private theorem dec_and (s t : ℕ) : dec (s &&& t) = dec s ∩ dec t := by
  ext i; simp [dec]
private theorem dec_inj : ∀ s ∈ range 16, ∀ t ∈ range 16, dec s = dec t → s = t := by decide +kernel
private theorem dec_surj : ∀ T : Finset (Fin 4), ∃ s < 16, dec s = T := by decide +kernel
private theorem dec_card : ∀ s < 16, (dec s).card = pc s := by decide +kernel
private theorem dec_single : ∀ i : Fin 4, dec (1 <<< i.1) = {i} := by decide +kernel
private theorem dec_pair : ∀ i j : Fin 4, dec (1 <<< i.1 ||| 1 <<< j.1) = {i, j} := by decide +kernel
private theorem shift_lt : ∀ i j : Fin 4, 1 <<< i.1 < 16 ∧ (1 <<< i.1 ||| 1 <<< j.1) < 16 := by decide +kernel
private theorem mem_dec {s : ℕ} {i : Fin 4} : i ∈ dec s ↔ bt s i = true := by simp [dec, bt_eq]

private theorem code (G : Finset (Finset (Fin 4))) : ∃ N < 2 ^ 16, ∀ s < 16, (bt N s = true ↔ dec s ∈ G) := by
  refine ⟨Nat.ofBits (fun s : Fin 16 => decide (dec s ∈ G)), Nat.ofBits_lt_two_pow _, fun s hs => ?_⟩
  rw [bt_eq, Nat.testBit_ofBits_lt _ _ hs, decide_eq_true_eq]

private theorem count (G : Finset (Finset (Fin 4))) (N : ℕ) (hN : ∀ s < 16, (bt N s = true ↔ dec s ∈ G))
    (p : Finset (Fin 4) → Prop) [DecidablePred p] (q : ℕ → Bool) (hq : ∀ s < 16, (q s = true ↔ p (dec s))) :
    (G.filter p).card = cnt N 16 q := by
  have e : G.filter p = ((range 16).filter fun s => (bt N s && q s) = true).image dec := by
    ext T
    obtain ⟨s, hs, rfl⟩ := dec_surj T
    simp only [mem_filter, mem_image, mem_range, Bool.and_eq_true]
    constructor
    · intro h; exact ⟨s, ⟨hs, (hN s hs).mpr h.1, (hq s hs).mpr h.2⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h⟩, e⟩
      rw [← e]
      exact ⟨(hN t ht).mp h.1, (hq t ht).mp h.2⟩
  rw [e, card_image_of_injOn]
  · rw [cnt, List.countP_eq_length_filter]
    simp only [Finset.card, Finset.range, Finset.filter, Multiset.range, Multiset.filter_coe, Multiset.coe_card, Bool.decide_eq_true]
  · intro s hs t ht h
    exact dec_inj s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 h

private def cd (G : Finset (Finset (Fin 4))) (i : Fin 4) : Prop := ∃ T ∈ G, i ∈ T

open Classical in
private theorem local_main (G : Finset (Finset (Fin 4))) (h0 : ∅ ∈ G) (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G) :
    (∀ i, ((∀ T ∈ G, i ∈ T → 4 ≤ T.card) ∨
        ((∀ T ∈ G, i ∈ T → 3 ≤ T.card) ∧ ∀ T ∈ G, ∀ p ∈ T, ∃ D ∈ G, p ∈ D ∧ D.card ≤ 3) ∨
        (({i} ∉ G ∧ ∀ T ∈ G, i ∈ T → ∃ j, j ≠ i ∧ j ∈ T ∧ {j} ∈ G ∧ {i, j} ∈ G) ∧
          ∀ T ∈ G, ∀ p ∈ T, ∃ D ∈ G, p ∈ D ∧ D.card ≤ 2)) →
      (G.filter (i ∈ ·)).card ≤ (G.filter (i ∉ ·)).card) ∧
    ((∀ T ∈ G, ∀ p ∈ T, ∃ D ∈ G, p ∈ D ∧ D.card ≤ 2) →
      (∀ i j, i ≠ j → {j} ∈ G → {i, j} ∈ G → {i} ∈ G) →
      ∑ i, (G.filter (i ∈ ·)).card ≤ ∑ i, if cd G i then (G.filter (i ∉ ·)).card else 0) := by
  obtain ⟨N, hlt, mem⟩ := code G
  have hgood := good_of_closed N (by
      rw [← bt_eq, mem 0 (by norm_num)]
      have : dec 0 = ∅ := by simp [dec]
      rwa [this]) hlt (by
    intro s t hs ht h1 h2
    have hst : s &&& t < 16 := lt_of_le_of_lt Nat.and_le_left hs
    rw [← bt_eq] at h1 h2 ⊢
    rw [mem _ hst, dec_and]
    exact hG _ ((mem s hs).mp h1) _ ((mem t ht).mp h2))
  have hhi (i : Fin 4) : (G.filter (i ∈ ·)).card = cnt N 16 fun r => bt r i :=
    count G N mem (i ∈ ·) _ (fun s _ => mem_dec.symm)
  have htot : G.card = cnt N 16 fun _ => true := by
    have := count G N mem (fun _ => True) (fun _ => true) (by simp)
    simpa using this
  have hlo (i : Fin 4) : (G.filter (i ∈ ·)).card + (G.filter (i ∉ ·)).card = G.card :=
    card_filter_add_card_filter_not _
  have hcov (c : ℕ) (h : ∀ T ∈ G, ∀ p ∈ T, ∃ D ∈ G, p ∈ D ∧ D.card ≤ c) : cov c N = true := by
    simp only [cov, all16, all4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, Bool.and_eq_true, Nat.ble_eq]
    intro s hs
    by_cases hb : bt N s = true
    · right
      intro i hi
      by_cases hi' : bt s i = true
      · right
        obtain ⟨D, hD, h1, h2⟩ := h _ ((mem s hs).mp hb) ⟨i, hi⟩ (mem_dec.mpr hi')
        obtain ⟨d, hd, rfl⟩ := dec_surj D
        exact ⟨d, hd, (mem d hd).mpr hD, mem_dec.mp h1, by rwa [← dec_card d hd]⟩
      · exact Or.inl (Bool.eq_false_iff.mpr hi')
    · exact Or.inl (Bool.eq_false_iff.mpr hb)
  have hbig (c : ℕ) (i : Fin 4) (h : ∀ T ∈ G, i ∈ T → c ≤ T.card) : big c N i = true := by
    simp only [big, all16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq]
    intro s hs
    by_cases hb : (bt N s && bt s i) = true
    · right
      rw [Bool.and_eq_true] at hb
      rw [← dec_card s hs]
      exact h _ ((mem s hs).mp hb.1) (mem_dec.mpr hb.2)
    · exact Or.inl (Bool.eq_false_iff.mpr hb)
  rw [good, Bool.and_eq_true] at hgood
  obtain ⟨g1, g2⟩ := hgood
  have g1' : ∀ i : Fin 4, fine N (cnt N 16 fun _ => true) i (cnt N 16 fun r => bt r i) = true := by
    simp only [Bool.and_eq_true] at g1
    intro i
    fin_cases i
    exacts [g1.1, g1.2.1, g1.2.2.1, g1.2.2.2]
  constructor
  · intro i h
    have g := g1' i
    have key : (big 4 N i || (big 3 N i && cov 3 N) || (pend N i && cov 2 N)) = true := by
      rcases h with h | ⟨h, h'⟩ | ⟨⟨h1, h2⟩, h'⟩
      · simp [hbig 4 i h]
      · simp [hbig 3 i h, hcov 3 h']
      · have : pend N i = true := by
          simp only [pend, all16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
            List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
          constructor
          · rw [← Bool.not_eq_true, mem _ (shift_lt i i).1, dec_single]; exact h1
          intro s hs
          by_cases hb : (bt N s && bt s i) = true
          · right
            rw [Bool.and_eq_true] at hb
            obtain ⟨j, hj, h3, h4, h5⟩ := h2 _ ((mem s hs).mp hb.1) (mem_dec.mpr hb.2)
            refine ⟨j.1, j.2, fun e => hj (Fin.ext e), mem_dec.mp h3, ?_, ?_⟩
            · rw [mem _ (shift_lt j j).1, dec_single]; exact h4
            · rw [mem _ (shift_lt i j).2, dec_pair]; exact h5
          · exact Or.inl (Bool.eq_false_iff.mpr hb)
        simp [this, hcov 2 h']
    rw [fine, key, ← hhi, ← htot] at g
    have g' : (G.filter (i ∈ ·)).card + (G.filter (i ∈ ·)).card ≤ G.card := by simpa using g
    have := hlo i
    omega
  · intro h h'
    have hn : nopend N = true := by
      simp only [nopend, all4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      intro i hi j hj
      have := h' ⟨i, hi⟩ ⟨j, hj⟩
      rw [← dec_pair, ← dec_single, ← dec_single, ← mem _ (shift_lt ⟨j, hj⟩ ⟨j, hj⟩).1, ← mem _ (shift_lt _ _).2,
        ← mem _ (shift_lt ⟨i, hi⟩ ⟨i, hi⟩).1] at this
      by_cases e : i = j
      · exact Or.inl e
      · right
        have := this (by simpa using e)
        simp only at this
        rw [← Bool.not_eq_true, ← Bool.not_eq_true]
        tauto
    rw [hcov 2 h, hn] at g2
    have hp (i : Fin 4) : (if cd G i then (G.filter (i ∉ ·)).card else 0) =
        sub0 (cnt N 16 fun _ => true) (cnt N 16 fun r => bt r i) := by
      rw [← hhi, ← htot, sub0]
      by_cases hc : cd G i
      · obtain ⟨T, hT, hi⟩ := hc
        have hpos : 0 < (G.filter (i ∈ ·)).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hT, hi⟩⟩
        have hb : Nat.beq (G.filter (i ∈ ·)).card 0 = false := by
          rw [Bool.eq_false_iff]
          intro e
          have := Nat.eq_of_beq_eq_true e
          omega
        rw [if_pos ⟨T, hT, hi⟩, hb, cond_false]
        have := hlo i
        omega
      · have hz : (G.filter (i ∈ ·)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          exact fun T hT hi => hc ⟨T, hT, hi⟩
        rw [if_neg hc, hz]
        rfl
    simp only [hp, hhi, Fin.sum_univ_four]
    simpa using g2

/-! From a family on a finite type to a family on four points -/

private theorem transfer {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (Q : Finset α) (hQ : Q.card ≤ 4) :
    (∀ k ∈ Q, ((∀ T ∈ D, k ∈ T → 4 ≤ T.card) ∨
        ((∀ T ∈ D, k ∈ T → 3 ≤ T.card) ∧ ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ 3) ∨
        (({k} ∉ D ∧ ∃ j, j ≠ k ∧ {j} ∈ D ∧ {k, j} ∈ D) ∧ ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ 2)) →
      (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card) ∧
    ((∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ 2) →
      (∀ k j, k ≠ j → {j} ∈ D → {k, j} ∈ D → {k} ∈ D) →
      ∑ k ∈ Q, (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤
        ∑ k ∈ Q, (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card) := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : α → Fin 4, Set.InjOn φ Q := by
    refine ⟨fun x => if h : x ∈ Q then Fin.castLE hQ (Q.equivFin ⟨x, h⟩) else 0, ?_⟩
    intro x hx y hy h
    have hx' : x ∈ Q := hx
    have hy' : y ∈ Q := hy
    simp only [hx', hy', dif_pos] at h
    have := Q.equivFin.injective (Fin.castLE_injective hQ h)
    exact congrArg Subtype.val this
  have hmemφ {T : Finset α} (hT : T ⊆ Q) {k : α} (hk : k ∈ Q) : φ k ∈ T.image φ ↔ k ∈ T := by
    constructor
    · intro h
      obtain ⟨x, hx, e⟩ := mem_image.mp h
      exact hφ (hT hx) hk e ▸ hx
    · exact mem_image_of_mem φ
  have hinj {S T : Finset α} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : S.image φ = T.image φ) : S = T := by
    ext x
    constructor
    · intro hx; exact (hmemφ hT (hS hx)).mp (h ▸ mem_image_of_mem φ hx)
    · intro hx; exact (hmemφ hS (hT hx)).mp (h ▸ mem_image_of_mem φ hx)
  have hcard {T : Finset α} (hT : T ⊆ Q) : (T.image φ).card = T.card :=
    card_image_of_injOn (hφ.mono (by exact_mod_cast hT))
  let G : Finset (Finset (Fin 4)) := (D.filter (· ⊆ Q)).image (fun T => T.image φ)
  have memG (T : Finset (Fin 4)) : T ∈ G ↔ ∃ S ∈ D, S ⊆ Q ∧ S.image φ = T := by
    simp [G, and_assoc]
  have hin {S : Finset α} (h : S ∈ D) (h' : S ⊆ Q) : S.image φ ∈ G := (memG _).mpr ⟨S, h, h', rfl⟩
  have hG0 : ∅ ∈ G := (memG _).mpr ⟨∅, h0, empty_subset _, image_empty _⟩
  have hGc : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G := by
    intro S hS T hT
    obtain ⟨S, h1, h2, rfl⟩ := (memG _).mp hS
    obtain ⟨T, h3, h4, rfl⟩ := (memG _).mp hT
    refine (memG _).mpr ⟨S ∩ T, hD _ h1 _ h3, inter_subset_left.trans h2, ?_⟩
    ext i
    simp only [mem_image, mem_inter]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, ⟨x, hx', rfl⟩⟩
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      have := hφ (h4 hy) (h2 hx) e
      exact ⟨x, ⟨hx, this ▸ hy⟩, rfl⟩
  have ca (k : α) (hk : k ∈ Q) : (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card = (G.filter (φ k ∈ ·)).card := by
    have : G.filter (φ k ∈ ·) = (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).image (fun T => T.image φ) := by
      ext T
      simp only [mem_filter, memG]
      constructor
      · rintro ⟨⟨S, h1, h2, rfl⟩, h3⟩
        exact mem_image.mpr ⟨S, mem_filter.mpr ⟨h1, h2, (hmemφ h2 hk).mp h3⟩, rfl⟩
      · intro h
        obtain ⟨S, hS, rfl⟩ := mem_image.mp h
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp hS
        exact ⟨⟨S, h1, h2, rfl⟩, (hmemφ h2 hk).mpr h3⟩
    rw [this, card_image_of_injOn]
    intro S hS T hT h
    exact hinj (mem_filter.mp hS).2.1 (mem_filter.mp hT).2.1 h
  have cb (k : α) (hk : k ∈ Q) : (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card = (G.filter (φ k ∉ ·)).card := by
    have : G.filter (φ k ∉ ·) = (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).image (fun T => T.image φ) := by
      ext T
      simp only [mem_filter, memG]
      constructor
      · rintro ⟨⟨S, h1, h2, rfl⟩, h3⟩
        exact mem_image.mpr ⟨S, mem_filter.mpr ⟨h1, h2, fun h => h3 ((hmemφ h2 hk).mpr h)⟩, rfl⟩
      · intro h
        obtain ⟨S, hS, rfl⟩ := mem_image.mp h
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp hS
        exact ⟨⟨S, h1, h2, rfl⟩, fun h => h3 ((hmemφ h2 hk).mp h)⟩
    rw [this, card_image_of_injOn]
    intro S hS T hT h
    exact hinj (mem_filter.mp hS).2.1 (mem_filter.mp hT).2.1 h
  have hcov (c : ℕ) (h : ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ c) :
      ∀ T ∈ G, ∀ p ∈ T, ∃ E ∈ G, p ∈ E ∧ E.card ≤ c := by
    intro T hT p hp
    obtain ⟨S, h1, h2, rfl⟩ := (memG _).mp hT
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨E, h3, h4, h5⟩ := h x
    have hs : S ∩ E ⊆ Q := inter_subset_left.trans h2
    refine ⟨_, hin (hD _ h1 _ h3) hs, mem_image_of_mem φ (mem_inter.mpr ⟨hx, h4⟩), ?_⟩
    rw [hcard hs]
    exact (card_le_card inter_subset_right).trans h5
  have hbig (c : ℕ) (k : α) (hk : k ∈ Q) (h : ∀ T ∈ D, k ∈ T → c ≤ T.card) :
      ∀ T ∈ G, φ k ∈ T → c ≤ T.card := by
    intro T hT hp
    obtain ⟨S, h1, h2, rfl⟩ := (memG _).mp hT
    rw [hcard h2]
    exact h S h1 ((hmemφ h2 hk).mp hp)
  have hsing {k : α} (hk : k ∈ Q) : {φ k} ∈ G ↔ {k} ∈ D := by
    constructor
    · intro h
      obtain ⟨S, h1, h2, h3⟩ := (memG _).mp h
      have : S = {k} := hinj h2 (singleton_subset_iff.mpr hk) (by rw [h3, image_singleton])
      exact this ▸ h1
    · intro h
      have := hin h (singleton_subset_iff.mpr hk)
      rwa [image_singleton] at this
  have hpair {k j : α} (hk : k ∈ Q) (hj : j ∈ Q) : {φ k, φ j} ∈ G ↔ {k, j} ∈ D := by
    have hs : ({k, j} : Finset α) ⊆ Q := insert_subset hk (singleton_subset_iff.mpr hj)
    have e : ({k, j} : Finset α).image φ = {φ k, φ j} := by rw [image_insert, image_singleton]
    constructor
    · intro h
      obtain ⟨S, h1, h2, h3⟩ := (memG _).mp h
      exact hinj h2 hs (h3.trans e.symm) ▸ h1
    · intro h
      exact e ▸ hin h hs
  obtain ⟨m1, m2⟩ := local_main G hG0 hGc
  constructor
  · intro k hk h
    rw [ca k hk, cb k hk]
    apply m1
    rcases h with h | ⟨h, h'⟩ | ⟨⟨h1, j, hj, h2, h3⟩, h'⟩
    · exact Or.inl (hbig 4 k hk h)
    · exact Or.inr (Or.inl ⟨hbig 3 k hk h, hcov 3 h'⟩)
    · refine Or.inr (Or.inr ⟨⟨fun h => h1 ((hsing hk).mp h), ?_⟩, hcov 2 h'⟩)
      intro T hT hp
      obtain ⟨S, h4, h5, rfl⟩ := (memG _).mp hT
      have hkS := (hmemφ h5 hk).mp hp
      have hjS : j ∈ S := by
        by_contra hjS
        apply h1
        have := hD _ h3 _ h4
        rwa [insert_inter_of_mem hkS, singleton_inter_of_notMem hjS, insert_empty_eq] at this
      have hjQ := h5 hjS
      exact ⟨φ j, fun e => hj (hφ hjQ hk e), mem_image_of_mem φ hjS, (hsing hjQ).mpr h2,
        (hpair hk hjQ).mpr h3⟩
  · intro h h'
    have m := m2 (hcov 2 h) (by
      intro i j hij hj hp
      obtain ⟨S, h1, h2, h3⟩ := (memG _).mp hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (h3 ▸ mem_insert_self i {j} : i ∈ S.image φ)
      obtain ⟨y, hy, rfl⟩ := mem_image.mp (h3 ▸ mem_insert_of_mem (mem_singleton_self j) : j ∈ S.image φ)
      have hx := h2 hx
      have hy := h2 hy
      exact (hsing hx).mpr (h' x y (fun e => hij (e ▸ rfl)) ((hsing hy).mp hj) ((hpair hx hy).mp hp)))
    rw [sum_congr rfl ca, sum_congr rfl cb,
      ← sum_image (f := fun i => (G.filter (i ∈ ·)).card) hφ, ← sum_image (f := fun i => (G.filter (i ∉ ·)).card) hφ]
    refine (sum_le_sum_of_subset (subset_univ _)).trans (m.trans ?_)
    rw [← sum_filter]
    apply sum_le_sum_of_subset
    intro i hi
    obtain ⟨T, hT, hiT⟩ := (mem_filter.mp hi).2
    obtain ⟨S, h1, h2, rfl⟩ := (memG _).mp hT
    exact image_subset_image h2 hiT

private theorem sum_out {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℕ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  have e : (F.filter fun A => k ∉ A ∧ B ⊆ A) = F.filter fun A => Aᶜ ⊆ Bᶜ ∧ k ∈ Aᶜ := by
    ext A
    simp only [mem_filter, compl_subset_compl, mem_compl]
    tauto
  rw [e]
  split_ifs with h
  · rfl
  · rw [filter_eq_empty_iff.mpr, card_empty, zero_mul]
    intro A _ h'
    exact h (h'.1 h'.2)

private theorem sum_in {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℕ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ (A.erase k).powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A.erase k then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  split_ifs with h
  · congr 2
    ext A
    rw [mem_compl] at h
    simp only [mem_filter, compl_subset_compl, mem_compl, subset_erase, not_not]
    tauto
  · rw [filter_eq_empty_iff.mpr, card_empty, zero_mul]
    intro A _ h'
    exact h (mem_compl.mpr (subset_erase.mp h'.2).2)

/-- Codimension at most four, with arbitrary natural coefficients on the layer. -/
private theorem codim_four {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ)
    (hmn : m < n) (hn : n ≤ m + 4) (hU : univ ∈ F) (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  simp only [sum_out, sum_in]
  set D := F.image compl with hDdef
  have h0 : ∅ ∈ D := mem_image.mpr ⟨univ, hU, compl_univ⟩
  have hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D := by
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A ∪ B, hF A hA B hB, compl_union A B⟩
  have hQ (B : Finset (Fin n)) (hB : B ∈ (univ : Finset (Fin n)).powersetCard m) : Bᶜ.card ≤ 4 := by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hB).2]
    omega
  have uniform (k : Fin n) (h : (∀ T ∈ D, k ∈ T → 4 ≤ T.card) ∨
        ((∀ T ∈ D, k ∈ T → 3 ≤ T.card) ∧ ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ 3) ∨
        (({k} ∉ D ∧ ∃ j, j ≠ k ∧ {j} ∈ D ∧ {k, j} ∈ D) ∧ ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ 2)) :
      ∃ k : Fin n, (∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (D.filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card * c B else 0) ≤
        ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (D.filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card * c B else 0 := by
    refine ⟨k, sum_le_sum fun B hB => ?_⟩
    split_ifs with hk
    · exact Nat.mul_le_mul_right _ ((transfer D h0 hD Bᶜ (hQ B hB)).1 k hk h)
    · exact le_rfl
  by_cases h1 : ∃ k, ∀ T ∈ D, k ∈ T → 4 ≤ T.card
  · obtain ⟨k, hk⟩ := h1
    exact uniform k (Or.inl hk)
  have c3 : ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ 3 := by
    push Not at h1
    intro p
    obtain ⟨T, a, b, d⟩ := h1 p
    exact ⟨T, a, b, by omega⟩
  by_cases h2 : ∃ k, ∀ T ∈ D, k ∈ T → 3 ≤ T.card
  · obtain ⟨k, hk⟩ := h2
    exact uniform k (Or.inr (Or.inl ⟨hk, c3⟩))
  have c2 : ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ 2 := by
    push Not at h2
    intro p
    obtain ⟨T, a, b, d⟩ := h2 p
    exact ⟨T, a, b, by omega⟩
  by_cases h3 : ∃ k, {k} ∉ D ∧ ∃ j, j ≠ k ∧ {j} ∈ D ∧ {k, j} ∈ D
  · obtain ⟨k, hk⟩ := h3
    exact uniform k (Or.inr (Or.inr ⟨hk, c2⟩))
  have np : ∀ k j, k ≠ j → {j} ∈ D → {k, j} ∈ D → {k} ∈ D := by
    intro k j hkj hj hp
    by_contra hk
    exact h3 ⟨k, hk, j, hkj.symm, hj, hp⟩
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨k, _, hk⟩ := exists_le_of_sum_le hne (f := fun k : Fin n =>
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (D.filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card * c B else 0) (g := fun k : Fin n =>
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (D.filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card * c B else 0) (by
    rw [sum_comm, sum_comm (s := univ)]
    refine sum_le_sum fun B hB => ?_
    rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, ← sum_mul]
    exact Nat.mul_le_mul_right _ ((transfer D h0 hD Bᶜ (hQ B hB)).2 c2 np))
  exact ⟨k, hk⟩

/-! General codimension: a point is missed by a member with at least `m + 2` points -/

private theorem level_one {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D) (Q : Finset α)
    (k : α) (h : ∀ T ∈ D, k ∈ T → Q.card ≤ T.card) :
    (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
  have h1 : (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ 1 := by
    rw [← card_singleton Q]
    apply card_le_card
    intro T hT
    obtain ⟨a, b, d⟩ := mem_filter.mp hT
    exact mem_singleton.mpr (eq_of_subset_of_card_le b (h T a d))
  exact h1.trans (card_pos.mpr ⟨∅, mem_filter.mpr ⟨h0, empty_subset _, notMem_empty k⟩⟩)

private theorem level_two {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (Q : Finset α)
    (k : α) (h : ∀ T ∈ D, k ∈ T → Q.card ≤ T.card + 1)
    (hc : ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card < Q.card) :
    (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
  have hz : ∅ ∈ D.filter (fun T => T ⊆ Q ∧ k ∉ T) :=
    mem_filter.mpr ⟨h0, empty_subset _, notMem_empty k⟩
  have uniq (S T : Finset α) (hS : S ∈ D) (hT : T ∈ D) (hSQ : S ⊆ Q) (hTQ : T ⊆ Q) (kS : k ∈ S)
      (kT : k ∈ T) (nS : S ≠ Q) (nT : T ≠ Q) : S = T := by
    have h1 := h _ (hD S hS T hT) (mem_inter.mpr ⟨kS, kT⟩)
    have h2 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSQ, nS⟩)
    have h3 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTQ, nT⟩)
    have e1 : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : S ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact e1.symm.trans e2
  by_cases hV : ∃ V ∈ D, V ⊆ Q ∧ k ∈ V ∧ V ≠ Q
  · obtain ⟨V, hVD, hVQ, hkV, hne⟩ := hV
    have le2 : (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ 2 := by
      refine (card_le_card (t := {Q, V}) ?_).trans card_le_two
      intro T hT
      obtain ⟨a, b, d⟩ := mem_filter.mp hT
      by_cases e : T = Q
      · simp [e]
      · simp [uniq T V a hVD b hVQ d hkV e hne]
    obtain ⟨p, hpQ, hpV⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hVQ, hne⟩)
    by_cases hQ : Q ∈ D
    · obtain ⟨E, hE, hpE, hEc⟩ := hc p
      have hEQ : E ∩ Q ∈ D := hD E hE Q hQ
      have hpEQ : p ∈ E ∩ Q := mem_inter.mpr ⟨hpE, hpQ⟩
      have hk : k ∉ E ∩ Q := by
        intro hk
        have hn : E ∩ Q ≠ Q := by
          intro e
          have := card_le_card (inter_subset_left (s₁ := E) (s₂ := Q))
          rw [e] at this
          omega
        exact hpV (uniq _ V hEQ hVD inter_subset_right hVQ hk hkV hn hne ▸ hpEQ)
      have : ({∅, E ∩ Q} : Finset (Finset α)) ⊆ D.filter (fun T => T ⊆ Q ∧ k ∉ T) := by
        intro T hT
        rcases mem_insert.mp hT with rfl | hT
        · exact hz
        · rw [mem_singleton.mp hT]
          exact mem_filter.mpr ⟨hEQ, inter_subset_right, hk⟩
      have h2 := card_le_card this
      have hne0 : (∅ : Finset α) ≠ E ∩ Q := fun e => notMem_empty p (by rw [e]; exact hpEQ)
      rw [card_pair hne0] at h2
      exact le2.trans h2
    · have : (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ 1 := by
        rw [← card_singleton V]
        apply card_le_card
        intro T hT
        obtain ⟨a, b, d⟩ := mem_filter.mp hT
        exact mem_singleton.mpr (uniq T V a hVD b hVQ d hkV (fun e => hQ (e ▸ a)) hne)
      exact this.trans (card_pos.mpr ⟨_, hz⟩)
  · have : (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ 1 := by
      rw [← card_singleton Q]
      apply card_le_card
      intro T hT
      obtain ⟨a, b, d⟩ := mem_filter.mp hT
      by_contra e
      exact hV ⟨T, a, b, d, fun h => e (mem_singleton.mpr h)⟩
    exact this.trans (card_pos.mpr ⟨_, hz⟩)

/-- Either some point works, or each point is missed by a member with at least `m + 2` points. -/
private theorem level {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ)
    (hU : univ ∈ F) (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) ∨
    ∀ k : Fin n, ∃ A ∈ F, k ∉ A ∧ m + 2 ≤ A.card := by
  classical
  simp only [sum_out, sum_in]
  set D := F.image compl with hDdef
  have h0 : ∅ ∈ D := mem_image.mpr ⟨univ, hU, compl_univ⟩
  have hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D := by
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A ∪ B, hF A hA B hB, compl_union A B⟩
  have hQ (B : Finset (Fin n)) (hB : B ∈ (univ : Finset (Fin n)).powersetCard m) : Bᶜ.card = n - m := by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hB).2]
  have hle (A : Finset (Fin n)) : A.card ≤ n := by simpa using card_le_univ A
  have hcc (A : Finset (Fin n)) : Aᶜ.card = n - A.card := by rw [card_compl, Fintype.card_fin]
  by_cases h1 : ∃ k : Fin n, ∀ A ∈ F, k ∉ A → A.card ≤ m
  · obtain ⟨k, hk⟩ := h1
    refine Or.inl ⟨k, sum_le_sum fun B hB => ?_⟩
    split_ifs with hkB
    · refine Nat.mul_le_mul_right _ (level_one D h0 _ k ?_)
      intro T hT hkT
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
      have := hk A hA (mem_compl.mp hkT)
      rw [hQ B hB, hcc]
      omega
    · exact le_rfl
  push Not at h1
  by_cases h2 : ∃ k : Fin n, ∀ A ∈ F, k ∉ A → A.card ≤ m + 1
  · obtain ⟨k, hk⟩ := h2
    refine Or.inl ⟨k, sum_le_sum fun B hB => ?_⟩
    split_ifs with hkB
    · refine Nat.mul_le_mul_right _ (level_two D h0 hD _ k ?_ ?_)
      · intro T hT hkT
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
        have := hk A hA (mem_compl.mp hkT)
        rw [hQ B hB, hcc]
        omega
      · intro p
        obtain ⟨A, hA, hp, hm⟩ := h1 p
        refine ⟨Aᶜ, mem_image_of_mem _ hA, mem_compl.mpr hp, ?_⟩
        rw [hQ B hB, hcc]
        have := hle A
        omega
    · exact le_rfl
  · push Not at h2
    exact Or.inr fun k => h2 k

/-- A point which can always be adjoined works. -/
private theorem point {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ) (k : Fin n)
    (h : ∀ A ∈ F, insert k A ∈ F) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  have inj : Set.InjOn (insert k : Finset (Fin n) → Finset (Fin n))
      (F.filter (k ∉ ·) : Finset (Finset (Fin n))) := by
    intro A hA B hB e
    have hA' := (mem_filter.mp (mem_coe.mp hA)).2
    have hB' := (mem_filter.mp (mem_coe.mp hB)).2
    have e' := congrArg (fun S => S.erase k) e
    simpa [erase_insert hA', erase_insert hB'] using e'
  calc (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B)
      = ∑ A ∈ (F.filter (k ∉ ·)).image (insert k), ∑ B ∈ (A.erase k).powersetCard m, c B := by
        rw [sum_image inj]
        refine sum_congr rfl fun A hA => ?_
        rw [erase_insert (mem_filter.mp hA).2]
    _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro A hA
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
        exact mem_filter.mpr ⟨h B (mem_filter.mp hB).1, mem_insert_self k B⟩

/-- The signed contributions on one face of the Boolean cube. Closing the face under
adjoining both distinguished elements forces its upper corner whenever the face is occupied. -/
private theorem face_nonneg (e p q t : Prop) [Decidable e] [Decidable p] [Decidable q]
    [Decidable t] (he : e → t) (hp : p → t) (hq : q → t)
    (u v z : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (hz : u ≤ z) :
    0 ≤ (if e then -u - u else 0) + (if q then u - z else 0) +
        ((if p then u - v else 0) + (if t then z + v else 0)) := by
  by_cases ht : t
  · by_cases h₀ : e <;> by_cases h₁ : p <;> by_cases h₂ : q <;>
      simp only [ht, h₀, h₁, h₂, if_true, if_false] <;> linarith
  · simp [ht, mt he ht, mt hp ht, mt hq ht]

/-- If adjoining a fixed pair preserves a finite family, the two weighted excesses
sum to a nonnegative number, for every nonnegative inclusion-monotone weight. -/
private theorem pair_excess_nonneg {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) {a b : α} (hab : a ≠ b)
    (hc : ∀ A ∈ F, insert a (insert b A) ∈ F)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (hm : Monotone w) :
    0 ≤ ((∑ A ∈ F.filter (a ∈ ·), w (A.erase a)) - ∑ A ∈ F.filter (a ∉ ·), w A) +
        ((∑ A ∈ F.filter (b ∈ ·), w (A.erase b)) - ∑ A ∈ F.filter (b ∉ ·), w A) := by
  classical
  let score (k : α) (A : Finset α) := if k ∈ A then w (A.erase k) else -w A
  have excess (k : α) :
      (∑ A ∈ F.filter (k ∈ ·), w (A.erase k)) - (∑ A ∈ F.filter (k ∉ ·), w A) =
        ∑ A ∈ F, score k A := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : k ∈ A <;> simp [score, h]
  rw [excess, excess, ← Finset.sum_add_distrib]
  let f (A : Finset α) := if A ∈ F then score a A + score b A else 0
  let s := ((F.biUnion id).erase a).erase b
  have ha : a ∉ s := by simp [s]
  have hb : b ∉ s := by simp [s]
  have covers : F ⊆ (insert a (insert b s)).powerset := by
    intro A hA
    apply Finset.mem_powerset.mpr
    intro i hi
    have hiU : i ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hi⟩
    by_cases hia : i = a <;> by_cases hib : i = b <;> simp [s, *]
  have extend : (∑ A ∈ (insert a (insert b s)).powerset, f A) =
      ∑ A ∈ F, (score a A + score b A) := by
    simp only [f, Finset.sum_ite_mem, Finset.inter_eq_right.mpr covers]
  rw [← extend, Finset.sum_powerset_insert (by simp [hab, ha]), Finset.sum_powerset_insert hb,
    Finset.sum_powerset_insert hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro A hA
  have hsub := Finset.mem_powerset.mp hA
  have haA : a ∉ A := fun h => ha (hsub h)
  have hbA : b ∉ A := fun h => hb (hsub h)
  have hp (h : insert a A ∈ F) : insert a (insert b A) ∈ F := by
    simpa only [Finset.insert_comm b a, Finset.insert_idem] using hc _ h
  have hq (h : insert b A ∈ F) : insert a (insert b A) ∈ F := by
    simpa using hc _ h
  have face := face_nonneg (A ∈ F) (insert a A ∈ F) (insert b A ∈ F)
    (insert a (insert b A) ∈ F) (hc A) hp hq (w A) (w (insert a A)) (w (insert b A))
    (hw A) (hm (Finset.subset_insert _ _)) (hm (Finset.subset_insert _ _))
  simpa [f, score, haA, hbA, hab, Ne.symm hab, Finset.erase_insert_of_ne, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc] using face


/-- Codimension exactly five, in normal form: each point is missed by a member with at least
`m + 2` points, and no point and no pair of points can always be adjoined. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (y : Fin n → ℕ),
    0 < m → n = m + 5 → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, m ≤ A.card) → (∀ i, 0 < y i) →
    (∀ k : Fin n, ∃ A ∈ F, k ∉ A ∧ m + 2 ≤ A.card) →
    (∀ k : Fin n, ∃ A ∈ F, insert k A ∉ F) →
    (∀ a b : Fin n, a ≠ b → ∃ A ∈ F, insert a (insert b A) ∉ F) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, y i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, y i

/-- Codimension at least six, in the same normal form. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (y : Fin n → ℕ),
    0 < m → m + 6 ≤ n → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, m ≤ A.card) → (∀ i, 0 < y i) →
    (∀ k : Fin n, ∃ A ∈ F, k ∉ A ∧ m + 2 ≤ A.card) →
    (∀ k : Fin n, ∃ A ∈ F, insert k A ∉ F) →
    (∀ a b : Fin n, a ≠ b → ∃ A ∈ F, insert a (insert b A) ∉ F) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, y i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, y i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R2.H2 := by
  classical
  intro h1 h2 n m F y hm hmn hU hF _ hsize hy
  by_cases hlow : n ≤ m + 4
  · exact codim_four F (fun B => ∏ i ∈ B, y i) hmn hlow hU hF
  by_cases hpoint : ∃ k : Fin n, ∀ A ∈ F, insert k A ∈ F
  · obtain ⟨k, hk⟩ := hpoint
    exact ⟨k, point F (fun B => ∏ i ∈ B, y i) k hk⟩
  by_cases hpair : ∃ a b : Fin n, a ≠ b ∧ ∀ A ∈ F, insert a (insert b A) ∈ F
  · obtain ⟨a, b, hab, hk⟩ := hpair
    have hs := pair_excess_nonneg F hab hk
      (fun A => ((∑ B ∈ A.powersetCard m, ∏ i ∈ B, y i : ℕ) : ℝ)) (fun A => Nat.cast_nonneg _)
      (fun _ _ h => Nat.cast_le.mpr (sum_le_sum_of_subset (powersetCard_mono h)))
    by_contra hbad
    simp only [not_exists, not_le] at hbad
    have ha := hbad a
    have hb := hbad b
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_sum, Nat.cast_sum] at ha hb
    linarith
  push Not at hpoint hpair
  rcases level (m := m) F (fun B => ∏ i ∈ B, y i) hU hF with h | h
  · exact h
  by_cases h5 : n = m + 5
  · exact h1 n m F y hm h5 hU hF hsize hy h hpoint hpair
  · exact h2 n m F y hm (by omega) hU hF hsize hy h hpoint hpair

end OMA.R_mo_514705_R1_H2_R2_H2_R1
