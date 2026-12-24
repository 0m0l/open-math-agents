import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos1135.erdos_1135.R2.H2.R2.H2.R1.H2.R1 of step Erdos1135.erdos_1135.R2.H2.R2.H2.R1.H2
-- Credit: @li-guohao

/-!
Reduce the primitive-cycle exclusion to two residual parity cases of the tail.

The affine-converse and minimal-cycle lemmas are copied from the merged
R2.H2.R1 module. The finite minimum bound 24576 is proved by a kernel
descent certificate. The paired-window estimates copied from @rautej1 and
contributors prove that no cycle in this range has between 1 and 305 odd
vertices. The new hypotheses H1 and H2 only exclude primitive cycles with
at least 306 odd vertices, split by the parity of the odd count.
-/

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1_H2_R1

open Finset Function
open OMA.R_Erdos1135_erdos_1135_R2 (small_descent)

variable {T : ℕ → ℕ}


private lemma affine_insert_last {k : ℕ} {A : Finset ℕ} (hA : A ⊆ range k) (n : ℕ) :
    3 ^ (insert k A).card * n +
        ∑ i ∈ insert k A, 2 ^ i * 3 ^ ((insert k A).filter fun j => i < j).card =
      3 * (3 ^ A.card * n + ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card) + 2 ^ k := by
  have hlt {i : ℕ} (hi : i ∈ A) : i < k := mem_range.mp (hA hi)
  have hk : k ∉ A := fun hi => (lt_irrefl k) (hlt hi)
  have hlast : ((insert k A).filter fun j => k < j) = ∅ := by
    ext i
    simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
    rintro (rfl | hi) hki
    · omega
    · exact (not_lt_of_ge (hlt hi).le) hki
  have hterm (i : ℕ) (hi : i ∈ A) :
      2 ^ i * 3 ^ ((insert k A).filter fun j => i < j).card =
        3 * (2 ^ i * 3 ^ (A.filter fun j => i < j).card) := by
    rw [filter_insert, if_pos (hlt hi), card_insert_of_notMem (fun h => hk (mem_filter.mp h).1),
      pow_succ]
    ring
  rw [card_insert_of_notMem hk, sum_insert hk, hlast, card_empty, pow_zero, mul_one,
    sum_congr rfl hterm, ← mul_sum, pow_succ]
  ring

private lemma affine_converse (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (k n m : ℕ) (S : Finset ℕ) (hS : S ⊆ range k)
    (he : 2 ^ k * m = 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card) :
    T^[k] n = m ∧ S = (range k).filter (fun i => T^[i] n % 2 = 1) := by
  induction k generalizing m S with
  | zero =>
    have h : S = ∅ := by simpa using hS
    subst S
    simp_all
  | succ k ih =>
    rw [range_add_one] at hS
    by_cases hk : k ∈ S
    · set A := S.erase k with hAeq
      have hS' : S = insert k A := (insert_erase hk).symm
      have hA : A ⊆ range k := by
        intro i hi
        have hmem := mem_erase.mp hi
        exact (mem_insert.mp (hS hmem.2)).resolve_left hmem.1
      rw [hS', affine_insert_last hA, pow_succ, mul_assoc] at he
      set B := 3 ^ A.card * n + ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card with hB
      have hd : 2 ^ k ∣ 3 * B := by
        refine ⟨2 * m - 1, ?_⟩
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have hc : (2 ^ k).Coprime 3 := (by decide : (2 : ℕ).Coprime 3).pow_left k
      obtain ⟨v, hv⟩ := hc.dvd_of_dvd_mul_left hd
      obtain ⟨hv', hA'⟩ := ih v A hA hv.symm
      have hstep : 2 * m = 3 * v + 1 := by
        rw [hv, show 3 * (2 ^ k * v) + 2 ^ k = 2 ^ k * (3 * v + 1) by ring] at he
        exact Nat.eq_of_mul_eq_mul_left (by positivity) he
      have hodd : v % 2 = 1 := by omega
      constructor
      · rw [iterate_succ_apply', hv', hT]
        simp only [if_neg (by omega : v % 2 ≠ 0)]
        omega
      · rw [hS', hA', range_add_one, filter_insert, hv', if_pos hodd]
    · have hS' : S ⊆ range k := by
        intro i hi
        exact (mem_insert.mp (hS hi)).resolve_left (fun e => hk (e ▸ hi))
      rw [pow_succ, mul_assoc] at he
      obtain ⟨hv, hword⟩ := ih (2 * m) S hS' he
      constructor
      · rw [iterate_succ_apply', hv, hT]
        simp
      · rw [range_add_one, filter_insert, hv, if_neg (by omega : 2 * m % 2 ≠ 1)]
        exact hword

private lemma iterate_le_two (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n : ℕ} (hn : n ≤ 2) (i : ℕ) : T^[i] n ≤ 2 := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [iterate_succ_apply', hT]
    generalize T^[i] n = x at ih ⊢
    interval_cases x <;> decide

private lemma minimal_cycle (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {n k : ℕ} (hn : 2 < n) (hk : 0 < k) (hfix : T^[k] n = n) :
    ∃ m d : ℕ, 2048 < m ∧ 0 < d ∧ T^[d] m = m ∧
      (∀ i, m ≤ T^[i] m) ∧ Set.InjOn (fun i => T^[i] m) (Set.Iio d) := by
  classical
  let hex : ∃ x : ℕ, ∃ i : ℕ, T^[i] n = x := ⟨n, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨i, hi⟩ : ∃ i : ℕ, T^[i] n = m := Nat.find_spec hex
  have hmin (j : ℕ) : m ≤ T^[j] m := by
    refine Nat.find_min' hex ⟨j + i, ?_⟩
    rw [iterate_add_apply, hi]
  have hmfix : T^[k] m = m := by
    rw [← hi, ← iterate_add_apply, add_comm k i, iterate_add_apply, hfix]
  have hm2 : 2 < m := by
    by_contra! hsmall
    have hperiod : IsPeriodicPt T k n := hfix
    have hc : T^[k - i % k] m = n := by
      rw [← hi, ← hperiod.iterate_mod_apply i, ← iterate_add_apply,
        Nat.sub_add_cancel (Nat.mod_lt i hk).le, hfix]
    have hh := iterate_le_two hT hsmall (k - i % k)
    rw [hc] at hh
    omega
  have hm : 2048 < m := by
    by_contra! hsmall
    let r : Fin 2047 := ⟨m - 2, by omega⟩
    obtain ⟨j, hj⟩ := small_descent T (funext hT) r
    have hr : r.val + 2 = m := by dsimp [r]; omega
    rw [hr] at hj
    exact (not_lt_of_ge (hmin j.val)) hj
  let hper : ∃ d : ℕ, 0 < d ∧ T^[d] m = m := ⟨k, hk, hmfix⟩
  let d := Nat.find hper
  have ⟨hd, hdfix⟩ := Nat.find_spec hper
  refine ⟨m, d, hm, hd, hdfix, hmin, ?_⟩
  have no_repeat (a b : ℕ) (hb : b < d) (hab : a < b) (he : T^[a] m = T^[b] m) : False := by
    have ht := congrArg (T^[d - a]) he
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ d),
      show d - a + b = (b - a) + d by omega, iterate_add_apply, hdfix] at ht
    have hbd : d ≤ b - a := Nat.find_min' hper ⟨by omega, ht.symm⟩
    omega
  intro a ha b hb he
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (no_repeat a b hb hab he).elim
  · exact hab
  · exact (no_repeat b a ha hab he.symm).elim

private lemma cycle_min_residues (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {m d : ℕ} (hm : 2 < m) (hd : 0 < d) (hfix : T^[d] m = m)
    (hmin : ∀ i, m ≤ T^[i] m) : m % 4 = 3 ∧ m % 3 ≠ 0 := by
  have h1 := hmin 1
  have h2 := hmin 2
  change m ≤ T m at h1
  change m ≤ T (T m) at h2
  have ho : m % 2 ≠ 0 := by
    intro he
    rw [hT, if_pos he] at h1
    omega
  have hm4 : m % 4 = 3 := by
    by_contra hbad
    have he' : ((3 * m + 1) / 2) % 2 = 0 := by omega
    simp only [hT, if_neg ho, if_pos he'] at h2
    omega
  have step3 (x : ℕ) (hx : x % 3 ≠ 0) : T x % 3 ≠ 0 := by
    rw [hT]
    split <;> omega
  have stay3 (i : ℕ) : T^[i] (T m) % 3 ≠ 0 := by
    induction i with
    | zero =>
      change T m % 3 ≠ 0
      rw [hT, if_neg ho]
      omega
    | succ i ih => rw [iterate_succ_apply']; exact step3 _ ih
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [iterate_succ_apply] at hfix
  exact ⟨hm4, hfix ▸ stay3 e⟩

private lemma descent_test_sound (T : ℕ → ℕ) (n j y : ℕ)
    (h : Nat.rec (fun x => decide (x < n)) (fun _ f x => if x < n then true else f (T x))
      j y = true) : ∃ i, T^[i] y < n := by
  induction j generalizing y with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ j ih =>
    change (if y < n then true else
      Nat.rec (fun x => decide (x < n)) (fun _ f x => if x < n then true else f (T x))
        j (T y)) = true at h
    split at h
    next hy => exact ⟨0, hy⟩
    next _ =>
      obtain ⟨i, hi⟩ := ih (T y) h
      exact ⟨i + 1, by simpa only [iterate_succ_apply] using hi⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private lemma small_minimum_descent_106 (T : ℕ → ℕ)
    (hT : T = fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (b : ℕ) (hb : b < 16) :
    let drops (n : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun x => decide (x < n))
      (fun _ f x => if x < n then true else f (T x))
    ((List.range 128).all fun r =>
      let q := b * 128 + r
      drops (12 * q + 7) 106 (12 * q + 7) && drops (12 * q + 11) 106 (12 * q + 11)) = true := by
  subst T
  interval_cases b <;> decide +kernel


/-- Map the residues 6i+1, 6i+5 to adjacent slots 2i, 2i+1. -/
lemma unit_rank (b u : ℕ) (S : Finset ℕ)
    (hu : b + 3 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0)
    (hs : ∀ j ∈ S, b + 3 ≤ j ∧ j % 2 = 1 ∧ j % 3 ≠ 0)
    (hm : ∀ j ∈ S, j < u) : b + 3 * S.card + 2 ≤ u := by
  let f := fun j : ℕ => 2 * (j / 6) + if j % 6 = 1 then 0 else 1
  have hf (j : ℕ) (hj : j % 2 = 1) (hj' : j % 3 ≠ 0) :
      3 * f j + 1 ≤ j ∧ j ≤ 3 * f j + 2 := by
    dsimp [f]
    split <;> omega
  have hu' := hf u hu.2.1 hu.2.2
  have hcard : S.card ≤ (Ico ((b + 3) / 3) (f u)).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      have h := hs j hj
      have h' := hf j h.2.1 h.2.2
      have hju := hm j hj
      apply mem_Ico.mpr
      omega
    · intro i hi j hj hij
      have h := hs i hi
      have g := hs j hj
      have h' := hf i h.2.1 h.2.2
      have g' := hf j g.2.1 g.2.2
      omega
  rw [Nat.card_Ico] at hcard
  omega

set_option maxHeartbeats 800000 in
lemma unit_factor (c u : ℕ) (h : c + 2 ≤ u) :
    (3 * u + 1) ^ 9 * c ≤ (3 * u) ^ 9 * (c + 3) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- Packing distinct odd units gives a telescoping ninth-power estimate. -/
lemma unit_correction (b : ℕ) (S : Finset ℕ)
    (hs : ∀ j ∈ S, b + 3 ≤ j ∧ j % 2 = 1 ∧ j % 3 ≠ 0) :
    b * (∏ j ∈ S, (3 * j + 1)) ^ 9 ≤
      (b + 3 * S.card) * (∏ j ∈ S, (3 * j)) ^ 9 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert u S hm ih =>
    have hu := hs u (mem_insert_self _ _)
    have hp : ∀ j ∈ S, b + 3 ≤ j ∧ j % 2 = 1 ∧ j % 3 ≠ 0 :=
      fun j hj => hs j (mem_insert_of_mem hj)
    have hn : u ∉ S := fun h => (lt_irrefl u) (hm u h)
    have hr := unit_factor (b + 3 * S.card) u (unit_rank b u S hu hp hm)
    rw [prod_insert hn, prod_insert hn, card_insert_of_notMem hn, mul_pow, mul_pow]
    calc
      _ = (3 * u + 1) ^ 9 * (b * (∏ j ∈ S, (3 * j + 1)) ^ 9) := by ring
      _ ≤ (3 * u + 1) ^ 9 * ((b + 3 * S.card) * (∏ j ∈ S, (3 * j)) ^ 9) :=
        Nat.mul_le_mul_left _ (ih hp)
      _ = (3 * u + 1) ^ 9 * (b + 3 * S.card) * (∏ j ∈ S, (3 * j)) ^ 9 := by ring
      _ ≤ (3 * u) ^ 9 * (b + 3 * S.card + 3) * (∏ j ∈ S, (3 * j)) ^ 9 :=
        Nat.mul_le_mul_right _ hr
      _ = _ := by ring

/-- Pass to a finite invariant set before counting odd values.
This discards all duplications if the supplied word repeats a shorter word. -/

private lemma invariant_orbit (T : ℕ → ℕ) (k n : ℕ) (hk : 0 < k) (hfix : T^[k] n = n) :
    ∃ V : Finset ℕ, V = (range k).image (fun i => T^[i] n) ∧ V.Nonempty ∧ V.image T = V ∧
      ∀ x ∈ V, ∃ i : ℕ, T^[i] n = x := by
  let V := (range k).image fun i => T^[i] n
  have hn : n ∈ V := mem_image.mpr ⟨0, mem_range.mpr hk, rfl⟩
  refine ⟨V, rfl, ⟨n, hn⟩, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rw [← iterate_succ_apply' T]
      have hik := mem_range.mp hi
      by_cases he : i.succ = k
      · rw [he, hfix]
        exact hn
      · exact mem_image.mpr ⟨i + 1, mem_range.mpr (by omega), rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hik := mem_range.mp hi
      cases i with
      | zero =>
        refine mem_image.mpr ⟨T^[k-1] n, mem_image.mpr ⟨k-1, mem_range.mpr (by omega), rfl⟩, ?_⟩
        rw [← iterate_succ_apply' T, show (k-1).succ = k by omega, hfix, iterate_zero_apply]
      | succ i =>
        exact mem_image.mpr ⟨T^[i] n, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩,
          (iterate_succ_apply' T i n).symm⟩
  · intro x hx
    obtain ⟨i, _, he⟩ := mem_image.mp hx
    exact ⟨i, he⟩

/-- An even predecessor is strictly larger. A largest point without an
odd ancestor would therefore have an odd ancestor after all. -/
lemma odd_predecessor (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (V : Finset ℕ) (hV : V.image T = V) (hp : ∀ x ∈ V, 0 < x) :
    ∀ x ∈ V, ∃ y ∈ V, y % 2 = 1 ∧ ∃ d : ℕ, 3 * y + 1 = 2 ^ (d + 1) * x := by
  classical
  let P := fun x : ℕ => ∃ y ∈ V, y % 2 = 1 ∧ ∃ d : ℕ, 3 * y + 1 = 2 ^ (d + 1) * x
  change ∀ x ∈ V, P x
  by_contra! h
  obtain ⟨z, hz, hz'⟩ := h
  let D := V.filter fun x => ¬ P x
  have hd : D.Nonempty := ⟨z, mem_filter.mpr ⟨hz, hz'⟩⟩
  let x := D.max' hd
  obtain ⟨hx, hbad⟩ := mem_filter.mp (D.max'_mem hd)
  have hh : x ∈ V.image T := hV.symm ▸ (show x ∈ V from hx)
  obtain ⟨y, hy, he⟩ := mem_image.mp hh
  have hxpos := hp x hx
  change ¬ P x at hbad
  apply hbad
  rw [hT] at he
  split at he
  · have hyx : y = 2 * x := by omega
    have hg : P y := by
      by_contra hn
      have hl : y ≤ x := D.le_max' y (mem_filter.mpr ⟨hy, hn⟩)
      omega
    obtain ⟨w, hw, hw', d, hdw⟩ := hg
    refine ⟨w, hw, hw', d + 1, ?_⟩
    rw [hdw, hyx, pow_succ _ (d+1), mul_assoc]
  · exact ⟨y, hy, by omega, 0, by norm_num; omega⟩

/-- Cancel the even terms from the product of the shortcut equations
over the invariant set. The map really permutes the set. -/
lemma balance (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (V : Finset ℕ) (hV : V.image T = V) (hp : ∀ x ∈ V, 0 < x) :
    let U := V.filter (fun x => x % 2 = 1)
    2 ^ V.card * (∏ x ∈ U, x) = ∏ x ∈ U, (3 * x + 1) := by
  let p := fun x : ℕ => x % 2 = 1
  let U := V.filter p
  let E := V.filter fun x => ¬ p x
  have he : 0 < ∏ x ∈ E, x := prod_pos fun x hx => hp x (mem_filter.mp hx).1
  have hperm : (∏ x ∈ V, T x) = ∏ x ∈ V, x := by
    have hi : Set.InjOn T V := card_image_iff.mp (by rw [hV])
    calc
      _ = ∏ x ∈ V.image T, x := (prod_image (f := fun x => x) hi).symm
      _ = _ := by rw [hV]
  have ho : (∏ x ∈ U, 2 * T x) = ∏ x ∈ U, (3 * x + 1) := by
    apply prod_congr rfl
    intro x hx
    have h : x % 2 = 1 := (mem_filter.mp hx).2
    rw [hT, if_neg (by omega)]
    omega
  have hn : (∏ x ∈ E, 2 * T x) = ∏ x ∈ E, x := by
    apply prod_congr rfl
    intro x hx
    have h : x % 2 ≠ 1 := (mem_filter.mp hx).2
    rw [hT, if_pos (by omega)]
    omega
  apply Nat.eq_of_mul_eq_mul_right he
  calc
    _ = 2 ^ V.card * (∏ x ∈ V, x) := by
      rw [mul_assoc, ← prod_filter_mul_prod_filter_not V p (fun x => x)]
    _ = ∏ x ∈ V, 2 * T x := by rw [prod_mul_distrib, prod_const, hperm]
    _ = _ := by rw [← prod_filter_mul_prod_filter_not V p (fun x => 2 * T x), ho, hn]

lemma window (U : Finset ℕ) (hU : U.Nonempty) (b k : ℕ)
    (hu : ∀ x ∈ U, b + 3 ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0)
    (hbal : 2 ^ k * (∏ x ∈ U, x) = ∏ x ∈ U, (3 * x + 1)) :
    3 ^ U.card < 2 ^ k ∧ b * (2 ^ k) ^ 9 ≤ (b + 3 * U.card) * (3 ^ U.card) ^ 9 := by
  have hp (x : ℕ) (hx : x ∈ U) : 0 < x := by have := (hu x hx).1; omega
  have hprod : 0 < ∏ x ∈ U, x := prod_pos hp
  have ht : (∏ x ∈ U, 3 * x) = 3 ^ U.card * (∏ x ∈ U, x) := by
    rw [prod_mul_distrib, prod_const]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := ∏ x ∈ U, x)
    rw [hbal, ← ht]
    exact prod_lt_prod_of_nonempty (fun x hx => Nat.mul_pos (by decide) (hp x hx))
      (fun x _ => Nat.lt_succ_self _) hU
  · have h := unit_correction b U hu
    rw [← hbal, ht, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos hprod _)

/-- A uniform upper bound for the correction on one part of a partition. -/
lemma uniform (a : ℕ) (S : Finset ℕ) (ha : ∀ x ∈ S, a ≤ 3 * x) :
    a ^ S.card * (∏ x ∈ S, (3 * x + 1)) ≤
      (a + 1) ^ S.card * (∏ x ∈ S, (3 * x)) := by
  rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod'
  intro x hx
  nlinarith only [ha x hx]

/-- If the lower part has at most as many points as the upper part, we
can bound each pair by the two endpoint factors. Extra upper points only
improve this bound. -/
lemma pair_bound (a c l h r t : ℕ) (ha : 0 < a) (hac : a ≤ c) (hl : l ≤ h)
    (hr : a ^ l * c ^ h * r ≤ (a + 1) ^ l * (c + 1) ^ h * t) :
    (a * c) ^ (l + h) * r ^ 2 ≤ ((a + 1) * (c + 1)) ^ (l + h) * t ^ 2 := by
  have hc : 0 < c := ha.trans_le hac
  have hbase : a * c * (c + 1) ^ 2 ≤ (a + 1) * (c + 1) * c ^ 2 := by
    have := Nat.mul_le_mul_right (c * (c + 1)) hac
    nlinarith only [this]
  have hrel : (a * c) ^ (l + h) * ((a + 1) ^ l * (c + 1) ^ h) ^ 2 ≤
      ((a + 1) * (c + 1)) ^ (l + h) * (a ^ l * c ^ h) ^ 2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hd := Nat.pow_le_pow_left hbase d
    have hp := Nat.mul_le_mul_left ((a * c) ^ (l + l) * ((a + 1) * (c + 1)) ^ (l + l)) hd
    simp only [pow_add, mul_pow, ← pow_mul, Nat.mul_comm 2 d] at hp ⊢
    convert hp using 1 <;> ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (a ^ l * c ^ h) ^ 2 by positivity)
  calc
    _ = (a * c) ^ (l + h) * (a ^ l * c ^ h * r) ^ 2 := by ring
    _ ≤ (a * c) ^ (l + h) * ((a + 1) ^ l * (c + 1) ^ h * t) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = (a * c) ^ (l + h) * ((a + 1) ^ l * (c + 1) ^ h) ^ 2 * t ^ 2 := by ring
    _ ≤ ((a + 1) * (c + 1)) ^ (l + h) * (a ^ l * c ^ h) ^ 2 * t ^ 2 :=
      Nat.mul_le_mul_right _ hrel
    _ = _ := by ring

/-- Each small odd value has a distinct successor above the cut.
This compensates for the larger correction on the small values. -/
lemma paired_window (U : Finset ℕ) (B m k : ℕ) (hb : 1 ≤ B) (hbm : B ≤ m)
    (hm : ∀ x ∈ U, m ≤ x)
    (hlow : ∀ x ∈ U, 3 * x + 1 < 4 * m → x % 4 = 3 ∧ (3 * x + 1) / 2 ∈ U)
    (hbal : 2 ^ k * (∏ x ∈ U, x) = ∏ x ∈ U, (3 * x + 1)) :
    (3 * B * (4 * B - 1)) ^ U.card * (2 ^ k) ^ 2 ≤
      ((3 * B + 1) * (4 * B)) ^ U.card * (3 ^ U.card) ^ 2 := by
  let p := fun x : ℕ => 3 * x + 1 < 4 * m
  let L := U.filter p
  let H := U.filter fun x => ¬ p x
  have hcard : L.card ≤ H.card := by
    apply card_le_card_of_injOn (fun x => (3 * x + 1) / 2)
    · intro x hx
      obtain ⟨h, h'⟩ := mem_filter.mp hx
      have hy := (hlow x h h').2
      have := hm x h
      exact mem_filter.mpr ⟨hy, show ¬ (3 * ((3 * x + 1) / 2) + 1 < 4 * m) by omega⟩
    · intro x _ y _ he
      dsimp at he
      omega
  have hL := uniform (3 * B) L (by
    intro x hx
    have := hm x (mem_filter.mp hx).1
    omega)
  have hH := uniform (4 * B - 1) H (by
    intro x hx
    have h : ¬ (3 * x + 1 < 4 * m) := (mem_filter.mp hx).2
    omega)
  have hsum : L.card + H.card = U.card := card_filter_add_card_filter_not p
  have hp : 0 < ∏ x ∈ U, x := prod_pos fun x hx => by have := hm x hx; omega
  have h := Nat.mul_le_mul hL hH
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((3 * B + 1) ^ L.card),
      prod_filter_mul_prod_filter_not U p (fun x => 3 * x + 1),
      prod_filter_mul_prod_filter_not U p (fun x => 3 * x), ← hbal,
      prod_mul_distrib, prod_const, ← mul_assoc, ← mul_assoc] at h
  have ht := Nat.le_of_mul_le_mul_right h hp
  have hh := pair_bound _ _ _ _ _ _ (by omega) (by omega) hcard ht
  rwa [hsum, show 4 * B - 1 + 1 = 4 * B by omega] at hh

/-- At the bottom of the set an odd step cannot be followed by a
second halving. That would give a value below the minimum. -/
lemma bottom (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (V : Finset ℕ) (hV : V.image T = V) (m : ℕ) (hm : ∀ x ∈ V, m ≤ x)
    (x : ℕ) (hx : x ∈ V) (ho : x % 2 = 1) (hl : 3 * x + 1 < 4 * m) :
    x % 4 = 3 ∧ (3 * x + 1) / 2 ∈ V.filter (fun y => y % 2 = 1) := by
  have hs (y : ℕ) (hy : y ∈ V) : T y ∈ V := by
    exact hV ▸ (show T y ∈ V.image T from mem_image_of_mem T hy)
  have he : T x = (3 * x + 1) / 2 := by rw [hT, if_neg (by omega)]
  have h1 := hs x hx
  rw [he] at h1
  have h2 := hm _ (hs _ h1)
  rw [hT] at h2
  split at h2
  · omega
  · exact ⟨by omega, mem_filter.mpr ⟨h1, by omega⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 32000000 in
private lemma paired_finite : ∀ u : Fin 306, 1 ≤ u.val →
    7247855616 ^ u.val * (3 ^ u.val) ^ 2 <
      7247683584 ^ u.val * (2 ^ ((3 ^ u.val).log2 + 1)) ^ 2 := by
  decide +kernel

private theorem cycle_min_ge_24576
    (m v : ℕ) (h4 : m % 4 = 3) (h3 : m % 3 ≠ 0) (hv : 0 < v)
    (hfix : (fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[v] m = m)
    (hmin : ∀ i, m ≤ (fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[i] m) :
    24576 ≤ m := by
  by_contra! hsmall
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let b := m / 12 / 128
  let r := m / 12 % 128
  have hb : b < 16 := by dsimp [b]; omega
  have hr : r ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hq : b * 128 + r = m / 12 := by dsimp [b, r]; omega
  have hres : m = 12 * (m / 12) + 7 ∨ m = 12 * (m / 12) + 11 := by omega
  have hcert := small_minimum_descent_106 T rfl b hb
  have hc := List.all_eq_true.mp hcert r hr
  dsimp only at hc
  rw [hq] at hc
  obtain hr7 | hr11 := hres
  · obtain ⟨j, hj⟩ := descent_test_sound T _ 106 _ (Bool.and_eq_true_iff.mp hc).1
    rw [← hr7] at hj
    exact (not_lt_of_ge (hmin j)) hj
  · obtain ⟨j, hj⟩ := descent_test_sound T _ 106 _ (Bool.and_eq_true_iff.mp hc).2
    rw [← hr11] at hj
    exact (not_lt_of_ge (hmin j)) hj

private theorem small_cycles_absent
    (m v : ℕ) (hm : 24576 ≤ m) (hv : 0 < v)
    (hfix : (fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[v] m = m)
    (hmin : ∀ i, m ≤ (fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[i] m)
    (hinj : Set.InjOn (fun i => (fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[i] m) (Set.Iio v))
    (hu1 : 1 ≤ ((range v).filter fun i => (fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[i] m % 2 = 1).card)
    (hu305 : ((range v).filter fun i => (fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[i] m % 2 = 1).card ≤ 305) :
    False := by
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  have hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := fun _ => rfl
  obtain ⟨V, hVeq, hVne, hV, hiter⟩ := invariant_orbit T v m hv hfix
  have hge (x : ℕ) (hx : x ∈ V) : m ≤ x := by
    obtain ⟨i, rfl⟩ := hiter x hx
    exact hmin i
  have hpos (x : ℕ) (hx : x ∈ V) : 0 < x := lt_of_lt_of_le (by omega) (hge x hx)
  let U := V.filter fun x => x % 2 = 1
  have hcard : V.card = v := by
    rw [hVeq]
    have h := card_image_of_injOn (s := range v) (f := fun i => T^[i] m) (by
      intro a ha b hb h
      exact hinj (mem_range.mp ha) (mem_range.mp hb) h)
    simpa using h
  have hUcard : U.card = ((range v).filter fun i => T^[i] m % 2 = 1).card := by
    have hUeq : U = ((range v).filter fun i => T^[i] m % 2 = 1).image (fun i => T^[i] m) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxV, hxodd⟩ := mem_filter.mp hx
        rw [hVeq] at hxV
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hxV
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hxodd⟩, rfl⟩
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        obtain ⟨hir, hiodd⟩ := mem_filter.mp hi
        dsimp [U]
        rw [hVeq]
        exact mem_filter.mpr ⟨mem_image.mpr ⟨i, hir, rfl⟩, hiodd⟩
    rw [hUeq]
    have h := card_image_of_injOn
      (s := (range v).filter fun i => T^[i] m % 2 = 1)
      (f := fun i => T^[i] m) (by
        intro a ha b hb h
        exact hinj (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1) h)
    simpa using h
  have hm_mem_V : m ∈ V := by
    rw [hVeq]
    exact mem_image.mpr ⟨0, mem_range.mpr hv, rfl⟩
  have hm_odd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have hstep := hmin 1
      change m ≤ T m at hstep
      rw [hT m, if_pos hm0] at hstep
      omega
    · exact hm1
  have hmu : m ∈ U := mem_filter.mpr ⟨hm_mem_V, hm_odd⟩
  have hpred := odd_predecessor T (fun _ => rfl) V hV hpos
  have hu (x : ℕ) (hx : x ∈ U) : m ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
    obtain ⟨hx', ho⟩ := mem_filter.mp hx
    refine ⟨hge x hx', ho, ?_⟩
    obtain ⟨y, _, _, d, hd⟩ := hpred x hx'
    intro h
    have hh : 3 ∣ 3 * y + 1 := hd.symm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
    omega
  have hlow (x : ℕ) (hx : x ∈ U) := bottom T (fun _ => rfl) V hV m hge x
    (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hbal := balance T (fun _ => rfl) V hV hpos
  have hpair := paired_window U 24576 m V.card (by decide) hm
    (fun x hx => (hu x hx).1) hlow hbal
  have hper := window U ⟨m, hmu⟩ (m - 3) V.card (by
    intro x hx
    obtain ⟨ha, hb, hc⟩ := hu x hx
    exact ⟨by omega, hb, hc⟩) hbal
  obtain ⟨hl, _hw⟩ := hper
  have hu1' : 1 ≤ U.card := by rw [hUcard]; exact hu1
  have hu_le : U.card ≤ 305 := by rw [hUcard]; exact hu305
  have hf := paired_finite ⟨U.card, by omega⟩ hu1'
  have hlog := (Nat.log2_lt (by positivity : 3 ^ U.card ≠ 0)).mpr hl
  have hpow : 2 ^ ((3 ^ U.card).log2 + 1) ≤ 2 ^ V.card :=
    Nat.pow_le_pow_right (by decide) hlog
  have hf2 : 7247855616 ^ U.card * (3 ^ U.card) ^ 2 <
      7247683584 ^ U.card * (2 ^ V.card) ^ 2 :=
    hf.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow 2))
  exact (not_lt_of_ge hpair) hf2


def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (m v : ℕ), 24576 ≤ m → 0 < v → T^[v] m = m → (∀ i, m ≤ T^[i] m) →
    Set.InjOn (fun i => T^[i] m) (Set.Iio v) →
    let u := ((range v).filter fun i => T^[i] m % 2 = 1).card
    306 ≤ u → u % 2 = 0 → False

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (m v : ℕ), 24576 ≤ m → 0 < v → T^[v] m = m → (∀ i, m ≤ T^[i] m) →
    Set.InjOn (fun i => T^[i] m) (Set.Iio v) →
    let u := ((range v).filter fun i => T^[i] m % 2 = 1).card
    306 ≤ u → u % 2 = 1 → False


theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k S hS _hcard hlt _hle
  dsimp only
  rintro ⟨hdiv, hlarge⟩
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := fun _ => rfl
  let d := 2 ^ k - 3 ^ S.card
  let C := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
  have hdpos : 0 < d := Nat.sub_pos_of_lt hlt
  obtain ⟨n, hn⟩ := hdiv
  have hnlarge : 2048 < n := by
    have hlarge' := hlarge
    rw [hn, Nat.mul_comm 2048 (2 ^ k - 3 ^ S.card)] at hlarge'
    exact Nat.lt_of_mul_lt_mul_left hlarge'
  have heq : 2 ^ k * n = 3 ^ S.card * n + C := by
    dsimp [C]
    rw [hn]
    rw [Nat.sub_mul]
    have hmul : 3 ^ S.card * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hlt.le
    omega
  obtain ⟨hfix, _hword⟩ := affine_converse (T := T) hT k n n S hS heq
  have hk : 0 < k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    subst k
    have hpos : 0 < 3 ^ S.card := by positivity
    rw [pow_zero] at hlt
    omega
  obtain ⟨m, v, hm2048, hvpos, hfixv, hmin, hinj⟩ :=
    minimal_cycle (T := T) hT (n := n) (k := k) (by omega) hk hfix
  obtain ⟨hm4, hm3⟩ := cycle_min_residues (T := T) hT (by omega : 2 < m) hvpos hfixv hmin
  have hm24576 : 24576 ≤ m := cycle_min_ge_24576 m v hm4 hm3 hvpos hfixv hmin
  let u := ((range v).filter fun i => T^[i] m % 2 = 1).card
  have hm_odd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have hstep := hmin 1
      change m ≤ T m at hstep
      rw [hT m, if_pos hm0] at hstep
      omega
    · exact hm1
  have hmem0 : 0 ∈ (range v).filter fun i => T^[i] m % 2 = 1 := by
    rw [mem_filter]
    exact ⟨mem_range.mpr hvpos, by simpa using hm_odd⟩
  have hu_pos : 1 ≤ u := by
    dsimp [u]
    exact card_pos.mpr ⟨0, hmem0⟩
  have hu_ge : 306 ≤ u := by
    by_contra hnot
    have hle : u ≤ 305 := by omega
    exact small_cycles_absent m v hm24576 hvpos hfixv hmin hinj hu_pos hle
  rcases Nat.mod_two_eq_zero_or_one u with heven | hodd
  · exact h1 m v hm24576 hvpos hfixv hmin hinj hu_ge heven
  · exact h2 m v hm24576 hvpos hfixv hmin hinj hu_ge hodd

end OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1_H2_R1
