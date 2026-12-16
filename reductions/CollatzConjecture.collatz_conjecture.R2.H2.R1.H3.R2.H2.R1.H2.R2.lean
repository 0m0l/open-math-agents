import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1

-- Credit: @ilakkmanoharan
-- The orbit-intersection certificates also compare parity debt at both meeting times.
-- Negative prefix witnesses transfer from smaller seeds and concatenate.

open Function CollatzConjecture
open scoped BigOperators

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R2

private theorem credit_append (T : ℕ → ℕ) (w : ℕ → ℤ) (n i j : ℕ) :
    (∑ k ∈ Finset.range (i+j), w ((T^[k]) n)) =
      (∑ k ∈ Finset.range i, w ((T^[k]) n)) +
      (∑ k ∈ Finset.range j, w ((T^[k]) ((T^[i]) n))) := by
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_comm i, Function.iterate_add_apply]

private theorem transfer_negative_credit
    (T : ℕ → ℕ) (w : ℕ → ℤ) (n m i j : ℕ)
    (hm : (T^[i]) n = (T^[j]) m)
    (hd : (∑ k ∈ Finset.range i, w ((T^[k]) n)) ≤
      ∑ k ∈ Finset.range j, w ((T^[k]) m))
    (hp : ∀ t < j, 0 ≤ ∑ k ∈ Finset.range t, w ((T^[k]) m))
    (h : ∃ t, (∑ k ∈ Finset.range t, w ((T^[k]) m)) < 0) :
    ∃ t, (∑ k ∈ Finset.range t, w ((T^[k]) n)) < 0 := by
  obtain ⟨t, ht⟩ := h
  have hj : j ≤ t := by
    by_contra! hlt
    exact (not_lt_of_ge (hp t hlt)) ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨i+d, ?_⟩
  rw [credit_append] at ht ⊢
  rw [hm]
  omega

private theorem outside_mod36_negative
    (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (n : ℕ) (hn : 1 < n) (hn3 : n % 3 ≠ 0)
    (hr : n % 36 ∉ ([7,19,23,31] : List ℕ))
    (ih : ∀ m < n, 1 < m → m % 3 ≠ 0 →
      ∃ t, (∑ k ∈ Finset.range t, (if (T^[k]) m % 2 = 0 then -17 else 10 : ℤ)) < 0) :
    ∃ t, (∑ k ∈ Finset.range t, (if (T^[k]) n % 2 = 0 then -17 else 10 : ℤ)) < 0 := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by norm_num [Finset.sum_range_one, he]⟩
  · by_cases h4 : n % 4 = 1
    · have ho : T n = (3*n+1)/2 := by simp [hT, he]
      have hes : T n % 2 = 0 := by rw [ho]; omega
      refine ⟨2, ?_⟩
      rw [credit_append T (fun x => if x % 2 = 0 then -17 else 10) n 1 1]
      norm_num [Finset.sum_range_one, he, hes]
    · have h2 : n % 3 = 2 := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        omega
      have h9 : n % 9 ≠ 5 := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        omega
      let m := (2*n-1)/3
      have ho : m % 2 = 1 := by dsimp [m]; omega
      have hm : T m = n := by rw [hT, if_neg (by omega)]; dsimp [m]; omega
      have hp : 1 < m := by dsimp [m]; omega
      have hlt : m < n := by dsimp [m]; omega
      have h3 : m % 3 ≠ 0 := by dsimp [m]; omega
      refine transfer_negative_credit T (fun x => if x % 2 = 0 then -17 else 10)
        n m 0 1 ?_ ?_ ?_ (ih m hlt hp h3)
      · simpa using hm.symm
      · norm_num [Finset.sum_range_one, ho]
      · intro t ht
        have : t = 0 := by omega
        subst t
        simp

private theorem shortcut_credit_simulates
    (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (k n : ℕ) :
    ∃ t, (collatzStep^[t]) n = (T^[k]) n ∧
      (∑ j ∈ Finset.range t, (if (collatzStep^[j]) n % 2 = 0 then -17 else 27 : ℤ)) =
      ∑ j ∈ Finset.range k, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ) := by
  have hc (x : ℕ) : collatzStep x = if x % 2 = 0 then x / 2 else 3*x+1 := by
    simp only [collatzStep, Nat.even_iff]
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, hm, hd⟩ := ih
    let x := (T^[k]) n
    by_cases he : x % 2 = 0
    · have hstep : collatzStep x = T x := by simp [hc, hT, he]
      refine ⟨t+1, ?_, ?_⟩
      · rw [Nat.add_comm t, Function.iterate_add_apply, Function.iterate_one,
          Function.iterate_succ_apply', hm, hstep]
      · rw [credit_append collatzStep (fun x => if x % 2 = 0 then -17 else 27) n t 1,
          credit_append T (fun x => if x % 2 = 0 then -17 else 10) n k 1, hd, hm]
        simp [Finset.sum_range_one, show (T^[k]) n % 2 = 0 from he]
    · have ho : collatzStep x = 3*x+1 := by simp [hc, he]
      have he' : collatzStep x % 2 = 0 := by rw [ho]; omega
      have hstep : collatzStep (collatzStep x) = T x := by rw [hc, if_pos he', ho, hT, if_neg he]
      refine ⟨t+2, ?_, ?_⟩
      · calc
          (collatzStep^[t+2]) n = (collatzStep^[2]) ((collatzStep^[t]) n) := by
            rw [Nat.add_comm t, Function.iterate_add_apply]
          _ = collatzStep (collatzStep x) := by
            rw [hm]
            change (collatzStep^[2]) x = collatzStep (collatzStep x)
            rw [show 2 = 1+1 by decide, Function.iterate_add_apply, Function.iterate_one]
          _ = (T^[k+1]) n := by
            rw [Function.iterate_succ_apply']
            exact hstep
      · rw [credit_append collatzStep (fun x => if x % 2 = 0 then -17 else 27) n t 2,
          credit_append T (fun x => if x % 2 = 0 then -17 else 10) n k 1, hd, hm]
        change _ + (∑ j ∈ Finset.range 2, (if (collatzStep^[j]) x % 2 = 0 then -17 else 27 : ℤ)) =
          _ + (∑ j ∈ Finset.range 1, (if (T^[j]) x % 2 = 0 then -17 else 10 : ℤ))
        rw [credit_append collatzStep (fun x => if x % 2 = 0 then -17 else 27) x 1 1]
        norm_num [Finset.sum_range_one, he, he']

private theorem ordinary_credit_count (n m : ℕ) :
    (∑ i ∈ Finset.range m, (if (collatzStep^[i]) n % 2 = 0 then -17 else 27 : ℤ)) =
      27*(m : ℤ) - 44*(((Finset.range m).filter (fun i => (collatzStep^[i]) n % 2 = 0)).card : ℤ) := by
  have hc :
      (((Finset.range m).filter (fun i => (collatzStep^[i]) n % 2 = 0)).card : ℤ) =
      ∑ i ∈ Finset.range m, (if (collatzStep^[i]) n % 2 = 0 then 1 else 0 : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  calc
    _ = ∑ i ∈ Finset.range m, (27 - 44*(if (collatzStep^[i]) n % 2 = 0 then 1 else 0 : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> norm_num [*]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hc]
      simp [mul_comm]

private theorem arbitrarily_negative_credit
    (T : ℕ → ℕ) (w : ℕ → ℤ)
    (hT : ∀ x, x % 3 ≠ 0 → T x % 3 ≠ 0)
    (h : ∀ n, n % 3 ≠ 0 → ∃ t, (∑ k ∈ Finset.range t, w ((T^[k]) n)) < 0)
    (b n : ℕ) (hn : n % 3 ≠ 0) :
    ∃ t, (∑ k ∈ Finset.range t, w ((T^[k]) n)) ≤ -(b : ℤ) := by
  have hinv : ∀ (k n : ℕ), n % 3 ≠ 0 → (T^[k]) n % 3 ≠ 0 := by
    intro k n hx
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hT _ ih
  induction b generalizing n with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨i, hi⟩ := h n hn
    obtain ⟨j, hj⟩ := ih ((T^[i]) n) (hinv i n hn)
    refine ⟨i+j, ?_⟩
    rw [credit_append]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem affine_credit_meets_smaller
    (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (n : ℕ) (hc : n % 36 ∈ ([7,19,23,31] : List ℕ))
    (hr1 : n % 4608 ∉ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ))
    (hr2 : n % 4608 ∉ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ)) :
    ∃ m f b : ℕ, 0 < m ∧ m < n ∧ m%3 ≠ 0 ∧ (T^[f]) n = (T^[b]) m ∧
      (∑ j ∈ Finset.range f, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ)) ≤
        (∑ j ∈ Finset.range b, (if (T^[j]) m % 2 = 0 then -17 else 10 : ℤ)) ∧
      ∀ k < b, 0 ≤ (∑ j ∈ Finset.range k, (if (T^[j]) m % 2 = 0 then -17 else 10 : ℤ)) := by
  let affineStep (a b : ℕ) : ℕ × ℕ :=
    if b % 2 = 0 then (a/2,b/2) else (3*(a/2),(3*b+1)/2)
  let affineAdvance : Option (ℕ × ℕ) → Option (ℕ × ℕ) := fun p => do
    let (a,b) ← p
    if a % 2 = 0 then some (affineStep a b) else none
  let affineOrbit (k : ℕ) (p : ℕ × ℕ) := (affineAdvance^[k]) (some p)
  have ha_step (a b q : ℕ) (ha : a % 2 = 0) :
      T (a*q+b) = (affineStep a b).1*q+(affineStep a b).2 := by
    have ha2 : a = 2*(a/2) := by omega
    have hm : a*q = 2*((a/2)*q) := by rw [←Nat.mul_assoc, ←ha2]
    rw [hm]
    dsimp only [affineStep]
    by_cases hb : b % 2 = 0
    · simp only [if_pos hb]
      generalize (a/2)*q = x
      rw [hT]
      split <;> omega
    · simp only [if_neg hb, Nat.mul_assoc]
      generalize (a/2)*q = x
      rw [hT]
      split <;> omega
  have ha_orbit (k a b c d q : ℕ) (h : affineOrbit k (a,b) = some (c,d)) :
      (T^[k]) (a*q+b) = c*q+d := by
    induction k generalizing c d with
    | zero =>
      change some (a,b) = some (c,d) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | succ k ih =>
      change ((affineAdvance^[k+1]) (some (a,b))) = some (c,d) at h
      rw [Function.iterate_succ_apply'] at h
      change affineAdvance (affineOrbit k (a,b)) = some (c,d) at h
      cases he : affineOrbit k (a,b) with
      | none =>
        rw [he] at h
        simp [affineAdvance] at h
      | some p =>
        obtain ⟨e,f⟩ := p
        rw [he] at h
        by_cases ha : e % 2 = 0
        · have hh : affineStep e f = (c,d) := by
            simpa [affineAdvance, ha] using h
          rw [Function.iterate_succ_apply', ih e f he, ha_step _ _ _ ha, hh]
        · simp [affineAdvance, ha] at h
  let affineCredit (k : ℕ) (p : ℕ × ℕ) : ℤ :=
    ∑ j ∈ Finset.range k, match affineOrbit j p with
      | some (_, d) => if d % 2 = 0 then -17 else 10
      | none => 0
  have ha_prefix (k a b c d : ℕ) (h : affineOrbit k (a,b) = some (c,d)) :
      ∀ j < k, ∃ e f, affineOrbit j (a,b) = some (e,f) ∧ e % 2 = 0 := by
    induction k generalizing c d with
    | zero =>
      intro j hj
      omega
    | succ k ih =>
      change ((affineAdvance^[k+1]) (some (a,b))) = some (c,d) at h
      rw [Function.iterate_succ_apply'] at h
      change affineAdvance (affineOrbit k (a,b)) = some (c,d) at h
      cases he : affineOrbit k (a,b) with
      | none => simp [he, affineAdvance] at h
      | some p =>
        obtain ⟨e,f⟩ := p
        have hev : e % 2 = 0 := by
          by_contra hne
          simp [he, affineAdvance, hne] at h
        intro j hj
        by_cases hjk : j = k
        · subst j
          exact ⟨e,f,he,hev⟩
        · exact ih e f he j (by omega)
  have ha_credit (k K a b c d q : ℕ) (hk : k ≤ K)
      (h : affineOrbit K (a,b) = some (c,d)) :
      affineCredit k (a,b) =
        ∑ j ∈ Finset.range k, (if (T^[j]) (a*q+b) % 2 = 0 then -17 else 10 : ℤ) := by
    change (∑ j ∈ Finset.range k, match affineOrbit j (a,b) with
      | some (_, d) => if d % 2 = 0 then (-17 : ℤ) else 10
      | none => 0) = _
    apply Finset.sum_congr rfl
    intro j hj
    have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    obtain ⟨e,f,he,hev⟩ := ha_prefix K a b c d h j hjK
    have hmod : (e*q+f)%2 = f%2 := by
      rw [Nat.add_mod, Nat.mul_mod, hev]
      simp
    rw [he, ha_orbit _ _ _ _ _ _ he, hmod]
  let valid (r : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : Prop :=
    let (f,b,a,d) := c
    a ≤ 4608 ∧ 0 < d ∧ d < r ∧ a % 3 = 0 ∧ d % 3 ≠ 0 ∧
      affineOrbit f (4608,r) = affineOrbit b (a,d) ∧
      affineOrbit f (4608,r) ≠ none ∧
      affineCredit f (4608,r) ≤ affineCredit b (a,d) ∧
      (∀ k : Fin b, 0 ≤ affineCredit k.val (a,d))
  letI (r : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : Decidable (valid r c) := by
    rcases c with ⟨f,b,a,d⟩
    dsimp only [valid]
    infer_instance
  let certificate : ℕ → ℕ × ℕ × ℕ × ℕ
    | 7 => ⟨7, 0, 2916, 5⟩
    | 19 => ⟨4, 0, 2592, 11⟩
    | 23 => ⟨5, 0, 3888, 20⟩
    | 43 => ⟨5, 0, 3888, 37⟩
    | 55 => ⟨5, 0, 3888, 47⟩
    | 59 => ⟨7, 0, 2916, 38⟩
    | 67 => ⟨4, 0, 2592, 38⟩
    | 79 => ⟨6, 1, 3888, 67⟩
    | 95 => ⟨8, 0, 4374, 91⟩
    | 115 => ⟨4, 0, 2592, 65⟩
    | 131 => ⟨4, 0, 2592, 74⟩
    | 139 => ⟨5, 0, 3888, 118⟩
    | 151 => ⟨5, 0, 3888, 128⟩
    | 163 => ⟨4, 0, 2592, 92⟩
    | 175 => ⟨8, 0, 4374, 167⟩
    | 187 => ⟨7, 0, 2916, 119⟩
    | 199 => ⟨8, 0, 4374, 190⟩
    | 203 => ⟨5, 0, 3888, 172⟩
    | 211 => ⟨4, 0, 2592, 119⟩
    | 223 => ⟨7, 5, 3456, 167⟩
    | 235 => ⟨5, 0, 3888, 199⟩
    | 247 => ⟨5, 0, 3888, 209⟩
    | 259 => ⟨4, 0, 2592, 146⟩
    | 271 => ⟨6, 1, 3888, 229⟩
    | 275 => ⟨4, 0, 2592, 155⟩
    | 295 => ⟨8, 0, 4374, 281⟩
    | 307 => ⟨4, 0, 2592, 173⟩
    | 311 => ⟨5, 0, 3888, 263⟩
    | 319 => ⟨8, 6, 3456, 239⟩
    | 331 => ⟨5, 0, 3888, 280⟩
    | 343 => ⟨5, 0, 3888, 290⟩
    | 355 => ⟨4, 0, 2592, 200⟩
    | 367 => ⟨9, 1, 4374, 349⟩
    | 379 => ⟨8, 0, 4374, 361⟩
    | 383 => ⟨9, 7, 3456, 287⟩
    | 391 => ⟨7, 0, 2916, 248⟩
    | 403 => ⟨4, 0, 2592, 227⟩
    | 419 => ⟨4, 0, 2592, 236⟩
    | 427 => ⟨5, 0, 3888, 361⟩
    | 439 => ⟨5, 0, 3888, 371⟩
    | 451 => ⟨4, 0, 2592, 254⟩
    | 455 => ⟨8, 0, 4374, 433⟩
    | 463 => ⟨6, 1, 3888, 391⟩
    | 475 => ⟨8, 0, 4374, 452⟩
    | 487 => ⟨9, 1, 4374, 463⟩
    | 491 => ⟨5, 0, 3888, 415⟩
    | 499 => ⟨4, 0, 2592, 281⟩
    | 523 => ⟨5, 0, 3888, 442⟩
    | 527 => ⟨6, 1, 3888, 445⟩
    | 535 => ⟨5, 0, 3888, 452⟩
    | 547 => ⟨4, 0, 2592, 308⟩
    | 563 => ⟨4, 0, 2592, 317⟩
    | 571 => ⟨7, 0, 2916, 362⟩
    | 595 => ⟨4, 0, 2592, 335⟩
    | 599 => ⟨5, 0, 3888, 506⟩
    | 607 => ⟨8, 0, 4374, 577⟩
    | 619 => ⟨5, 0, 3888, 523⟩
    | 631 => ⟨5, 0, 3888, 533⟩
    | 635 => ⟨8, 0, 4374, 604⟩
    | 643 => ⟨4, 0, 2592, 362⟩
    | 655 => ⟨6, 1, 3888, 553⟩
    | 691 => ⟨4, 0, 2592, 389⟩
    | 707 => ⟨4, 0, 2592, 398⟩
    | 715 => ⟨5, 0, 3888, 604⟩
    | 727 => ⟨5, 0, 3888, 614⟩
    | 739 => ⟨4, 0, 2592, 416⟩
    | 775 => ⟨7, 0, 2916, 491⟩
    | 779 => ⟨5, 0, 3888, 658⟩
    | 787 => ⟨4, 0, 2592, 443⟩
    | 811 => ⟨5, 0, 3888, 685⟩
    | 823 => ⟨5, 0, 3888, 695⟩
    | 835 => ⟨4, 0, 2592, 470⟩
    | 847 => ⟨6, 1, 3888, 715⟩
    | 851 => ⟨4, 0, 2592, 479⟩
    | 883 => ⟨4, 0, 2592, 497⟩
    | 887 => ⟨5, 0, 3888, 749⟩
    | 895 => ⟨9, 7, 3456, 671⟩
    | 907 => ⟨5, 0, 3888, 766⟩
    | 919 => ⟨5, 0, 3888, 776⟩
    | 923 => ⟨9, 1, 4374, 877⟩
    | 931 => ⟨4, 0, 2592, 524⟩
    | 943 => ⟨8, 0, 4374, 896⟩
    | 955 => ⟨7, 0, 2916, 605⟩
    | 967 => ⟨8, 0, 4374, 919⟩
    | 979 => ⟨4, 0, 2592, 551⟩
    | 991 => ⟨7, 5, 3456, 743⟩
    | 995 => ⟨4, 0, 2592, 560⟩
    | 1003 => ⟨5, 0, 3888, 847⟩
    | 1015 => ⟨5, 0, 3888, 857⟩
    | 1027 => ⟨4, 0, 2592, 578⟩
    | 1031 => ⟨7, 0, 2916, 653⟩
    | 1039 => ⟨6, 1, 3888, 877⟩
    | 1063 => ⟨8, 0, 4374, 1010⟩
    | 1067 => ⟨5, 0, 3888, 901⟩
    | 1075 => ⟨4, 0, 2592, 605⟩
    | 1087 => ⟨8, 6, 3456, 815⟩
    | 1099 => ⟨5, 0, 3888, 928⟩
    | 1103 => ⟨6, 1, 3888, 931⟩
    | 1111 => ⟨5, 0, 3888, 938⟩
    | 1123 => ⟨4, 0, 2592, 632⟩
    | 1139 => ⟨4, 0, 2592, 641⟩
    | 1147 => ⟨8, 0, 4374, 1090⟩
    | 1159 => ⟨7, 0, 2916, 734⟩
    | 1171 => ⟨4, 0, 2592, 659⟩
    | 1175 => ⟨5, 0, 3888, 992⟩
    | 1195 => ⟨5, 0, 3888, 1009⟩
    | 1207 => ⟨5, 0, 3888, 1019⟩
    | 1211 => ⟨7, 0, 2916, 767⟩
    | 1219 => ⟨4, 0, 2592, 686⟩
    | 1231 => ⟨6, 1, 3888, 1039⟩
    | 1243 => ⟨8, 0, 4374, 1181⟩
    | 1247 => ⟨7, 5, 3456, 935⟩
    | 1267 => ⟨4, 0, 2592, 713⟩
    | 1283 => ⟨4, 0, 2592, 722⟩
    | 1291 => ⟨5, 0, 3888, 1090⟩
    | 1303 => ⟨5, 0, 3888, 1100⟩
    | 1315 => ⟨4, 0, 2592, 740⟩
    | 1319 => ⟨8, 0, 4374, 1253⟩
    | 1339 => ⟨7, 0, 2916, 848⟩
    | 1355 => ⟨5, 0, 3888, 1144⟩
    | 1363 => ⟨4, 0, 2592, 767⟩
    | 1375 => ⟨8, 0, 4374, 1306⟩
    | 1387 => ⟨5, 0, 3888, 1171⟩
    | 1391 => ⟨9, 1, 4374, 1321⟩
    | 1399 => ⟨5, 0, 3888, 1181⟩
    | 1411 => ⟨4, 0, 2592, 794⟩
    | 1423 => ⟨6, 1, 3888, 1201⟩
    | 1427 => ⟨4, 0, 2592, 803⟩
    | 1435 => ⟨9, 1, 4374, 1363⟩
    | 1459 => ⟨4, 0, 2592, 821⟩
    | 1463 => ⟨5, 0, 3888, 1235⟩
    | 1483 => ⟨5, 0, 3888, 1252⟩
    | 1495 => ⟨5, 0, 3888, 1262⟩
    | 1499 => ⟨8, 0, 4374, 1424⟩
    | 1507 => ⟨4, 0, 2592, 848⟩
    | 1543 => ⟨7, 0, 2916, 977⟩
    | 1555 => ⟨4, 0, 2592, 875⟩
    | 1571 => ⟨4, 0, 2592, 884⟩
    | 1579 => ⟨5, 0, 3888, 1333⟩
    | 1591 => ⟨5, 0, 3888, 1343⟩
    | 1603 => ⟨4, 0, 2592, 902⟩
    | 1615 => ⟨6, 1, 3888, 1363⟩
    | 1643 => ⟨5, 0, 3888, 1387⟩
    | 1651 => ⟨4, 0, 2592, 929⟩
    | 1675 => ⟨5, 0, 3888, 1414⟩
    | 1679 => ⟨6, 1, 3888, 1417⟩
    | 1687 => ⟨5, 0, 3888, 1424⟩
    | 1699 => ⟨4, 0, 2592, 956⟩
    | 1711 => ⟨8, 0, 4374, 1625⟩
    | 1715 => ⟨4, 0, 2592, 965⟩
    | 1723 => ⟨7, 0, 2916, 1091⟩
    | 1735 => ⟨8, 0, 4374, 1648⟩
    | 1747 => ⟨4, 0, 2592, 983⟩
    | 1751 => ⟨5, 0, 3888, 1478⟩
    | 1759 => ⟨7, 5, 3456, 1319⟩
    | 1771 => ⟨5, 0, 3888, 1495⟩
    | 1783 => ⟨5, 0, 3888, 1505⟩
    | 1795 => ⟨4, 0, 2592, 1010⟩
    | 1807 => ⟨6, 1, 3888, 1525⟩
    | 1831 => ⟨8, 0, 4374, 1739⟩
    | 1843 => ⟨4, 0, 2592, 1037⟩
    | 1855 => ⟨8, 6, 3456, 1391⟩
    | 1859 => ⟨4, 0, 2592, 1046⟩
    | 1867 => ⟨5, 0, 3888, 1576⟩
    | 1879 => ⟨5, 0, 3888, 1586⟩
    | 1891 => ⟨4, 0, 2592, 1064⟩
    | 1903 => ⟨9, 1, 4374, 1807⟩
    | 1915 => ⟨8, 0, 4374, 1819⟩
    | 1927 => ⟨7, 0, 2916, 1220⟩
    | 1931 => ⟨5, 0, 3888, 1630⟩
    | 1939 => ⟨4, 0, 2592, 1091⟩
    | 1963 => ⟨5, 0, 3888, 1657⟩
    | 1967 => ⟨8, 0, 4374, 1868⟩
    | 1975 => ⟨5, 0, 3888, 1667⟩
    | 1987 => ⟨4, 0, 2592, 1118⟩
    | 1999 => ⟨6, 1, 3888, 1687⟩
    | 2003 => ⟨4, 0, 2592, 1127⟩
    | 2011 => ⟨8, 0, 4374, 1910⟩
    | 2023 => ⟨9, 1, 4374, 1921⟩
    | 2035 => ⟨4, 0, 2592, 1145⟩
    | 2039 => ⟨5, 0, 3888, 1721⟩
    | 2059 => ⟨5, 0, 3888, 1738⟩
    | 2071 => ⟨5, 0, 3888, 1748⟩
    | 2083 => ⟨4, 0, 2592, 1172⟩
    | 2107 => ⟨7, 0, 2916, 1334⟩
    | 2111 => ⟨8, 6, 3456, 1583⟩
    | 2131 => ⟨4, 0, 2592, 1199⟩
    | 2143 => ⟨8, 0, 4374, 2035⟩
    | 2147 => ⟨4, 0, 2592, 1208⟩
    | 2155 => ⟨5, 0, 3888, 1819⟩
    | 2167 => ⟨5, 0, 3888, 1829⟩
    | 2179 => ⟨4, 0, 2592, 1226⟩
    | 2183 => ⟨7, 0, 2916, 1382⟩
    | 2191 => ⟨6, 1, 3888, 1849⟩
    | 2219 => ⟨5, 0, 3888, 1873⟩
    | 2227 => ⟨4, 0, 2592, 1253⟩
    | 2251 => ⟨5, 0, 3888, 1900⟩
    | 2255 => ⟨6, 1, 3888, 1903⟩
    | 2263 => ⟨5, 0, 3888, 1910⟩
    | 2275 => ⟨4, 0, 2592, 1280⟩
    | 2291 => ⟨4, 0, 2592, 1289⟩
    | 2311 => ⟨7, 0, 2916, 1463⟩
    | 2323 => ⟨4, 0, 2592, 1307⟩
    | 2327 => ⟨5, 0, 3888, 1964⟩
    | 2347 => ⟨5, 0, 3888, 1981⟩
    | 2359 => ⟨5, 0, 3888, 1991⟩
    | 2363 => ⟨7, 0, 2916, 1496⟩
    | 2371 => ⟨4, 0, 2592, 1334⟩
    | 2383 => ⟨6, 1, 3888, 2011⟩
    | 2399 => ⟨8, 0, 4374, 2278⟩
    | 2419 => ⟨4, 0, 2592, 1361⟩
    | 2431 => ⟨9, 7, 3456, 1823⟩
    | 2435 => ⟨4, 0, 2592, 1370⟩
    | 2443 => ⟨5, 0, 3888, 2062⟩
    | 2455 => ⟨5, 0, 3888, 2072⟩
    | 2467 => ⟨4, 0, 2592, 1388⟩
    | 2479 => ⟨8, 0, 4374, 2354⟩
    | 2491 => ⟨7, 0, 2916, 1577⟩
    | 2503 => ⟨8, 0, 4374, 2377⟩
    | 2507 => ⟨5, 0, 3888, 2116⟩
    | 2515 => ⟨4, 0, 2592, 1415⟩
    | 2527 => ⟨7, 5, 3456, 1895⟩
    | 2539 => ⟨5, 0, 3888, 2143⟩
    | 2551 => ⟨5, 0, 3888, 2153⟩
    | 2563 => ⟨4, 0, 2592, 1442⟩
    | 2575 => ⟨6, 1, 3888, 2173⟩
    | 2579 => ⟨4, 0, 2592, 1451⟩
    | 2599 => ⟨8, 0, 4374, 2468⟩
    | 2611 => ⟨4, 0, 2592, 1469⟩
    | 2615 => ⟨5, 0, 3888, 2207⟩
    | 2623 => ⟨8, 6, 3456, 1967⟩
    | 2635 => ⟨5, 0, 3888, 2224⟩
    | 2647 => ⟨5, 0, 3888, 2234⟩
    | 2659 => ⟨4, 0, 2592, 1496⟩
    | 2683 => ⟨8, 0, 4374, 2548⟩
    | 2695 => ⟨7, 0, 2916, 1706⟩
    | 2707 => ⟨4, 0, 2592, 1523⟩
    | 2723 => ⟨4, 0, 2592, 1532⟩
    | 2731 => ⟨5, 0, 3888, 2305⟩
    | 2743 => ⟨5, 0, 3888, 2315⟩
    | 2755 => ⟨4, 0, 2592, 1550⟩
    | 2759 => ⟨8, 0, 4374, 2620⟩
    | 2767 => ⟨6, 1, 3888, 2335⟩
    | 2779 => ⟨8, 0, 4374, 2639⟩
    | 2795 => ⟨5, 0, 3888, 2359⟩
    | 2803 => ⟨4, 0, 2592, 1577⟩
    | 2827 => ⟨5, 0, 3888, 2386⟩
    | 2831 => ⟨6, 1, 3888, 2389⟩
    | 2839 => ⟨5, 0, 3888, 2396⟩
    | 2851 => ⟨4, 0, 2592, 1604⟩
    | 2867 => ⟨4, 0, 2592, 1613⟩
    | 2875 => ⟨7, 0, 2916, 1820⟩
    | 2899 => ⟨4, 0, 2592, 1631⟩
    | 2903 => ⟨5, 0, 3888, 2450⟩
    | 2911 => ⟨8, 0, 4374, 2764⟩
    | 2923 => ⟨5, 0, 3888, 2467⟩
    | 2935 => ⟨5, 0, 3888, 2477⟩
    | 2939 => ⟨8, 0, 4374, 2791⟩
    | 2947 => ⟨4, 0, 2592, 1658⟩
    | 2959 => ⟨6, 1, 3888, 2497⟩
    | 2971 => ⟨9, 1, 4374, 2821⟩
    | 2995 => ⟨4, 0, 2592, 1685⟩
    | 3011 => ⟨4, 0, 2592, 1694⟩
    | 3019 => ⟨5, 0, 3888, 2548⟩
    | 3031 => ⟨5, 0, 3888, 2558⟩
    | 3043 => ⟨4, 0, 2592, 1712⟩
    | 3047 => ⟨9, 1, 4374, 2893⟩
    | 3079 => ⟨7, 0, 2916, 1949⟩
    | 3083 => ⟨5, 0, 3888, 2602⟩
    | 3091 => ⟨4, 0, 2592, 1739⟩
    | 3115 => ⟨5, 0, 3888, 2629⟩
    | 3127 => ⟨5, 0, 3888, 2639⟩
    | 3139 => ⟨4, 0, 2592, 1766⟩
    | 3151 => ⟨6, 1, 3888, 2659⟩
    | 3155 => ⟨4, 0, 2592, 1775⟩
    | 3187 => ⟨4, 0, 2592, 1793⟩
    | 3191 => ⟨5, 0, 3888, 2693⟩
    | 3211 => ⟨5, 0, 3888, 2710⟩
    | 3223 => ⟨5, 0, 3888, 2720⟩
    | 3235 => ⟨4, 0, 2592, 1820⟩
    | 3247 => ⟨8, 0, 4374, 3083⟩
    | 3259 => ⟨7, 0, 2916, 2063⟩
    | 3271 => ⟨8, 0, 4374, 3106⟩
    | 3283 => ⟨4, 0, 2592, 1847⟩
    | 3295 => ⟨7, 5, 3456, 2471⟩
    | 3299 => ⟨4, 0, 2592, 1856⟩
    | 3307 => ⟨5, 0, 3888, 2791⟩
    | 3319 => ⟨5, 0, 3888, 2801⟩
    | 3331 => ⟨4, 0, 2592, 1874⟩
    | 3335 => ⟨7, 0, 2916, 2111⟩
    | 3343 => ⟨6, 1, 3888, 2821⟩
    | 3367 => ⟨8, 0, 4374, 3197⟩
    | 3371 => ⟨5, 0, 3888, 2845⟩
    | 3379 => ⟨4, 0, 2592, 1901⟩
    | 3391 => ⟨8, 6, 3456, 2543⟩
    | 3403 => ⟨5, 0, 3888, 2872⟩
    | 3407 => ⟨6, 1, 3888, 2875⟩
    | 3415 => ⟨5, 0, 3888, 2882⟩
    | 3427 => ⟨4, 0, 2592, 1928⟩
    | 3439 => ⟨9, 1, 4374, 3265⟩
    | 3443 => ⟨4, 0, 2592, 1937⟩
    | 3451 => ⟨8, 0, 4374, 3277⟩
    | 3463 => ⟨7, 0, 2916, 2192⟩
    | 3475 => ⟨4, 0, 2592, 1955⟩
    | 3479 => ⟨5, 0, 3888, 2936⟩
    | 3499 => ⟨5, 0, 3888, 2953⟩
    | 3511 => ⟨5, 0, 3888, 2963⟩
    | 3515 => ⟨7, 0, 2916, 2225⟩
    | 3523 => ⟨4, 0, 2592, 1982⟩
    | 3535 => ⟨6, 1, 3888, 2983⟩
    | 3547 => ⟨8, 0, 4374, 3368⟩
    | 3551 => ⟨7, 5, 3456, 2663⟩
    | 3559 => ⟨9, 1, 4374, 3379⟩
    | 3571 => ⟨4, 0, 2592, 2009⟩
    | 3587 => ⟨4, 0, 2592, 2018⟩
    | 3595 => ⟨5, 0, 3888, 3034⟩
    | 3607 => ⟨5, 0, 3888, 3044⟩
    | 3619 => ⟨4, 0, 2592, 2036⟩
    | 3623 => ⟨8, 0, 4374, 3440⟩
    | 3643 => ⟨7, 0, 2916, 2306⟩
    | 3659 => ⟨5, 0, 3888, 3088⟩
    | 3667 => ⟨4, 0, 2592, 2063⟩
    | 3679 => ⟨8, 0, 4374, 3493⟩
    | 3691 => ⟨5, 0, 3888, 3115⟩
    | 3703 => ⟨5, 0, 3888, 3125⟩
    | 3715 => ⟨4, 0, 2592, 2090⟩
    | 3727 => ⟨6, 1, 3888, 3145⟩
    | 3731 => ⟨4, 0, 2592, 2099⟩
    | 3763 => ⟨4, 0, 2592, 2117⟩
    | 3767 => ⟨5, 0, 3888, 3179⟩
    | 3787 => ⟨5, 0, 3888, 3196⟩
    | 3799 => ⟨5, 0, 3888, 3206⟩
    | 3803 => ⟨8, 0, 4374, 3611⟩
    | 3811 => ⟨4, 0, 2592, 2144⟩
    | 3847 => ⟨7, 0, 2916, 2435⟩
    | 3859 => ⟨4, 0, 2592, 2171⟩
    | 3875 => ⟨4, 0, 2592, 2180⟩
    | 3883 => ⟨5, 0, 3888, 3277⟩
    | 3895 => ⟨5, 0, 3888, 3287⟩
    | 3907 => ⟨4, 0, 2592, 2198⟩
    | 3919 => ⟨6, 1, 3888, 3307⟩
    | 3947 => ⟨5, 0, 3888, 3331⟩
    | 3955 => ⟨4, 0, 2592, 2225⟩
    | 3967 => ⟨9, 7, 3456, 2975⟩
    | 3979 => ⟨5, 0, 3888, 3358⟩
    | 3983 => ⟨6, 1, 3888, 3361⟩
    | 3991 => ⟨5, 0, 3888, 3368⟩
    | 4003 => ⟨4, 0, 2592, 2252⟩
    | 4015 => ⟨8, 0, 4374, 3812⟩
    | 4019 => ⟨4, 0, 2592, 2261⟩
    | 4027 => ⟨7, 0, 2916, 2549⟩
    | 4039 => ⟨8, 0, 4374, 3835⟩
    | 4051 => ⟨4, 0, 2592, 2279⟩
    | 4055 => ⟨5, 0, 3888, 3422⟩
    | 4063 => ⟨7, 5, 3456, 3047⟩
    | 4075 => ⟨5, 0, 3888, 3439⟩
    | 4087 => ⟨5, 0, 3888, 3449⟩
    | 4099 => ⟨4, 0, 2592, 2306⟩
    | 4111 => ⟨6, 1, 3888, 3469⟩
    | 4135 => ⟨8, 0, 4374, 3926⟩
    | 4147 => ⟨4, 0, 2592, 2333⟩
    | 4159 => ⟨8, 6, 3456, 3119⟩
    | 4163 => ⟨4, 0, 2592, 2342⟩
    | 4171 => ⟨5, 0, 3888, 3520⟩
    | 4183 => ⟨5, 0, 3888, 3530⟩
    | 4195 => ⟨4, 0, 2592, 2360⟩
    | 4219 => ⟨8, 0, 4374, 4006⟩
    | 4231 => ⟨7, 0, 2916, 2678⟩
    | 4235 => ⟨5, 0, 3888, 3574⟩
    | 4243 => ⟨4, 0, 2592, 2387⟩
    | 4267 => ⟨5, 0, 3888, 3601⟩
    | 4271 => ⟨8, 0, 4374, 4055⟩
    | 4279 => ⟨5, 0, 3888, 3611⟩
    | 4291 => ⟨4, 0, 2592, 2414⟩
    | 4303 => ⟨6, 1, 3888, 3631⟩
    | 4307 => ⟨4, 0, 2592, 2423⟩
    | 4315 => ⟨8, 0, 4374, 4097⟩
    | 4339 => ⟨4, 0, 2592, 2441⟩
    | 4343 => ⟨5, 0, 3888, 3665⟩
    | 4363 => ⟨5, 0, 3888, 3682⟩
    | 4375 => ⟨5, 0, 3888, 3692⟩
    | 4387 => ⟨4, 0, 2592, 2468⟩
    | 4411 => ⟨7, 0, 2916, 2792⟩
    | 4415 => ⟨8, 6, 3456, 3311⟩
    | 4435 => ⟨4, 0, 2592, 2495⟩
    | 4447 => ⟨8, 0, 4374, 4222⟩
    | 4451 => ⟨4, 0, 2592, 2504⟩
    | 4459 => ⟨5, 0, 3888, 3763⟩
    | 4471 => ⟨5, 0, 3888, 3773⟩
    | 4483 => ⟨4, 0, 2592, 2522⟩
    | 4487 => ⟨7, 0, 2916, 2840⟩
    | 4495 => ⟨6, 1, 3888, 3793⟩
    | 4507 => ⟨9, 1, 4374, 4279⟩
    | 4523 => ⟨5, 0, 3888, 3817⟩
    | 4531 => ⟨4, 0, 2592, 2549⟩
    | 4555 => ⟨5, 0, 3888, 3844⟩
    | 4559 => ⟨6, 1, 3888, 3847⟩
    | 4567 => ⟨5, 0, 3888, 3854⟩
    | 4579 => ⟨4, 0, 2592, 2576⟩
    | 4595 => ⟨4, 0, 2592, 2585⟩
    | _ => ⟨0, 0, 0, 0⟩

  let coveredClass (r : ℕ) : Prop :=
    r ∉ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ) →
    r ∉ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ) → valid r (certificate r)
  letI (r : ℕ) : Decidable (coveredClass r) := by
    dsimp only [coveredClass]
    infer_instance
  have check : ∀ q : Fin 128, coveredClass (36*q.val+7) ∧ coveredClass (36*q.val+19) ∧
      coveredClass (36*q.val+23) ∧ coveredClass (36*q.val+31) := by
    decide
  let r := n % 4608
  have hq : r / 36 < 128 := by dsimp [r]; omega
  have hqcheck := check ⟨r / 36, hq⟩
  have hsplit : 36*(r/36)+n%36 = r := by dsimp [r]; omega
  have hcovered : coveredClass r := by
    rw [← hsplit]
    simp at hc
    rcases hc with h | h | h | h <;> rw [h]
    · exact hqcheck.1
    · exact hqcheck.2.1
    · exact hqcheck.2.2.1
    · exact hqcheck.2.2.2
  have hvalid : valid r (certificate r) := hcovered hr1 hr2
  cases hcert : certificate r with
  | mk f rest =>
    obtain ⟨b,a,d⟩ := rest
    rw [hcert] at hvalid
    change a ≤ 4608 ∧ 0 < d ∧ d < r ∧ a % 3 = 0 ∧ d % 3 ≠ 0 ∧
      affineOrbit f (4608,r) = affineOrbit b (a,d) ∧
      affineOrbit f (4608,r) ≠ none ∧
      affineCredit f (4608,r) ≤ affineCredit b (a,d) ∧
      (∀ k : Fin b, 0 ≤ affineCredit k.val (a,d)) at hvalid
    obtain ⟨ha,hp,hl,hmul,hd,he,hn,hcredit,hpre⟩ := hvalid
    cases hx : affineOrbit f (4608,r) with
    | none => exact (hn hx).elim
    | some pair =>
      obtain ⟨x,y⟩ := pair
      let q := n/4608
      have hrepr : 4608*q+r = n := by dsimp [r,q]; omega
      have hb : affineOrbit b (a,d) = some (x,y) := he.symm.trans hx
      refine ⟨a*q+d,f,b,by omega,?_,?_,?_,?_,?_⟩
      · have := Nat.mul_le_mul_right q ha
        omega
      · simpa [Nat.add_mod, Nat.mul_mod, hmul] using hd
      · rw [← hrepr, ha_orbit _ _ _ _ _ _ hx, ha_orbit _ _ _ _ _ _ hb]
      · rw [← hrepr, ← ha_credit f f 4608 r x y q (Nat.le_refl _) hx,
          ← ha_credit b b a d x y q (Nat.le_refl _) hb]
        exact hcredit
      · intro k hk
        rw [← ha_credit k b a d x y q (Nat.le_of_lt hk) hb]
        exact hpre ⟨k,hk⟩


def H1 : Prop :=
  ∀ n : ℕ, n % 4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ) →
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∃ t : ℕ, (∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ)) < 0

def H2 : Prop :=
  ∀ n : ℕ, n % 4608 ∈ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ) →
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∃ t : ℕ, (∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ)) < 0

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1.H2 := by

  intro h1 h2 n _ hnmods _ _
  let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2
  let w : ℕ → ℤ := fun x => if x % 2 = 0 then -17 else 10
  have hT (x : ℕ) : T x = if x % 2 = 0 then x / 2 else (3*x+1)/2 := rfl
  have negative : ∀ x : ℕ, x % 3 ≠ 0 → ∃ t, (∑ k ∈ Finset.range t, w ((T^[k]) x)) < 0 := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx3
      by_cases small : x ≤ 1
      · have one : x = 1 := by omega
        subst x
        use 2
        rw [show 2 = 1+1 by decide, credit_append]
        norm_num [Finset.sum_range_one, T, w]
      by_cases hx36 : x % 36 ∈ ([7,19,23,31] : List ℕ)
      · by_cases hr1 : x % 4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ)
        · exact h1 x hr1
        · by_cases hr2 : x % 4608 ∈ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ)
          · exact h2 x hr2
          · obtain ⟨m,i,j,_,hm,hm3,hmeet,hd,hpre⟩ :=
              affine_credit_meets_smaller T hT x hx36 hr1 hr2
            exact transfer_negative_credit T w x m i j hmeet hd hpre (ih m hm hm3)
      · exact outside_mod36_negative T hT x (by omega) hx3 hx36 (fun m hm _ hm3 => ih m hm hm3)
  have hres : n % 1024 % 2 = 1 := by
    have hall : ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ).all (fun r => decide (r % 2 = 1)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hnmods)
  let y := (3*n+1)/2
  have hy : y % 3 ≠ 0 := by dsimp [y]; omega
  have preserves (x : ℕ) (hx : x % 3 ≠ 0) : T x % 3 ≠ 0 := by
    rw [hT]
    split <;> omega
  obtain ⟨k,hk⟩ := arbitrarily_negative_credit T w preserves negative 10 y hy
  obtain ⟨m,_,hm⟩ := shortcut_credit_simulates T hT k y
  rw [ordinary_credit_count] at hm
  refine ⟨m, ?_⟩
  change 27*m+10 ≤ 44*((Finset.range m).filter (fun i => (collatzStep^[i]) y % 2 = 0)).card
  dsimp only [w] at hk
  omega

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R2
