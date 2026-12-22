import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H2

Let `n < 10 ^ 21` be an odd primitive abundant number with 8 distinct prime factors, `3 ^ 16 ‖ n`,
`5 ∣ n`, and `¬ 7 ∣ n`. Write `n = 3 ^ 16 * m` with `3 ∤ m`.
Since `(n / 3).Deficient`, the excess `e := σ(n) - 2 * n` satisfies `0 < e < σ(m) < 2 * m`.

We split on whether `3 ∣ σ(m)`:
1. If `3 ∣ σ(m)`, then `3 ∣ e`. Subset sums of `{3 ^ i, 5 * 3 ^ i : 0 ≤ i ≤ 16}` cover every
   multiple of 3 strictly below `4 * 3 ^ 16`. Scaling by the six pairwise-distinct proper divisors
   `1, p1, p1*p2, p1*p2*p3, p1*p2*p3*p4, p1*p2*p3*p4*p5` of the coprime-to-15 part of `m` yields a
   subset of `n.properDivisors` summing to `e`, whose complement sums to `n`, proving `n.Pseudoperfect`.
2. If `¬ 3 ∣ σ(m)`, then every prime `p ∣ m` with `p ≡ 2 (mod 3)` divides `m` to an even power
   (`≥ 2`). In particular `5 ^ 2 ∣ m`, forcing `¬ 11 ∣ m` and `¬ 13 ∣ m` by primitivity
   (`3 ^ 16 * 5 ^ 2 * 11` and `3 ^ 16 * 5 ^ 2 * 13` are abundant). A certified branch-and-bound
   search with exact interval pruning for the 7th prime eliminates all cases.
-/

namespace OMA.E470H4R1H2R1H2

open Finset

private abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def P3 : ℕ := 43046721           -- 3 ^ 16
private def SIG3 : ℕ := 64570081         -- (3 ^ 17 - 1) / 2
private def P3_PREV : ℕ := 14348907      -- 3 ^ 15
private def SIG3_PREV : ℕ := 21523360    -- (3 ^ 16 - 1) / 2
private def MAX_M : ℕ := 23230573125418  -- (10 ^ 21 - 1) / 3 ^ 16

private def sigPow (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private def listProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * listProd xs

private def listSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => sigPow p e * listSig xs

private def TailValid : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | nextP, (p, e) :: xs =>
    nextP ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ (p % 3 = 2 → 2 ≤ e) ∧ TailValid (p + 2) xs

private lemma sigma_eq_sum_divisors (n : ℕ) : sigma n = ∑ d ∈ n.divisors, d := by
  simp [sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_abundant_iff {n : ℕ} : n.Abundant ↔ 2 * n < sigma n := by
  rw [Nat.Abundant, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_deficient_iff {n : ℕ} : n.Deficient ↔ sigma n < 2 * n := by
  rw [Nat.Deficient, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma (p ^ e) = sigPow p e := by
  simp [sigma, sigPow, ArithmeticFunction.sigma_apply_prime_pow hp]

private lemma sigPow_succ (p e : ℕ) : sigPow p (e + 1) = sigPow p e + p ^ (e + 1) := by
  simp [sigPow, Finset.sum_range_succ]

private lemma sigPow_one (p : ℕ) : sigPow p 1 = 1 + p := by
  simp [sigPow, Finset.sum_range_succ]

private lemma sigPow_two (p : ℕ) : sigPow p 2 = 1 + p + p * p := by
  simp [sigPow, Finset.sum_range_succ, pow_two]

private lemma sigPow_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigPow p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp [sigPow]
    omega
  | succ e ih =>
    rw [sigPow_succ, add_mul]
    have h1 : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 2) := by
      have : p ^ (e + 1) * (p - 1 + 1) = p ^ (e + 2) := by
        rw [Nat.sub_add_cancel hp]; ring
      linarith
    linarith

private lemma two_mul_sigma_three_pow (a : ℕ) :
    2 * sigma (3 ^ a) + 1 = 3 ^ (a + 1) := by
  rw [sigma_prime_pow_eq (by decide : Nat.Prime 3)]
  have h := sigPow_mul_pred 3 a (by decide)
  linarith

private lemma sigma_three_pow_succ (a : ℕ) :
    sigma (3 ^ (a + 1)) = 3 * sigma (3 ^ a) + 1 := by
  have h1 := two_mul_sigma_three_pow a
  have h2 := two_mul_sigma_three_pow (a + 1)
  have h3 : 3 ^ (a + 1 + 1) = 3 * 3 ^ (a + 1) := by rw [pow_succ, mul_comm]
  omega

private lemma sigma_three_pow_16 : sigma (3 ^ 16) = SIG3 := by
  have h := two_mul_sigma_three_pow 16
  have hval : 2 * SIG3 + 1 = 3 ^ 17 := by norm_num [SIG3]
  omega

private lemma sigma_three_pow_15 : sigma (3 ^ 15) = SIG3_PREV := by
  have h := two_mul_sigma_three_pow 15
  have hval : 2 * SIG3_PREV + 1 = 3 ^ 16 := by norm_num [SIG3_PREV]
  omega

private lemma sigPow_mul_pred_lt {p q e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigPow p e * (q - 1) < p ^ e * q := by
  have h1 := sigPow_mul_pred p e (by omega)
  have h2 : sigPow p e * (p - 1) < p ^ e * p := by
    rw [← pow_succ]
    omega
  have h3 : (q - 1) * p ≤ q * (p - 1) := by
    have : (q - 1) * p + p = q * p := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have : q * (p - 1) + q = q * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hp0 : 0 < p := by omega
  nlinarith

private lemma three_dvd_sigPow_of_mod_two_odd {p e : ℕ} (hp3 : p % 3 = 2) (he : Odd e) :
    3 ∣ sigPow p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    change 3 ∣ sigPow p 1
    rw [sigPow_one]
    omega
  | succ k ih =>
    have hstep : sigPow p (2 * (k + 1) + 1) =
        sigPow p (2 * k + 1) + p ^ (2 * k + 2) * (1 + p) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, sigPow_succ, h2, sigPow_succ]
      ring
    rw [hstep]
    apply dvd_add ih
    exact dvd_mul_of_dvd_right (by omega : 3 ∣ 1 + p) _

/- ### Branch 1: Algebraic subset-sum covering when `3 ∣ σ(m)` -/

private def baseSet (a : ℕ) : Finset ℕ :=
  (range (a + 1)).image (fun i => 3 ^ i) ∪ (range (a + 1)).image (fun i => 5 * 3 ^ i)

private lemma mem_baseSet_dvd {a x : ℕ} (hx : x ∈ baseSet a) : x ∣ 3 ^ a * 5 := by
  simp only [baseSet, mem_union, mem_image, mem_range] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact (Nat.pow_dvd_pow 3 (by omega : i ≤ a)).trans (dvd_mul_right _ _)
  · rw [mul_comm]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega : i ≤ a)) 5

private def Reach (a k : ℕ) : Prop :=
  ∃ s ⊆ baseSet a, ∑ x ∈ s, x = k

private lemma reach_zero (a : ℕ) : Reach a 0 :=
  ⟨∅, empty_subset _, by simp⟩

private lemma reach_one (a : ℕ) : Reach a 1 := by
  refine ⟨{1}, ?_, by simp⟩
  intro x hx
  simp only [mem_singleton] at hx
  subst hx
  simp only [baseSet, mem_union, mem_image, mem_range]
  exact Or.inl ⟨0, by omega, by simp⟩

private lemma reach_step {a y d : ℕ} (hy : Reach a y)
    (hd : d = 0 ∨ d = 1 ∨ d = 5 ∨ d = 6) : Reach (a + 1) (3 * y + d) := by
  obtain ⟨s, hs_sub, hs_sum⟩ := hy
  let s' : Finset ℕ := s.image (fun x => 3 * x)
  have hs'_sub : s' ⊆ baseSet (a + 1) := by
    intro z hz
    simp only [s', mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxb := hs_sub hx
    simp only [baseSet, mem_union, mem_image, mem_range] at hxb ⊢
    rcases hxb with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i + 1, by omega, by rw [pow_succ, mul_comm]⟩
    · exact Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩
  have hs'_sum : ∑ z ∈ s', z = 3 * y := by
    rw [Finset.sum_image (fun x _ y _ h => by omega), ← Finset.mul_sum, hs_sum]
  have hs'_dvd : ∀ z ∈ s', 3 ∣ z := by
    intro z hz
    simp only [s', mem_image] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact dvd_mul_right 3 x
  have h1_mem : 1 ∈ baseSet (a + 1) := by
    simp only [baseSet, mem_union, mem_image, mem_range]
    exact Or.inl ⟨0, by omega, by simp⟩
  have h5_mem : 5 ∈ baseSet (a + 1) := by
    simp only [baseSet, mem_union, mem_image, mem_range]
    exact Or.inr ⟨0, by omega, by simp⟩
  have h1_not : 1 ∉ s' := fun h => by have := hs'_dvd 1 h; omega
  have h5_not : 5 ∉ s' := fun h => by have := hs'_dvd 5 h; omega
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨s', hs'_sub, by omega⟩
  · refine ⟨insert 1 s', insert_subset h1_mem hs'_sub, ?_⟩
    rw [sum_insert h1_not, hs'_sum]; omega
  · refine ⟨insert 5 s', insert_subset h5_mem hs'_sub, ?_⟩
    rw [sum_insert h5_not, hs'_sum]; omega
  · refine ⟨insert 1 (insert 5 s'), insert_subset h1_mem (insert_subset h5_mem hs'_sub), ?_⟩
    have h1_not2 : 1 ∉ insert 5 s' := by
      simp only [mem_insert, not_or]
      exact ⟨by decide, h1_not⟩
    rw [sum_insert h1_not2, sum_insert h5_not, hs'_sum]; omega

private lemma reach_or_sub_two : ∀ a k, k < 4 * 3 ^ a → Reach a k ∨ (2 ≤ k ∧ Reach a (k - 2))
  | 0, k, hk => by
    have hk4 : k < 4 := by simpa using hk
    interval_cases k
    · exact Or.inl (reach_zero 0)
    · exact Or.inl (reach_one 0)
    · exact Or.inr ⟨by decide, reach_zero 0⟩
    · exact Or.inr ⟨by decide, reach_one 0⟩
  | a + 1, k, hk => by
    have hq_lt : k / 3 < 4 * 3 ^ a := by
      have : 4 * 3 ^ (a + 1) = 3 * (4 * 3 ^ a) := by rw [pow_succ]; ring
      omega
    have hmod : k % 3 < 3 := Nat.mod_lt k (by decide)
    have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    rcases reach_or_sub_two a (k / 3) hq_lt with h1 | ⟨hq2, h2⟩
    · interval_cases hr : k % 3
      · exact Or.inl (by rw [hdiv]; exact reach_step h1 (Or.inl rfl))
      · exact Or.inl (by rw [hdiv]; exact reach_step h1 (Or.inr (Or.inl rfl)))
      · refine Or.inr ⟨by omega, ?_⟩
        have heq : k - 2 = 3 * (k / 3) + 0 := by omega
        rw [heq]
        exact reach_step h1 (Or.inl rfl)
    · interval_cases hr : k % 3
      · refine Or.inl ?_
        have heq : k = 3 * (k / 3 - 2) + 6 := by omega
        rw [heq]
        exact reach_step h2 (Or.inr (Or.inr (Or.inr rfl)))
      · refine Or.inr ⟨by omega, ?_⟩
        have heq : k - 2 = 3 * (k / 3 - 2) + 5 := by omega
        rw [heq]
        exact reach_step h2 (Or.inr (Or.inr (Or.inl rfl)))
      · refine Or.inr ⟨by omega, ?_⟩
        have heq : k - 2 = 3 * (k / 3 - 2) + 6 := by omega
        rw [heq]
        exact reach_step h2 (Or.inr (Or.inr (Or.inr rfl)))

private lemma reach_three_mul {a k : ℕ} (ha : 1 ≤ a) (hk : k < 4 * 3 ^ (a - 1)) :
    Reach a (3 * k) := by
  have ha_eq : a - 1 + 1 = a := Nat.sub_add_cancel ha
  rw [← ha_eq]
  rcases reach_or_sub_two (a - 1) k hk with h1 | ⟨hk2, h2⟩
  · simpa using reach_step h1 (Or.inl rfl)
  · have heq : 3 * k = 3 * (k - 2) + 6 := by omega
    rw [heq]
    exact reach_step h2 (Or.inr (Or.inr (Or.inr rfl)))

private def CoversMultiplesOfThree (A : Finset ℕ) (M : ℕ) : Prop :=
  ∀ k ≤ M, ∃ s ⊆ A, ∑ x ∈ s, x = 3 * k

private lemma covers_scale_base {a d : ℕ} (ha : 1 ≤ a) (hd : 0 < d) :
    ∀ v ≤ 4 * 3 ^ (a - 1) - 1,
      ∃ t ⊆ (baseSet a).image (fun x => d * x), ∑ x ∈ t, x = 3 * (d * v) := by
  intro v hv
  have hv_lt : v < 4 * 3 ^ (a - 1) := by
    have : 0 < 3 ^ (a - 1) := pow_pos (by decide : 0 < 3) (a - 1)
    omega
  obtain ⟨s, hs_sub, hs_sum⟩ := reach_three_mul ha hv_lt
  refine ⟨s.image (fun x => d * x), image_subset_image hs_sub, ?_⟩
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd h),
    ← Finset.mul_sum, hs_sum]
  ring

private lemma covers_extend {A : Finset ℕ} {a m0 d : ℕ}
    (ha : 1 ≤ a) (hd : 0 < d)
    (hA : CoversMultiplesOfThree A m0)
    (hdisj : Disjoint A ((baseSet a).image (fun x => d * x)))
    (hoverlap : d ≤ m0 + 1) :
    CoversMultiplesOfThree (A ∪ (baseSet a).image (fun x => d * x))
      (m0 + d * (4 * 3 ^ (a - 1) - 1)) := by
  set k0 := 4 * 3 ^ (a - 1) - 1
  intro k hk
  by_cases hle : k ≤ d * k0
  · have hv_le : k / d ≤ k0 := Nat.div_le_of_le_mul hle
    have hu_le : k % d ≤ m0 := by
      have := Nat.mod_lt k hd
      omega
    have huv : k % d + d * (k / d) = k := by
      have := Nat.div_add_mod k d
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hA (k % d) hu_le
    obtain ⟨t, ht_sub, ht_sum⟩ := covers_scale_base ha hd (k / d) hv_le
    refine ⟨s ∪ t, union_subset_union hs_sub ht_sub, ?_⟩
    rw [sum_union (hdisj.mono hs_sub ht_sub), hs_sum, ht_sum]
    omega
  · have hu_le : k - d * k0 ≤ m0 := by omega
    have huv : (k - d * k0) + d * k0 = k := by omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hA (k - d * k0) hu_le
    obtain ⟨t, ht_sub, ht_sum⟩ := covers_scale_base ha hd k0 (le_refl k0)
    refine ⟨s ∪ t, union_subset_union hs_sub ht_sub, ?_⟩
    rw [sum_union (hdisj.mono hs_sub ht_sub), hs_sum, ht_sum]
    omega

private lemma disjoint_scaled_baseSet {a d1 d2 q : ℕ}
    (hcop : Nat.Coprime (3 ^ a * 5) q)
    (hd1 : d1 ∣ q) (hd2 : d2 ∣ q) (hne : d1 ≠ d2) :
    Disjoint ((baseSet a).image (fun x => d1 * x)) ((baseSet a).image (fun x => d2 * x)) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [mem_image] at hz1 hz2
  obtain ⟨x1, hx1, rfl⟩ := hz1
  obtain ⟨x2, hx2, hEq⟩ := hz2
  have hcop12 : Nat.Coprime d1 x2 :=
    (hcop.coprime_dvd_left (mem_baseSet_dvd hx2)).coprime_dvd_right hd1 |>.symm
  have hcop21 : Nat.Coprime d2 x1 :=
    (hcop.coprime_dvd_left (mem_baseSet_dvd hx1)).coprime_dvd_right hd2 |>.symm
  have hd1_dvd : d1 ∣ d2 := hcop12.dvd_of_dvd_mul_right ⟨x1, hEq⟩
  have hd2_dvd : d2 ∣ d1 := hcop21.dvd_of_dvd_mul_right ⟨x2, hEq.symm⟩
  exact hne (Nat.dvd_antisymm hd1_dvd hd2_dvd)

/- ### Branch 2: 17598-node certified DFS when `¬ 3 ∣ σ(m)` -/

private lemma listProd_pos : ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → 0 < listProd xs
  | _, [], _ => by simp [listProd]
  | _, (p, e) :: xs, ⟨_, hp, _, _, _, htail⟩ => by
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp.pos e) (listProd_pos htail)

private lemma tailValid_mono {a b : ℕ} {xs : List (ℕ × ℕ)} (hab : a ≤ b) (hv : TailValid b xs) :
    TailValid a xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    exact ⟨hab.trans hv.1, hv.2⟩

private lemma not_dvd_listProd_of_lt :
    ∀ {b p : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → p.Prime → p < b → ¬ p ∣ listProd xs
  | _, _, [], _, hp, _ => by
    simp [listProd]
    exact hp.ne_one
  | _, p, (q, e) :: xs, ⟨hbq, hq, _, _, _, htail⟩, hp, hpb => by
    simp only [listProd]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hpq : p ∣ q := hp.dvd_of_dvd_pow h1
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      omega
    · exact not_dvd_listProd_of_lt htail hp (by omega) h2

private lemma sigma_listProd_eq_listSig :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → sigma (listProd xs) = listSig xs
  | _, [], _ => by simp [sigma, listProd, listSig]
  | _, (p, e) :: xs, ⟨_, hp, _, _, _, htail⟩ => by
    simp only [listProd, listSig]
    have hndvd : ¬ p ∣ listProd xs := not_dvd_listProd_of_lt htail hp (by omega)
    have hcop : Nat.Coprime (p ^ e) (listProd xs) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    rw [sigma_mul_of_coprime hcop, sigma_prime_pow_eq hp e, sigma_listProd_eq_listSig htail]

private lemma tailValid_append {b : ℕ} {xs ys : List (ℕ × ℕ)} (hv : TailValid b (xs ++ ys)) :
    TailValid b xs ∧ ∃ c, TailValid c ys := by
  induction xs generalizing b with
  | nil => exact ⟨trivial, b, hv⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    obtain ⟨h1, h2, h3, h4, h5, htail⟩ := hv
    obtain ⟨hxs, c, hys⟩ := ih htail
    exact ⟨⟨h1, h2, h3, h4, h5, hxs⟩, c, hys⟩

private lemma listProd_append (xs ys : List (ℕ × ℕ)) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    simp [listProd, ih, mul_assoc]

private lemma listSig_append (xs ys : List (ℕ × ℕ)) :
    listSig (xs ++ ys) = listSig xs * listSig ys := by
  induction xs with
  | nil => simp [listSig]
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    simp [listSig, ih, mul_assoc]

private lemma listProd_gt_one {b : ℕ} {xs : List (ℕ × ℕ)} (hv : TailValid b xs) (hne : xs ≠ []) :
    1 < listProd xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    obtain ⟨_, hp, _, he, _, htail⟩ := hv
    have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
    have hpos : 0 < listProd xs := listProd_pos htail
    simp only [listProd]
    nlinarith

private def hasSmallFactor (n : ℕ) : Bool :=
  (3 < n && n % 3 == 0) ||
  (5 < n && n % 5 == 0) ||
  (7 < n && n % 7 == 0) ||
  (11 < n && n % 11 == 0) ||
  (13 < n && n % 13 == 0) ||
  (17 < n && n % 17 == 0) ||
  (19 < n && n % 19 == 0)

private lemma not_prime_of_hasSmallFactor {n : ℕ} (h : hasSmallFactor n = true) : ¬ n.Prime := by
  intro hp
  unfold hasSmallFactor at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 17 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 19 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega

private def tailMinProd (nextP : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => nextP * tailMinProd (nextP + 2) r

private def tailUbNum (nextP : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => nextP * tailUbNum (nextP + 2) r

private def tailUbDen (nextP : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (nextP - 1) * tailUbDen (nextP + 2) r

private lemma tailMinProd_le_listProd :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)}, TailValid nextP xs →
      tailMinProd nextP xs.length ≤ listProd xs
  | _, [], _ => by simp [tailMinProd, listProd]
  | nextP, (p, e) :: xs, ⟨hnp, hp, _, he, _, htail⟩ => by
    simp only [List.length_cons, tailMinProd, listProd]
    have hpe : nextP ≤ p ^ e := hnp.trans (Nat.le_self_pow he.ne' p)
    have hrest : tailMinProd (nextP + 2) xs.length ≤ listProd xs :=
      tailMinProd_le_listProd (tailValid_mono (by omega) htail)
    exact Nat.mul_le_mul hpe hrest

private lemma tailUbDen_pos (a k : ℕ) (ha : 2 ≤ a) : 0 < tailUbDen a k := by
  induction k generalizing a with
  | zero => simp [tailUbDen]
  | succ k ih =>
    simp only [tailUbDen]
    exact Nat.mul_pos (by omega) (ih (a + 2) (by omega))

private lemma listSig_mul_tailUbDen_lt :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)}, 2 ≤ nextP → TailValid nextP xs → xs ≠ [] →
      listSig xs * tailUbDen nextP xs.length < listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, hne => (hne rfl).elim
  | nextP, (p, e) :: xs, h2, ⟨hnp, hp, _, he, _, htail⟩, _ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hhead : sigPow p e * (nextP - 1) < p ^ e * nextP := sigPow_mul_pred_lt h2 hnp
    cases xs with
    | nil =>
      simp only [List.length_nil, listSig, listProd, tailUbDen, tailUbNum, mul_one]
      exact hhead
    | cons y ys =>
      have hrest := listSig_mul_tailUbDen_lt (by omega : 2 ≤ nextP + 2)
        (tailValid_mono (by omega) htail) (by simp)
      have hmul : (sigPow p e * (nextP - 1)) * (listSig (y :: ys) * tailUbDen (nextP + 2) (y :: ys).length) <
          (p ^ e * nextP) * (listProd (y :: ys) * tailUbNum (nextP + 2) (y :: ys).length) :=
        Nat.mul_lt_mul_of_lt_of_lt hhead hrest
      calc sigPow p e * listSig (y :: ys) * ((nextP - 1) * tailUbDen (nextP + 2) (y :: ys).length)
          = (sigPow p e * (nextP - 1)) * (listSig (y :: ys) * tailUbDen (nextP + 2) (y :: ys).length) := by ring
        _ < (p ^ e * nextP) * (listProd (y :: ys) * tailUbNum (nextP + 2) (y :: ys).length) := hmul
        _ = p ^ e * listProd (y :: ys) * (nextP * tailUbNum (nextP + 2) (y :: ys).length) := by ring

private def checkBase (nextP curM curSig : ℕ) : Bool :=
  if curM * nextP * nextP ≤ MAX_M then false
  else
    let dHi := 2 * P3 * curM - SIG3 * curSig
    let dLo := 2 * P3_PREV * curM - SIG3_PREV * curSig
    if dHi == 0 || dLo == 0 then false
    else
      let pLo := max nextP (SIG3_PREV * curSig / dLo + 1)
      let pHi := min (MAX_M / curM) ((SIG3 * curSig - 1) / dHi)
      decide (pHi < pLo)

private lemma checkBase_sound {nextP curM curSig p e : ℕ}
    (hchk : checkBase nextP curM curSig = true)
    (hcur_pos : 0 < curM) (hnp : nextP ≤ p) (hp1 : 1 ≤ p) (he : 0 < e)
    (hmax : curM * p ^ e ≤ MAX_M)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e))
    (hdef_prev : SIG3_PREV * (curSig * sigPow p e) < 2 * P3_PREV * (curM * p ^ e)) : False := by
  by_cases hsq : curM * nextP * nextP ≤ MAX_M
  · simp [checkBase, hsq] at hchk
  have he1 : e = 1 := by
    by_contra hne
    have hge2 : 2 ≤ e := by omega
    have hp2 : nextP * nextP ≤ p ^ e := by
      calc nextP * nextP ≤ p * p := Nat.mul_le_mul hnp hnp
        _ = p ^ 2 := by ring
        _ ≤ p ^ e := Nat.pow_le_pow_right hp1 hge2
    have hle : curM * nextP * nextP ≤ curM * p ^ e := by
      calc curM * nextP * nextP = curM * (nextP * nextP) := by ring
        _ ≤ curM * p ^ e := Nat.mul_le_mul_left curM hp2
    omega
  subst he1
  rw [pow_one] at hmax hab hdef_prev
  rw [sigPow_one] at hab hdef_prev
  by_cases hd0 : (2 * P3 * curM - SIG3 * curSig == 0 || 2 * P3_PREV * curM - SIG3_PREV * curSig == 0) = true
  · simp [checkBase, hsq, hd0] at hchk
  have hd_pos : 0 < 2 * P3 * curM - SIG3 * curSig ∧ 0 < 2 * P3_PREV * curM - SIG3_PREV * curSig := by
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hd0
    omega
  have hdHi_mul : (2 * P3 * curM - SIG3 * curSig) * p + SIG3 * curSig * p = 2 * P3 * curM * p := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have hdLo_mul : (2 * P3_PREV * curM - SIG3_PREV * curSig) * p + SIG3_PREV * curSig * p =
      2 * P3_PREV * curM * p := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have h1 : SIG3 * (curSig * (1 + p)) = SIG3 * curSig + SIG3 * curSig * p := by ring
  have h2 : 2 * P3 * (curM * p) = 2 * P3 * curM * p := by ring
  have h3 : SIG3_PREV * (curSig * (1 + p)) = SIG3_PREV * curSig + SIG3_PREV * curSig * p := by ring
  have h4 : 2 * P3_PREV * (curM * p) = 2 * P3_PREV * curM * p := by ring
  have hp_hi1 : p ≤ MAX_M / curM := (Nat.le_div_iff_mul_le hcur_pos).mpr (by rw [mul_comm]; exact hmax)
  have hp_hi2 : p ≤ (SIG3 * curSig - 1) / (2 * P3 * curM - SIG3 * curSig) := by
    rw [Nat.le_div_iff_mul_le hd_pos.1, mul_comm]
    omega
  have hp_lo2 : SIG3_PREV * curSig / (2 * P3_PREV * curM - SIG3_PREV * curSig) + 1 ≤ p := by
    have hlt : SIG3_PREV * curSig / (2 * P3_PREV * curM - SIG3_PREV * curSig) < p := by
      rw [Nat.div_lt_iff_lt_mul hd_pos.2]
      rw [mul_comm p]
      omega
    omega
  simp only [checkBase, hsq, hd0, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk
  omega

private def checkPow (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | expFuel + 1, rem, p, nextP, curM, curSig, pe, sigPe =>
    if MAX_M < curM * pe * tailMinProd nextP rem then true
    else
      f (curM * pe) (curSig * sigPe) &&
      checkPow f expFuel rem p nextP curM curSig (pe * p) (sigPe + pe * p)

private lemma checkPow_sound {f : ℕ → ℕ → Bool} {expFuel rem p nextP curM curSig k : ℕ}
    {ys : List (ℕ × ℕ)} (hp : 1 ≤ p) (hrem : ys.length = rem) (hvy : TailValid nextP ys)
    (hf : f (curM * p ^ k) (curSig * sigPow p k) = true →
      curM * p ^ k * listProd ys ≤ MAX_M → False) :
    ∀ e, 1 ≤ e → e ≤ k →
      checkPow f expFuel rem p nextP curM curSig (p ^ e) (sigPow p e) = true →
      curM * p ^ k * listProd ys ≤ MAX_M → False := by
  induction expFuel with
  | zero =>
    intro e _ _ hchk _
    exact Bool.false_ne_true hchk
  | succ expFuel ih =>
    intro e he hek hchk hmax
    unfold checkPow at hchk
    split_ifs at hchk with hbig
    · have hpow : p ^ e ≤ p ^ k := Nat.pow_le_pow_right hp hek
      have htail : tailMinProd nextP rem ≤ listProd ys := by
        rw [← hrem]
        exact tailMinProd_le_listProd hvy
      have hle1 : curM * p ^ e ≤ curM * p ^ k := Nat.mul_le_mul_left curM hpow
      have hle2 : curM * p ^ e * tailMinProd nextP rem ≤ curM * p ^ k * listProd ys :=
        Nat.mul_le_mul hle1 htail
      omega
    · simp only [Bool.and_eq_true] at hchk
      rcases Nat.eq_or_lt_of_le hek with rfl | hlt
      · exact hf hchk.1 hmax
      · have hpe : p ^ e * p = p ^ (e + 1) := (pow_succ p e).symm
        rw [hpe, ← sigPow_succ] at hchk
        exact ih (e + 1) (by omega) (by omega) hchk.2 hmax

private def checkBox : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, rem, nextP, curM, curSig =>
    if 2 * P3 * curM ≤ SIG3 * curSig then true
    else if MAX_M < curM * tailMinProd nextP rem then true
    else if 3 * curSig * tailUbNum nextP rem ≤ 4 * curM * tailUbDen nextP rem then true
    else if rem == 1 then checkBase nextP curM curSig
    else if hasSmallFactor nextP then
      checkBox fuel rem (nextP + 2) curM curSig
    else
      let pe0 := if nextP % 3 == 2 then nextP * nextP else nextP
      let sp0 := if nextP % 3 == 2 then 1 + nextP + nextP * nextP else 1 + nextP
      checkBox fuel rem (nextP + 2) curM curSig &&
      checkPow (checkBox fuel (rem - 1) (nextP + 2)) 16 (rem - 1) nextP (nextP + 2) curM curSig pe0 sp0

private lemma checkBox_sound :
    ∀ {fuel rem nextP curM curSig : ℕ} {xs : List (ℕ × ℕ)},
      checkBox fuel rem nextP curM curSig = true →
      0 < curM → 2 ≤ nextP → Odd nextP →
      1 ≤ rem → xs.length = rem → TailValid nextP xs →
      curM * listProd xs ≤ MAX_M →
      4 * (curM * listProd xs) < 3 * (curSig * listSig xs) →
      2 * P3 * (curM * listProd xs) < SIG3 * (curSig * listSig xs) →
      SIG3_PREV * (curSig * listSig xs) < 2 * P3_PREV * (curM * listProd xs) →
      (∀ pref suf, xs = pref ++ suf → suf ≠ [] →
        SIG3 * (curSig * listSig pref) < 2 * P3 * (curM * listProd pref)) →
      False := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ hchk _ _ _ _ _ _ _ _ _ _ _
    exact Bool.false_ne_true hchk
  | succ fuel ih =>
    intro rem nextP curM curSig xs hchk hcur_pos h2 hodd_np hrem1 hlen htv hmax hab hab3 hdef3 hpref
    have hxs_ne : xs ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    have hcur_lt : SIG3 * curSig < 2 * P3 * curM := by
      have h0 := hpref [] xs rfl hxs_ne
      simpa [listSig, listProd] using h0
    by_cases h1 : 2 * P3 * curM ≤ SIG3 * curSig
    · omega
    by_cases h2_big : MAX_M < curM * tailMinProd nextP rem
    · have hmp : tailMinProd nextP rem ≤ listProd xs := by
        rw [← hlen]
        exact tailMinProd_le_listProd htv
      have hle : curM * tailMinProd nextP rem ≤ curM * listProd xs := Nat.mul_le_mul_left curM hmp
      omega
    by_cases h3_ub : 3 * curSig * tailUbNum nextP rem ≤ 4 * curM * tailUbDen nextP rem
    · have hub := listSig_mul_tailUbDen_lt h2 htv hxs_ne
      rw [hlen] at hub
      have hden_pos : 0 < tailUbDen nextP rem := tailUbDen_pos nextP rem h2
      have hlp_pos : 0 < listProd xs := listProd_pos htv
      have hsig_pos : 0 < curSig := by
        by_contra h0
        have hcs0 : curSig = 0 := by omega
        rw [hcs0] at hab
        omega
      have hstep1 : 4 * (curM * listProd xs) * tailUbDen nextP rem <
          3 * (curSig * listSig xs) * tailUbDen nextP rem :=
        Nat.mul_lt_mul_of_pos_right hab hden_pos
      have hstep2 : 3 * (curSig * listSig xs) * tailUbDen nextP rem <
          3 * curSig * (listProd xs * tailUbNum nextP rem) := by
        have hmul := Nat.mul_lt_mul_of_pos_left hub (by positivity : 0 < 3 * curSig)
        linarith
      have hstep3 : 4 * curM * tailUbDen nextP rem * listProd xs <
          3 * curSig * tailUbNum nextP rem * listProd xs := by
        linarith
      have hstep4 : 4 * curM * tailUbDen nextP rem < 3 * curSig * tailUbNum nextP rem :=
        Nat.lt_of_mul_lt_mul_right hstep3
      omega
    by_cases h4_rem : rem = 1
    · subst h4_rem
      simp only [checkBox, h1, h2_big, h3_ub, ↓reduceIte, beq_self_eq_true] at hchk
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        cases ys with
        | nil =>
          obtain ⟨p, e⟩ := x
          obtain ⟨hnp, hp, _, he, _, _⟩ := htv
          simp only [listProd, listSig, mul_one] at hmax hab3 hdef3
          exact checkBase_sound hchk hcur_pos hnp hp.one_lt.le he hmax hab3 hdef3
        | cons _ _ => simp at hlen
    by_cases h5_sf : hasSmallFactor nextP = true
    · simp only [checkBox, h1, h2_big, h3_ub, h4_rem, h5_sf, ↓reduceIte, beq_iff_eq] at hchk
      cases xs with
      | nil => exact (hxs_ne rfl).elim
      | cons x ys =>
        obtain ⟨p, e⟩ := x
        obtain ⟨hnp, hp, hpo, he, hmod2, htail⟩ := htv
        have hne_p : nextP ≠ p := by
          rintro rfl
          exact not_prime_of_hasSmallFactor h5_sf hp
        have hnp2 : nextP + 2 ≤ p := by
          obtain ⟨a, ha⟩ := hodd_np
          obtain ⟨b, hb⟩ := hpo
          omega
        exact ih hchk hcur_pos (by omega) (by obtain ⟨a, ha⟩ := hodd_np; exact ⟨a + 1, by omega⟩)
          hrem1 hlen ⟨hnp2, hp, hpo, he, hmod2, htail⟩ hmax hab hab3 hdef3 hpref
    · simp only [checkBox, h1, h2_big, h3_ub, h4_rem, h5_sf, ↓reduceIte, beq_iff_eq,
        Bool.false_eq_true, Bool.and_eq_true] at hchk
      cases xs with
      | nil => exact (hxs_ne rfl).elim
      | cons x ys =>
        obtain ⟨p, e⟩ := x
        obtain ⟨hnp, hp, hpo, he, hmod2, htail⟩ := htv
        have hodd_np2 : Odd (nextP + 2) := by
          obtain ⟨a, ha⟩ := hodd_np
          exact ⟨a + 1, by omega⟩
        rcases Nat.eq_or_lt_of_le hnp with rfl | hlt
        · have hylen : ys.length = rem - 1 := by simp at hlen; omega
          have hrem_sub : 1 ≤ rem - 1 := by omega
          have hcur_pos' : 0 < curM * nextP ^ e := Nat.mul_pos hcur_pos (pow_pos hp.pos e)
          by_cases hm3 : nextP % 3 = 2
          · have he2 : 2 ≤ e := hmod2 hm3
            have hchk_pow : checkPow (checkBox fuel (rem - 1) (nextP + 2)) 16 (rem - 1) nextP (nextP + 2)
                curM curSig (nextP ^ 2) (sigPow nextP 2) = true := by
              simpa [hm3, pow_two, sigPow_two] using hchk.2
            refine checkPow_sound (k := e) (by omega : 1 ≤ nextP) hylen htail ?_ 2 (by decide) he2 hchk_pow ?_
            · intro hf_ok hmax'
              refine ih hf_ok hcur_pos' (by omega) hodd_np2 hrem_sub hylen htail hmax' ?_ ?_ ?_ ?_
              · simpa [listProd, listSig, mul_assoc] using hab
              · simpa [listProd, listSig, mul_assoc] using hab3
              · simpa [listProd, listSig, mul_assoc] using hdef3
              · intro pref suf hys hsuf
                have hfull := hpref ((nextP, e) :: pref) suf (by simp [hys]) hsuf
                simpa [listProd, listSig, mul_assoc] using hfull
            · simpa [listProd, mul_assoc] using hmax
          · have hchk_pow : checkPow (checkBox fuel (rem - 1) (nextP + 2)) 16 (rem - 1) nextP (nextP + 2)
                curM curSig (nextP ^ 1) (sigPow nextP 1) = true := by
              simpa [hm3, pow_one, sigPow_one] using hchk.2
            refine checkPow_sound (k := e) (by omega : 1 ≤ nextP) hylen htail ?_ 1 (le_refl 1) he hchk_pow ?_
            · intro hf_ok hmax'
              refine ih hf_ok hcur_pos' (by omega) hodd_np2 hrem_sub hylen htail hmax' ?_ ?_ ?_ ?_
              · simpa [listProd, listSig, mul_assoc] using hab
              · simpa [listProd, listSig, mul_assoc] using hab3
              · simpa [listProd, listSig, mul_assoc] using hdef3
              · intro pref suf hys hsuf
                have hfull := hpref ((nextP, e) :: pref) suf (by simp [hys]) hsuf
                simpa [listProd, listSig, mul_assoc] using hfull
            · simpa [listProd, mul_assoc] using hmax
        · have hnp2 : nextP + 2 ≤ p := by
            obtain ⟨a, ha⟩ := hodd_np
            obtain ⟨b, hb⟩ := hpo
            omega
          exact ih hchk.1 hcur_pos (by omega) hodd_np2 hrem1 hlen
            ⟨hnp2, hp, hpo, he, hmod2, htail⟩ hmax hab hab3 hdef3 hpref

private def checkCase2 : Bool :=
  checkPow (checkBox 145 6 17) 18 6 5 17 1 1 25 31

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem checkCase2_ok : checkCase2 = true := by
  decide +kernel

private lemma tailValid_of_sorted {xs : List (ℕ × ℕ)} {b : ℕ}
    (hlo : ∀ x ∈ xs, b ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ (x.1 % 3 = 2 → 2 ≤ x.2))
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailValid b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    have hbp : b ≤ p := hlo (p, e) (by simp)
    obtain ⟨hp, hpo, he, hm2⟩ := hlocal (p, e) (by simp)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hbp, hp, hpo, he, hm2, ih ?_ (fun z hz => hlocal z (List.mem_cons_of_mem _ hz)) htail⟩
    intro z hz
    have hlt : p < z.1 := hhead z hz
    have hzo : Odd z.1 := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
    obtain ⟨a, ha⟩ := hpo
    obtain ⟨c, hc⟩ := hzo
    omega

private lemma dvd_sigma_of_mem_primeFactors {m p : ℕ} (hm : m ≠ 0) (hp : p ∈ m.primeFactors) :
    sigma (p ^ m.factorization p) ∣ sigma m := by
  let f : ℕ → ℕ := fun r => r ^ m.factorization r
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hm_eq : m = f p * ∏ r ∈ m.primeFactors.erase p, f r := by
    have h1 := Nat.prod_primeFactors_pow_factorization hm
    rw [← Finset.mul_prod_erase _ _ hp] at h1
    exact h1
  have hcop : Nat.Coprime (f p) (∏ r ∈ m.primeFactors.erase p, f r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hr' := Finset.mem_erase.mp hr
    exact ((Nat.coprime_primes hp_prime (Nat.prime_of_mem_primeFactors hr'.2)).mpr hr'.1.symm).pow _ _
  conv_rhs => rw [hm_eq, sigma_mul_of_coprime hcop]
  exact dvd_mul_right _ _

theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro n hn_lt hodd habund hdef h3dvd hcard h5dvd h7ndvd ha16
  have hn_pos : 0 < n := hodd.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set a := n.factorization 3 with ha_def
  set m := n / 3 ^ a with hm_def
  have h3a_dvd : 3 ^ a ∣ n := Nat.ordProj_dvd n 3
  have hnm : n = 3 ^ a * m := (Nat.mul_div_cancel' h3a_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hnm
    exact hn_ne hnm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_not3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn_ne
  have hcop3m : Nat.Coprime (3 ^ a) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left a
  have hm_odd : Odd m := hodd.of_dvd_nat ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩
  have h5m : 5 ∣ m := by
    have hcop53 : Nat.Coprime 5 (3 ^ a) :=
      ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right a
    rw [hnm] at h5dvd
    exact hcop53.dvd_mul_left.mp h5dvd
  have h7m : ¬ 7 ∣ m := fun h => h7ndvd (h.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩)
  have h3a_eq : 3 ^ a = P3 := by rw [ha16]; norm_num [P3]
  have h3am_eq : 3 ^ (a - 1) = P3_PREV := by rw [ha16]; norm_num [P3_PREV]
  have hsig3a_eq : sigma (3 ^ a) = SIG3 := by rw [ha16]; exact sigma_three_pow_16
  have hsig3am_eq : sigma (3 ^ (a - 1)) = SIG3_PREV := by rw [ha16]; exact sigma_three_pow_15
  have hm_le : m ≤ MAX_M := by
    by_contra hgt
    have hval : 10 ^ 21 ≤ P3 * (MAX_M + 1) := by norm_num [P3, MAX_M]
    have h1 : P3 * (MAX_M + 1) ≤ P3 * m := Nat.mul_le_mul_left _ (Nat.lt_of_not_ge hgt)
    have h2 : 10 ^ 21 ≤ n := by rw [hnm, h3a_eq]; exact hval.trans h1
    exact not_le_of_gt hn_lt h2
  -- primeFactors of m has card 7
  have hm_pf : m.primeFactors = n.primeFactors.erase 3 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpm, _⟩
      refine ⟨?_, hp, hpm.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩, hn_ne⟩
      rintro rfl
      exact hm_not3 hpm
    · rintro ⟨hp3, hp, hpn, _⟩
      refine ⟨hp, ?_, hm_ne⟩
      rw [hnm] at hpn
      have hcop3p : Nat.Coprime p (3 ^ a) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hp3).pow_right a
      exact hcop3p.dvd_mul_left.mp hpn
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hn_ne⟩
  have hm_card : m.primeFactors.card = 7 := by
    rw [hm_pf, Finset.card_erase_of_mem h3_mem, hcard]
  -- Factor out 5^b from m: m = 5^b * q
  set b := m.factorization 5 with hb_def
  set q := m / 5 ^ b with hq_def
  have h5b_dvd : 5 ^ b ∣ m := Nat.ordProj_dvd m 5
  have hmq : m = 5 ^ b * q := (Nat.mul_div_cancel' h5b_dvd).symm
  have hb_pos : 1 ≤ b := (by decide : Nat.Prime 5).factorization_pos_of_dvd hm_ne h5m
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hmq
    exact hm_ne hmq
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_not5 : ¬ 5 ∣ q := Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) hm_ne
  have hq_not3 : ¬ 3 ∣ q := fun h => hm_not3 (h.trans ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_not7 : ¬ 7 ∣ q := fun h => h7m (h.trans ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_odd : Odd q := hm_odd.of_dvd_nat ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩
  have hcop5q : Nat.Coprime (5 ^ b) q :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hq_not5).pow_left b
  have hq_pf : q.primeFactors = m.primeFactors.erase 5 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpq, _⟩
      refine ⟨?_, hp, hpq.trans ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩, hm_ne⟩
      rintro rfl
      exact hq_not5 hpq
    · rintro ⟨hp5, hp, hpm, _⟩
      refine ⟨hp, ?_, hq_ne⟩
      rw [hmq] at hpm
      have hcop5p : Nat.Coprime p (5 ^ b) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr hp5).pow_right b
      exact hcop5p.dvd_mul_left.mp hpm
  have h5_mem : 5 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5m, hm_ne⟩
  have hq_card : q.primeFactors.card = 6 := by
    rw [hq_pf, Finset.card_erase_of_mem h5_mem, hm_card]
  -- Abundance and (n / 3) deficiency inequalities
  have hsig_n : sigma n = sigma (3 ^ a) * sigma m := by
    rw [hnm, sigma_mul_of_coprime hcop3m]
  have hab_ineq : 2 * n < sigma n := sigma_abundant_iff.mp habund
  have h4m_lt : 4 * m < 3 * sigma m := by
    have hsig3a := two_mul_sigma_three_pow a
    have h1 : 4 * (3 ^ a * m) < (2 * sigma (3 ^ a)) * sigma m := by
      rw [← hnm]; linarith [hsig_n]
    have h2 : 2 * sigma (3 ^ a) < 3 ^ (a + 1) := by omega
    have h3 : (2 * sigma (3 ^ a)) * sigma m ≤ 3 ^ (a + 1) * sigma m :=
      Nat.mul_le_mul_right (sigma m) (le_of_lt h2)
    have h4 : 3 ^ a * (4 * m) < 3 ^ a * (3 * sigma m) := by
      have : 3 ^ (a + 1) = 3 ^ a * 3 := by rw [pow_succ]
      calc 3 ^ a * (4 * m) = 4 * (3 ^ a * m) := by ring
        _ < (2 * sigma (3 ^ a)) * sigma m := h1
        _ ≤ 3 ^ (a + 1) * sigma m := h3
        _ = 3 ^ a * (3 * sigma m) := by rw [this]; ring
    exact Nat.lt_of_mul_lt_mul_left h4
  have hd_eq : 3 ^ (a - 1) * m * 3 = n := by
    rw [hnm]
    have : 3 ^ (a - 1) * 3 = 3 ^ a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    calc 3 ^ (a - 1) * m * 3 = (3 ^ (a - 1) * 3) * m := by ring
      _ = 3 ^ a * m := by rw [this]
  have hd_mem : 3 ^ (a - 1) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨3, hd_eq.symm⟩, ?_⟩
    have hpos3 : 0 < 3 ^ (a - 1) * m := Nat.mul_pos (pow_pos (by decide : 0 < 3) (a - 1)) hm_pos
    rw [← hd_eq]
    exact lt_mul_of_one_lt_right hpos3 (by decide)
  have hd_def : sigma (3 ^ (a - 1) * m) < 2 * (3 ^ (a - 1) * m) :=
    sigma_deficient_iff.mp (hdef _ hd_mem)
  have hcop3am : Nat.Coprime (3 ^ (a - 1)) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left (a - 1)
  rw [sigma_mul_of_coprime hcop3am] at hd_def
  -- Split on 3 ∣ sigma m
  by_cases h3sig : 3 ∣ sigma m
  · -- BRANCH 1: Prove n.Pseudoperfect algebraically with 6 scaled baseSets!
    have h3_dvd_sig_n : 3 ∣ sigma n := by rw [hsig_n]; exact dvd_mul_of_dvd_right h3sig _
    have h3_dvd_2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right h3dvd 2
    set excess := sigma n - 2 * n with hex_def
    have h3_dvd_ex : 3 ∣ excess := Nat.dvd_sub h3_dvd_sig_n h3_dvd_2n
    have hsig_step : sigma (3 ^ a) = 3 * sigma (3 ^ (a - 1)) + 1 := by
      have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel (by omega : 1 ≤ a)
      conv_lhs => rw [← ha_sub]
      exact sigma_three_pow_succ (a - 1)
    have hex_lt_sigm : excess < sigma m := by
      have h1 : sigma n = 3 * (sigma (3 ^ (a - 1)) * sigma m) + sigma m := by
        rw [hsig_n, hsig_step]; ring
      have h2 : 3 * (sigma (3 ^ (a - 1)) * sigma m) < 3 * (2 * (3 ^ (a - 1) * m)) :=
        Nat.mul_lt_mul_of_pos_left hd_def (by decide)
      have h3 : 3 * (2 * (3 ^ (a - 1) * m)) = 2 * n := by
        calc 3 * (2 * (3 ^ (a - 1) * m)) = 2 * (3 ^ (a - 1) * m * 3) := by ring
          _ = 2 * n := by rw [hd_eq]
      rw [h3] at h2
      have h4 : sigma n < 2 * n + sigma m := by
        rw [h1]
        exact Nat.add_lt_add_right h2 (sigma m)
      exact Nat.sub_lt_left_of_lt_add hab_ineq.le h4
    have hm_mem_n : m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hnm]
      refine ⟨dvd_mul_left m (3 ^ a), ?_⟩
      have h3a_gt1 : 1 < 3 ^ a := by rw [h3a_eq]; norm_num [P3]
      exact lt_mul_of_one_lt_left hm_pos h3a_gt1
    have hsigm_lt : sigma m < 2 * m := sigma_deficient_iff.mp (hdef _ hm_mem_n)
    have hex_lt_2m : excess < 2 * m := hex_lt_sigm.trans hsigm_lt
    -- Extract the 6 sorted primes of q: p1 < p2 < p3 < p4 < p5 < p6
    let L := q.primeFactors.sort (· ≤ ·)
    have hL_len : L.length = 6 := by simp [L, Finset.length_sort, hq_card]
    have hL_sort : L.Pairwise (· < ·) := q.primeFactors.sortedLT_sort.pairwise
    have hL_mem : ∀ p ∈ L, p ∈ q.primeFactors := fun p hp => (Finset.mem_sort (· ≤ ·)).mp hp
    have hL_ge11 : ∀ p ∈ L, 11 ≤ p := by
      intro p hp
      have hpf := hL_mem p hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hpo := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpf)
      have hne3 : p ≠ 3 := by rintro rfl; exact hq_not3 (Nat.dvd_of_mem_primeFactors hpf)
      have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hpf)
      have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hpf)
      have hne9 : p ≠ 9 := by rintro rfl; norm_num at hpr
      have := hpr.two_le
      obtain ⟨t, ht⟩ := hpo
      omega
    have hL_prod_dvd : L.prod ∣ q := by
      have h1 : ∏ p ∈ q.primeFactors, p = L.prod := by
        simpa [L, Finset.sort_toFinset] using List.prod_toFinset id (q.primeFactors.sort_nodup (· ≤ ·))
      rw [← h1]
      have h2 : (∏ p ∈ q.primeFactors, p) ∣ ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        have hpos : 0 < q.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))
        exact dvd_pow_self p hpos.ne'
      rw [← Nat.prod_primeFactors_pow_factorization hq_ne] at h2
      exact h2
    rcases L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hL_len; done)
    have hp1_ge : 11 ≤ p1 := hL_ge11 p1 (by simp)
    have hlt12 : p1 < p2 := (List.pairwise_cons.mp hL_sort).1 p2 (by simp)
    have hlt23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).1 p3 (by simp)
    have hlt34 : p3 < p4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).1 p4 (by simp)
    have hlt45 : p4 < p5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).2).1 p5 (by simp)
    have hlt56 : p5 < p6 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).2).2).2).1 p6 (by simp)
    have hp_prod_dvd : p1 * p2 * p3 * p4 * p5 * p6 ∣ q := by
      simpa [List.prod_cons, mul_assoc] using hL_prod_dvd
    have hp_prod_le_m : p1 * p2 * p3 * p4 * p5 * p6 ≤ m := by
      have h1 : p1 * p2 * p3 * p4 * p5 * p6 ≤ q := Nat.le_of_dvd hq_pos hp_prod_dvd
      have h2 : q ≤ m := Nat.le_of_dvd hm_pos ⟨5 ^ b, by rw [mul_comm]; exact hmq⟩
      exact h1.trans h2
    -- Lower bounds on p1..p5
    have hp2_ge : 13 ≤ p2 := by
      have hp2_o : Odd p2 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p2 (by simp)))
      obtain ⟨t, ht⟩ := hp2_o; omega
    have hp3_ge : 17 ≤ p3 := by
      have hp3_p : p3.Prime := Nat.prime_of_mem_primeFactors (hL_mem p3 (by simp))
      have hp3_o : Odd p3 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p3 (by simp)))
      have hne15 : p3 ≠ 15 := by rintro rfl; norm_num at hp3_p
      obtain ⟨t, ht⟩ := hp3_o; omega
    have hp4_ge : 19 ≤ p4 := by
      have hp4_o : Odd p4 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p4 (by simp)))
      obtain ⟨t, ht⟩ := hp4_o; omega
    have hp5_ge : 23 ≤ p5 := by
      have hp5_p : p5.Prime := Nat.prime_of_mem_primeFactors (hL_mem p5 (by simp))
      have hp5_o : Odd p5 := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p5 (by simp)))
      have hne21 : p5 ≠ 21 := by rintro rfl; norm_num at hp5_p
      obtain ⟨t, ht⟩ := hp5_o; omega
    -- Upper bound p5 ≤ 25000 (since 46189 * p5^2 < p1*p2*p3*p4*p5*p6 ≤ MAX_M < 46189 * 25000^2)
    have hd4_ge : 46189 ≤ p1 * p2 * p3 * p4 := by
      have h12 : 11 * 13 ≤ p1 * p2 := Nat.mul_le_mul hp1_ge hp2_ge
      have h123 : 11 * 13 * 17 ≤ p1 * p2 * p3 := Nat.mul_le_mul h12 hp3_ge
      have h1234 : 11 * 13 * 17 * 19 ≤ p1 * p2 * p3 * p4 := Nat.mul_le_mul h123 hp4_ge
      exact le_trans (by norm_num) h1234
    have hp5_le : p5 ≤ 25000 := by
      by_contra hgt
      have h1 : 25000 < p5 := by omega
      have h2 : 25000 < p6 := by omega
      have h56 : 25000 * 25000 < p5 * p6 := Nat.mul_lt_mul'' h1 h2
      have hfull : 46189 * (25000 * 25000) < p1 * p2 * p3 * p4 * p5 * p6 := by
        have hstep1 : 46189 * (25000 * 25000) < 46189 * (p5 * p6) :=
          Nat.mul_lt_mul_of_pos_left h56 (by decide)
        have hstep2 : 46189 * (p5 * p6) ≤ (p1 * p2 * p3 * p4) * (p5 * p6) :=
          Nat.mul_le_mul_right _ hd4_ge
        calc 46189 * (25000 * 25000) < (p1 * p2 * p3 * p4) * (p5 * p6) := lt_of_lt_of_le hstep1 hstep2
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
      have hbig : MAX_M < 46189 * (25000 * 25000) := by norm_num [MAX_M]
      omega
    -- Define the 6 proper divisors of q
    set d0 := 1
    set d1 := p1
    set d2 := p1 * p2
    set d3 := p1 * p2 * p3
    set d4 := p1 * p2 * p3 * p4
    set d5 := p1 * p2 * p3 * p4 * p5
    have hpd : d5 * p6 ∣ q := by simpa [d5, mul_assoc] using hp_prod_dvd
    have hd5_dvd : d5 ∣ q := (dvd_mul_right d5 p6).trans hpd
    have hd4_dvd : d4 ∣ q := (dvd_mul_right d4 p5).trans hd5_dvd
    have hd3_dvd : d3 ∣ q := (dvd_mul_right d3 p4).trans hd4_dvd
    have hd2_dvd : d2 ∣ q := (dvd_mul_right d2 p3).trans hd3_dvd
    have hd1_dvd : d1 ∣ q := (dvd_mul_right d1 p2).trans hd2_dvd
    have hd0_dvd : d0 ∣ q := one_dvd q
    have hd1_pos : 0 < d1 := by omega
    have hd2_pos : 0 < d2 := Nat.mul_pos hd1_pos (by omega)
    have hd3_pos : 0 < d3 := Nat.mul_pos hd2_pos (by omega)
    have hd4_pos : 0 < d4 := Nat.mul_pos hd3_pos (by omega)
    have hd5_pos : 0 < d5 := Nat.mul_pos hd4_pos (by omega)
    have hd01 : d0 < d1 := by omega
    have hd12 : d1 < d2 := lt_mul_of_one_lt_right hd1_pos (by omega)
    have hd23 : d2 < d3 := lt_mul_of_one_lt_right hd2_pos (by omega)
    have hd34 : d3 < d4 := lt_mul_of_one_lt_right hd3_pos (by omega)
    have hd45 : d4 < d5 := lt_mul_of_one_lt_right hd4_pos (by omega)
    have hd5_lt_q : d5 < q := by
      have h1 : d5 * p6 ≤ q := Nat.le_of_dvd hq_pos hpd
      have h2 : d5 < d5 * p6 := lt_mul_of_one_lt_right hd5_pos (by omega)
      omega
    have hcop15q : Nat.Coprime (3 ^ a * 5) q := by
      have h3q : Nat.Coprime (3 ^ a) q :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hq_not3).pow_left a
      have h5q : Nat.Coprime 5 q := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hq_not5
      exact h3q.mul_left h5q
    have hsub_proper : ∀ d, d ∣ q → d < q → (baseSet a).image (fun x => d * x) ⊆ n.properDivisors := by
      intro d hdq hdlt z hz
      simp only [mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [Nat.mem_properDivisors]
      have hx_dvd : x ∣ 3 ^ a * 5 := mem_baseSet_dvd hx
      have h5_dvd_5b : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
      have hdx_dvd : d * x ∣ n := by
        rw [hnm, hmq]
        have h1 : d * x ∣ q * (3 ^ a * 5) := Nat.mul_dvd_mul hdq hx_dvd
        have h2 : q * (3 ^ a * 5) ∣ 3 ^ a * (5 ^ b * q) := by
          have : q * (3 ^ a * 5) = 3 ^ a * (5 * q) := by ring
          rw [this]
          exact Nat.mul_dvd_mul_left (3 ^ a) (Nat.mul_dvd_mul_right h5_dvd_5b q)
        exact h1.trans h2
      have hdx_lt : d * x < n := by
        have hx_le : x ≤ 3 ^ a * 5 := Nat.le_of_dvd (by positivity) hx_dvd
        have h5_le : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
        have h1 : d * x ≤ d * (3 ^ a * 5) := Nat.mul_le_mul_left d hx_le
        have h2 : d * (3 ^ a * 5) < q * (3 ^ a * 5) := Nat.mul_lt_mul_of_pos_right hdlt (by positivity)
        have h3 : q * (3 ^ a * 5) ≤ 3 ^ a * (5 ^ b * q) := by
          have hl : q * (3 ^ a * 5) = (3 ^ a * q) * 5 := by ring
          have hr : 3 ^ a * (5 ^ b * q) = (3 ^ a * q) * 5 ^ b := by ring
          rw [hl, hr]
          exact Nat.mul_le_mul_left _ h5_le
        rw [hnm, hmq]
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      exact ⟨hdx_dvd, hdx_lt⟩
    let S0 := (baseSet a).image (fun x => d0 * x)
    let S1 := (baseSet a).image (fun x => d1 * x)
    let S2 := (baseSet a).image (fun x => d2 * x)
    let S3 := (baseSet a).image (fun x => d3 * x)
    let S4 := (baseSet a).image (fun x => d4 * x)
    let S5 := (baseSet a).image (fun x => d5 * x)
    set k0 := 4 * 3 ^ (a - 1) - 1 with hk0_def
    have hk0_ge : 57000000 ≤ k0 := by
      have hval : 57000000 + 1 ≤ 4 * P3_PREV := by norm_num [P3_PREV]
      rw [hk0_def, h3am_eq]; omega
    have hc0 : CoversMultiplesOfThree S0 k0 := by
      intro k hk
      simpa [S0, d0] using covers_scale_base (by omega : 1 ≤ a) (by decide : 0 < d0) k hk
    have hdisj1 : Disjoint S0 S1 :=
      disjoint_scaled_baseSet hcop15q hd0_dvd hd1_dvd (by omega)
    have hc1 : CoversMultiplesOfThree (S0 ∪ S1) (k0 + d1 * k0) :=
      covers_extend (by omega) hd1_pos hc0 hdisj1 (by omega)
    have hdisj2 : Disjoint (S0 ∪ S1) S2 :=
      disjoint_union_left.mpr ⟨disjoint_scaled_baseSet hcop15q hd0_dvd hd2_dvd (by omega),
        disjoint_scaled_baseSet hcop15q hd1_dvd hd2_dvd (by omega)⟩
    have hov2 : d2 ≤ k0 + d1 * k0 + 1 := by
      have : d1 * p2 ≤ d1 * k0 := Nat.mul_le_mul_left d1 (by omega)
      simpa [d2] using le_trans this (by omega)
    have hc2 : CoversMultiplesOfThree ((S0 ∪ S1) ∪ S2) (k0 + d1 * k0 + d2 * k0) :=
      covers_extend (by omega) hd2_pos hc1 hdisj2 hov2
    have hdisj3 : Disjoint ((S0 ∪ S1) ∪ S2) S3 :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨disjoint_scaled_baseSet hcop15q hd0_dvd hd3_dvd (by omega),
         disjoint_scaled_baseSet hcop15q hd1_dvd hd3_dvd (by omega)⟩,
        disjoint_scaled_baseSet hcop15q hd2_dvd hd3_dvd (by omega)⟩
    have hov3 : d3 ≤ k0 + d1 * k0 + d2 * k0 + 1 := by
      have : d2 * p3 ≤ d2 * k0 := Nat.mul_le_mul_left d2 (by omega)
      simpa [d3] using le_trans this (by omega)
    have hc3 : CoversMultiplesOfThree (((S0 ∪ S1) ∪ S2) ∪ S3) (k0 + d1 * k0 + d2 * k0 + d3 * k0) :=
      covers_extend (by omega) hd3_pos hc2 hdisj3 hov3
    have hdisj4 : Disjoint (((S0 ∪ S1) ∪ S2) ∪ S3) S4 :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨disjoint_scaled_baseSet hcop15q hd0_dvd hd4_dvd (by omega),
         disjoint_scaled_baseSet hcop15q hd1_dvd hd4_dvd (by omega)⟩,
        disjoint_scaled_baseSet hcop15q hd2_dvd hd4_dvd (by omega)⟩,
        disjoint_scaled_baseSet hcop15q hd3_dvd hd4_dvd (by omega)⟩
    have hov4 : d4 ≤ k0 + d1 * k0 + d2 * k0 + d3 * k0 + 1 := by
      have : d3 * p4 ≤ d3 * k0 := Nat.mul_le_mul_left d3 (by omega)
      simpa [d4] using le_trans this (by omega)
    have hc4 : CoversMultiplesOfThree ((((S0 ∪ S1) ∪ S2) ∪ S3) ∪ S4)
        (k0 + d1 * k0 + d2 * k0 + d3 * k0 + d4 * k0) :=
      covers_extend (by omega) hd4_pos hc3 hdisj4 hov4
    have hdisj5 : Disjoint ((((S0 ∪ S1) ∪ S2) ∪ S3) ∪ S4) S5 :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨disjoint_scaled_baseSet hcop15q hd0_dvd hd5_dvd (by omega),
         disjoint_scaled_baseSet hcop15q hd1_dvd hd5_dvd (by omega)⟩,
        disjoint_scaled_baseSet hcop15q hd2_dvd hd5_dvd (by omega)⟩,
        disjoint_scaled_baseSet hcop15q hd3_dvd hd5_dvd (by omega)⟩,
        disjoint_scaled_baseSet hcop15q hd4_dvd hd5_dvd (by omega)⟩
    have hov5 : d5 ≤ k0 + d1 * k0 + d2 * k0 + d3 * k0 + d4 * k0 + 1 := by
      have : d4 * p5 ≤ d4 * k0 := Nat.mul_le_mul_left d4 (by omega)
      simpa [d5] using le_trans this (by omega)
    have hc5 : CoversMultiplesOfThree (((((S0 ∪ S1) ∪ S2) ∪ S3) ∪ S4) ∪ S5)
        (k0 + d1 * k0 + d2 * k0 + d3 * k0 + d4 * k0 + d5 * k0) :=
      covers_extend (by omega) hd5_pos hc4 hdisj5 hov5
    obtain ⟨k_ex, hk_ex⟩ := h3_dvd_ex
    have hd5_ge : 1062347 ≤ d5 := by
      have h12345 : 46189 * 23 ≤ d4 * p5 := Nat.mul_le_mul hd4_ge hp5_ge
      exact le_trans (by norm_num) h12345
    have hk_ex_le : k_ex ≤ k0 + d1 * k0 + d2 * k0 + d3 * k0 + d4 * k0 + d5 * k0 := by
      have hprod_ge : 1062347 * 57000000 ≤ d5 * k0 := Nat.mul_le_mul hd5_ge hk0_ge
      have hbig : 2 * MAX_M < 3 * (1062347 * 57000000) := by norm_num [MAX_M]
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hc5 k_ex hk_ex_le
    have hU_sub : (((((S0 ∪ S1) ∪ S2) ∪ S3) ∪ S4) ∪ S5) ⊆ n.properDivisors := by
      refine union_subset (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_
      · exact hsub_proper d0 hd0_dvd (by omega)
      · exact hsub_proper d1 hd1_dvd (by omega)
      · exact hsub_proper d2 hd2_dvd (by omega)
      · exact hsub_proper d3 hd3_dvd (by omega)
      · exact hsub_proper d4 hd4_dvd (by omega)
      · exact hsub_proper d5 hd5_dvd hd5_lt_q
    have hs_proper : s ⊆ n.properDivisors := hs_sub.trans hU_sub
    refine ⟨hn_pos, n.properDivisors \ s, sdiff_subset, ?_⟩
    have hsum_split : ∑ x ∈ n.properDivisors \ s, x + ∑ x ∈ s, x = ∑ x ∈ n.properDivisors, x :=
      Finset.sum_sdiff hs_proper
    have hsum_all : ∑ x ∈ n.properDivisors, x + n = sigma n := by
      rw [sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  · -- BRANCH 2: ¬ 3 ∣ sigma m => contradiction via 17598-node certified search!
    exfalso
    have hmod2_ge2 : ∀ p ∈ m.primeFactors, p % 3 = 2 → 2 ≤ m.factorization p := by
      intro p hp hpm3
      have hpos : 0 < m.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
      have heven : ¬ Odd (m.factorization p) := by
        intro hodd_e
        have h3p : 3 ∣ sigma (p ^ m.factorization p) := by
          rw [sigma_prime_pow_eq (Nat.prime_of_mem_primeFactors hp)]
          exact three_dvd_sigPow_of_mod_two_odd hpm3 hodd_e
        exact h3sig (h3p.trans (dvd_sigma_of_mem_primeFactors hm_ne hp))
      rw [Nat.not_odd_iff_even] at heven
      obtain ⟨t, ht⟩ := heven
      omega
    have hb_ge2 : 2 ≤ b := hmod2_ge2 5 h5_mem (by decide)
    have hq_not11 : ¬ 11 ∣ q := by
      intro h11
      have hdvd_n : 3 ^ 16 * 5 ^ 2 * 11 ∣ n := by
        rw [hnm, ha16, hmq]
        have h2 : 5 ^ 2 ∣ 5 ^ b := Nat.pow_dvd_pow 5 hb_ge2
        calc 3 ^ 16 * 5 ^ 2 * 11 = 3 ^ 16 * (5 ^ 2 * 11) := by ring
          _ ∣ 3 ^ 16 * (5 ^ b * q) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul h2 h11)
      have hlt_n : 3 ^ 16 * 5 ^ 2 * 11 < n := by
        have hne_eq : 3 ^ 16 * 5 ^ 2 * 11 ≠ n := by
          intro heq
          have hcard_small : (3 ^ 16 * 5 ^ 2 * 11).primeFactors.card ≤ 3 := by
            have hsub : (3 ^ 16 * 5 ^ 2 * 11).primeFactors ⊆ {3, 5, 11} := by
              intro p hp
              rw [Nat.mem_primeFactors] at hp
              rcases hp.1.dvd_mul.mp hp.2.1 with h12 | h11p
              · rcases hp.1.dvd_mul.mp h12 with h3p | h5p
                · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 3)).mp (hp.1.dvd_of_dvd_pow h3p)
                  simp [this]
                · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 5)).mp (hp.1.dvd_of_dvd_pow h5p)
                  simp [this]
              · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 11)).mp h11p
                simp [this]
            exact (Finset.card_le_card hsub).trans (by decide)
          rw [heq] at hcard_small
          omega
        exact lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd_n) hne_eq
      have hdef11 : sigma (3 ^ 16 * 5 ^ 2 * 11) < 2 * (3 ^ 16 * 5 ^ 2 * 11) :=
        sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩))
      have hcop1 : Nat.Coprime (3 ^ 16) (5 ^ 2) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow _ _
      have hcop2 : Nat.Coprime (3 ^ 16 * 5 ^ 2) 11 :=
        (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 16).mul_left
          (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 2)
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1,
        sigma_three_pow_16, sigma_prime_pow_eq (by decide : Nat.Prime 5) 2,
        show (11 : ℕ) = 11 ^ 1 by norm_num, sigma_prime_pow_eq (by decide : Nat.Prime 11) 1,
        sigPow_two, sigPow_one] at hdef11
      norm_num [SIG3] at hdef11
    have hq_not13 : ¬ 13 ∣ q := by
      intro h13
      have hdvd_n : 3 ^ 16 * 5 ^ 2 * 13 ∣ n := by
        rw [hnm, ha16, hmq]
        have h2 : 5 ^ 2 ∣ 5 ^ b := Nat.pow_dvd_pow 5 hb_ge2
        calc 3 ^ 16 * 5 ^ 2 * 13 = 3 ^ 16 * (5 ^ 2 * 13) := by ring
          _ ∣ 3 ^ 16 * (5 ^ b * q) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul h2 h13)
      have hlt_n : 3 ^ 16 * 5 ^ 2 * 13 < n := by
        have hne_eq : 3 ^ 16 * 5 ^ 2 * 13 ≠ n := by
          intro heq
          have hcard_small : (3 ^ 16 * 5 ^ 2 * 13).primeFactors.card ≤ 3 := by
            have hsub : (3 ^ 16 * 5 ^ 2 * 13).primeFactors ⊆ {3, 5, 13} := by
              intro p hp
              rw [Nat.mem_primeFactors] at hp
              rcases hp.1.dvd_mul.mp hp.2.1 with h12 | h13p
              · rcases hp.1.dvd_mul.mp h12 with h3p | h5p
                · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 3)).mp (hp.1.dvd_of_dvd_pow h3p)
                  simp [this]
                · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 5)).mp (hp.1.dvd_of_dvd_pow h5p)
                  simp [this]
              · have := (Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 13)).mp h13p
                simp [this]
            exact (Finset.card_le_card hsub).trans (by decide)
          rw [heq] at hcard_small
          omega
        exact lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd_n) hne_eq
      have hdef13 : sigma (3 ^ 16 * 5 ^ 2 * 13) < 2 * (3 ^ 16 * 5 ^ 2 * 13) :=
        sigma_deficient_iff.mp (hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩))
      have hcop1 : Nat.Coprime (3 ^ 16) (5 ^ 2) :=
        ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow _ _
      have hcop2 : Nat.Coprime (3 ^ 16 * 5 ^ 2) 13 :=
        (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 16).mul_left
          (((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_left 2)
      rw [sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1,
        sigma_three_pow_16, sigma_prime_pow_eq (by decide : Nat.Prime 5) 2,
        show (13 : ℕ) = 13 ^ 1 by norm_num, sigma_prime_pow_eq (by decide : Nat.Prime 13) 1,
        sigPow_two, sigPow_one] at hdef13
      norm_num [SIG3] at hdef13
    let xs : List (ℕ × ℕ) := (q.primeFactors.sort (· ≤ ·)).map (fun p => (p, q.factorization p))
    have hxs_len : xs.length = 6 := by simp [xs, Finset.length_sort, hq_card]
    have hq_fac_eq : ∀ p ∈ q.primeFactors, q.factorization p = m.factorization p := by
      intro p hp
      have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hp)
      rw [hmq, Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_of_ne hne5,
        zero_add]
    have hxs_tv : TailValid 17 xs := by
      apply tailValid_of_sorted
      · intro x hx
        simp only [xs, List.mem_map, Finset.mem_sort] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpo := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hne3 : p ≠ 3 := by rintro rfl; exact hq_not3 (Nat.dvd_of_mem_primeFactors hp)
        have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hp)
        have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hp)
        have hne9 : p ≠ 9 := by rintro rfl; norm_num at hpr
        have hne11 : p ≠ 11 := by rintro rfl; exact hq_not11 (Nat.dvd_of_mem_primeFactors hp)
        have hne13 : p ≠ 13 := by rintro rfl; exact hq_not13 (Nat.dvd_of_mem_primeFactors hp)
        have hne15 : p ≠ 15 := by rintro rfl; norm_num at hpr
        have := hpr.two_le
        obtain ⟨t, ht⟩ := hpo
        omega
      · intro x hx
        simp only [xs, List.mem_map, Finset.mem_sort] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have hpm : p ∈ m.primeFactors := by rw [hq_pf] at hp; exact (Finset.mem_erase.mp hp).2
        refine ⟨Nat.prime_of_mem_primeFactors hp,
          hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp)), ?_⟩
        intro hm3
        rw [hq_fac_eq p hp]
        exact hmod2_ge2 p hpm hm3
      · simpa [xs, List.pairwise_map] using q.primeFactors.sortedLT_sort.pairwise
    have hxs_prod : listProd xs = q := by
      have haux : ∀ L : List ℕ, listProd (L.map (fun p => (p, q.factorization p))) =
          (L.map (fun p => p ^ q.factorization p)).prod := by
        intro L
        induction L with
        | nil => simp [listProd]
        | cons p ps ih => simp [listProd, ih]
      rw [haux, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      exact (Nat.prod_primeFactors_pow_factorization hq_ne).symm
    have hxs_sig : listSig xs = sigma q := by
      rw [← sigma_listProd_eq_listSig hxs_tv, hxs_prod]
    have hsig_m : sigma m = sigPow 5 b * sigma q := by
      rw [hmq, sigma_mul_of_coprime hcop5q, sigma_prime_pow_eq (by decide : Nat.Prime 5)]
    have hab3 : 2 * P3 * (1 * 5 ^ b * listProd xs) < SIG3 * (1 * sigPow 5 b * listSig xs) := by
      rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at hab_ineq
      simpa [hxs_prod, hxs_sig, one_mul, mul_assoc] using hab_ineq
    have hdef3 : SIG3_PREV * (1 * sigPow 5 b * listSig xs) < 2 * P3_PREV * (1 * 5 ^ b * listProd xs) := by
      rw [hsig3am_eq, h3am_eq, hsig_m, hmq] at hd_def
      simpa [hxs_prod, hxs_sig, one_mul, mul_assoc] using hd_def
    have hchk2 : checkPow (checkBox 145 6 17) 18 6 5 17 1 1 (5 ^ 2) (sigPow 5 2) = true := by
      simpa [checkCase2, pow_two, sigPow_two] using checkCase2_ok
    refine checkPow_sound (k := b) (by decide : 1 ≤ 5) hxs_len hxs_tv ?_ 2 (by decide) hb_ge2 hchk2 ?_
    · intro hf_ok hmax'
      refine checkBox_sound hf_ok (by positivity) (by decide) ⟨8, rfl⟩ (by decide) hxs_len hxs_tv
        hmax' ?_ hab3 hdef3 ?_
      · rw [hsig_m, hmq] at h4m_lt
        simpa [hxs_prod, hxs_sig] using h4m_lt
      · intro pref suf hsplit hsuf
        obtain ⟨hpref_tv, c, hsuf_tv⟩ := tailValid_append (hsplit ▸ hxs_tv)
        have hprod_split : listProd pref * listProd suf = q := by
          rw [← listProd_append, ← hsplit, hxs_prod]
        have hsuf_gt1 : 1 < listProd suf := listProd_gt_one hsuf_tv hsuf
        have hpref_pos : 0 < listProd pref := listProd_pos hpref_tv
        have hpref_lt_q : listProd pref < q := by
          rw [← hprod_split]
          exact lt_mul_of_one_lt_right hpref_pos hsuf_gt1
        have hpref_dvd_q : listProd pref ∣ q := ⟨listProd suf, hprod_split.symm⟩
        have hpref_sig : listSig pref = sigma (listProd pref) := (sigma_listProd_eq_listSig hpref_tv).symm
        set d := 5 ^ b * listProd pref
        have hd_dvd_m : d ∣ m := by rw [hmq]; exact Nat.mul_dvd_mul_left (5 ^ b) hpref_dvd_q
        have hd_lt_m : d < m := by rw [hmq]; exact Nat.mul_lt_mul_of_pos_left hpref_lt_q (by positivity)
        have h3d_mem : 3 ^ a * d ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors, hnm]
          exact ⟨Nat.mul_dvd_mul_left (3 ^ a) hd_dvd_m, Nat.mul_lt_mul_of_pos_left hd_lt_m (by positivity)⟩
        have h3d_def : sigma (3 ^ a * d) < 2 * (3 ^ a * d) :=
          sigma_deficient_iff.mp (hdef _ h3d_mem)
        have hcop3ad : Nat.Coprime (3 ^ a) d := hcop3m.coprime_dvd_right hd_dvd_m
        have hcop5pref : Nat.Coprime (5 ^ b) (listProd pref) :=
          hcop5q.coprime_dvd_right hpref_dvd_q
        rw [sigma_mul_of_coprime hcop3ad, hsig3a_eq, h3a_eq,
          show d = 5 ^ b * listProd pref from rfl, sigma_mul_of_coprime hcop5pref,
          sigma_prime_pow_eq (by decide : Nat.Prime 5), ← hpref_sig] at h3d_def
        simpa [one_mul, mul_assoc] using h3d_def
    · simpa [hxs_prod, hmq] using hm_le

end OMA.E470H4R1H2R1H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1.H2 :=
  OMA.E470H4R1H2R1H2.main_proof
