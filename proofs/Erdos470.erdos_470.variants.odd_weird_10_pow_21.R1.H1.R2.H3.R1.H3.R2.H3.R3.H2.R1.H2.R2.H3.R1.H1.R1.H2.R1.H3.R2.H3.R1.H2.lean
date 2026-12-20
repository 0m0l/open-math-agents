import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H3.R2_H3.R1.H2
-- Credit: @para1lel

/-!
Pure algebraic proof of `OMA.R_Erdos470_..._R2_H3_R1.H2`:
For `p6 ∈ {1223, 1229}`, there is no primitive weird `n = 1155 * 1193^e5 * p6^e6 * p7^e7 * p8^e8 < 10^21`
with `p6 + 2 ≤ p7 < p8` prime.

Proof outline:
1. `1155.properDivisors` has sum `1149` and covers `[0, 1149] \ {2, 1147}` (verified on 15 divisors).
   Hence `1155.divisors` covers all `z ≤ 2304` outside `{2, 1147, 1150..1154, 1157, 2302}`.
2. For `p6 ∈ {1223, 1229}`, the disjoint union `S3 p6` of `1155.divisors`, `1193 * 1155.divisors`,
   and `p6 * 1155.divisors` covers `[4772, 2304*(1+1193+p6) - 4772]` by a 3-case closed form, has
   backward max gap `< 6` on `[0, 4772]`, and covers every `z ≤ 4772` with `z % 12 = 6` except
   `(p6 = 1223, z = 3570)`.
3. Adding `(1155.properDivisors).image (1193 * p6 * ·)` gives `CoversGood (1155 * 1193 * p6) 4772 6`.
4. Residue-class lifting (`coversGood_mul_base_pow`) lifts across `1193^(e5 - 1)` and `p6^(e6 - 1)`,
   and prime-power lifting (`coversGood_mul_prime_pow`) lifts across `p7^e7` and `p8^e8` using only
   the `n < 10^21` size bounds (`p7 < 10^6`, `p8 < 10^9`), yielding `CoversGood n 4772 6`.
5. Since `2304 | sigma 1 n`, `3 | n`, and `Odd n`, the excess `E = sigma 1 n - 2 * n` satisfies
   `E % 12 = 6` and `E ≤ sigma 1 n - n - 4772`. All `E ≥ 4772` and all `E < 4772` except
   `(p6 = 1223, E = 3570)` are covered immediately; for `(1223, 3570)`, abundancy bounds
   `1229 ≤ p7 ≤ 2122` with `p7 ≠ 1230`, so `3570 - 1193 - p7 ∈ [255, 1148] \ {1147}` is covered
   by `1155.properDivisors`, giving `SubSum n.properDivisors 3570` and `n.Pseudoperfect`.
-/

open scoped BigOperators
open ArithmeticFunction

/- ### Section 1: Arithmetic and `sigma 1` helpers -/

private lemma sigma_1155 : sigma 1 1155 = 2304 := by
  have h1 : sigma 1 3 = 4 := by decide
  have h2 : sigma 1 5 = 6 := by decide
  have h3 : sigma 1 7 = 8 := by decide
  have h4 : sigma 1 11 = 12 := by decide
  have heq : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [heq,
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5 * 7) 11),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5) 7),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime 3 5),
      h1, h2, h3, h4]
  norm_num

private lemma two_mul_lt_sigma_of_abundant {n : ℕ} (hn : n.Abundant) :
    2 * n < sigma 1 n := by
  have hab : n < ∑ i ∈ n.properDivisors, i := hn
  have hsum : ∑ i ∈ n.divisors, i = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 n = ∑ i ∈ n.divisors, i := by simp [sigma_apply]
  omega

private lemma sum_properDivisors_eq {m : ℕ} :
    m.properDivisors.sum id = sigma 1 m - m := by
  have hsum : ∑ i ∈ m.divisors, i = (∑ i ∈ m.properDivisors, i) + m :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 m = ∑ i ∈ m.divisors, i := by simp [sigma_apply]
  change ∑ i ∈ m.properDivisors, i = sigma 1 m - m
  omega

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  simp only [pow_zero, pow_succ, Finset.sum_mul, add_comm]

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero] at h
  omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p * p ^ e := by
  induction e with
  | zero =>
    have h1 : sigma 1 (p ^ 0) = 1 := by simp
    have h2 : 2 ≤ p := hp.two_le
    rw [h1, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp e, pow_succ]
    have h2 : 2 ≤ p := hp.two_le
    have hmul : sigma 1 (p ^ e) * p * (p - 1) < p * p ^ e * p := by
      have : sigma 1 (p ^ e) * (p - 1) * p < p * p ^ e * p :=
        Nat.mul_lt_mul_of_pos_right ih hp.pos
      linarith
    have hdiv : p ∣ p * p ^ e * p := dvd_mul_left p _
    have hdiv2 : p ∣ sigma 1 (p ^ e) * p * (p - 1) := ⟨sigma 1 (p ^ e) * (p - 1), by ring⟩
    obtain ⟨a, ha⟩ := hdiv2
    obtain ⟨b, hb⟩ := hdiv
    have hab : a < b := by
      rw [ha, hb] at hmul
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hstep : sigma 1 (p ^ e) * p * (p - 1) + p ≤ p * p ^ e * p := by
      rw [ha, hb]
      have : p * (a + 1) ≤ p * b := Nat.mul_le_mul_left p hab
      linarith
    have heq : (sigma 1 (p ^ e) * p + 1) * (p - 1) =
        sigma 1 (p ^ e) * p * (p - 1) + (p - 1) := by ring
    have hmul_eq : p * (p ^ e * p) = p * p ^ e * p := by ring
    omega

private lemma sigma_prime_pow_mul_pred_le_of_le {p q e : ℕ} (hq : q.Prime) (hpq : p ≤ q)
    (hp2 : 2 ≤ p) :
    sigma 1 (q ^ e) * (p - 1) < p * q ^ e := by
  have hlt := sigma_prime_pow_mul_pred_lt hq e
  have h1 : sigma 1 (q ^ e) * (q - 1) * p < q * q ^ e * p :=
    Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have h2 : (p - 1) * q ≤ (q - 1) * p := by
    have : (p - 1) * q + q = p * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ p); nlinarith
    have : (q - 1) * p + p = p * q := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ q); nlinarith
    omega
  have h3 : sigma 1 (q ^ e) * (p - 1) * q ≤ sigma 1 (q ^ e) * (q - 1) * p := by
    calc sigma 1 (q ^ e) * (p - 1) * q = sigma 1 (q ^ e) * ((p - 1) * q) := by ring
      _ ≤ sigma 1 (q ^ e) * ((q - 1) * p) := Nat.mul_le_mul_left _ h2
      _ = sigma 1 (q ^ e) * (q - 1) * p := by ring
  have h4 : sigma 1 (q ^ e) * (p - 1) * q < p * q ^ e * q := by linarith
  exact Nat.lt_of_mul_lt_mul_right h4

private lemma sigma_mul_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    sigma 1 a * b ≤ sigma 1 b * a := by
  have h1 : sigma 1 a * b = ∑ d ∈ a.divisors, d * b := by
    rw [sigma_apply, Finset.sum_mul]; simp
  have h2 : sigma 1 b * a = ∑ d ∈ b.divisors, d * a := by
    rw [sigma_apply, Finset.sum_mul]; simp
  obtain ⟨k, rfl⟩ := hab
  have hk : k ≠ 0 := fun hk0 => hb (by simp [hk0])
  rw [h1, h2]
  have hinj : ∀ d₁ ∈ a.divisors, ∀ d₂ ∈ a.divisors, d₁ * k = d₂ * k → d₁ = d₂ :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) h
  have hsub : a.divisors.image (· * k) ⊆ (a * k).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hd_dvd k, hb⟩
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun d => d * a) hsub
  rw [Finset.sum_image hinj] at hsum_le
  have heq : ∑ d ∈ a.divisors, d * (a * k) = ∑ d ∈ a.divisors, d * k * a := by
    refine Finset.sum_congr rfl fun d _ => ?_; ring
  rw [heq]; exact hsum_le

private lemma K_mul_prime_pow_succ {b p k : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
    sigma 1 (b * p ^ (k + 1)) - b * p ^ (k + 1) =
      (sigma 1 (b * p ^ k) - b * p ^ k) * p + sigma 1 b := by
  have hcop1 : Nat.Coprime b (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right k
  have hcop2 : Nat.Coprime b (p ^ (k + 1)) :=
    (hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right (k + 1)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop2,
      isMultiplicative_sigma.map_mul_of_coprime hcop1,
      sigma_prime_pow_succ hp k]
  have hge : b * p ^ k ≤ sigma 1 b * sigma 1 (p ^ k) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp
    · have h1 : b ≤ sigma 1 b := by
        rw [sigma_apply]
        have hm : b ∈ b.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hb0⟩
        simpa using Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hm
      have h2 : p ^ k ≤ sigma 1 (p ^ k) := by
        rw [sigma_apply]
        have hm : p ^ k ∈ (p ^ k).divisors :=
          Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero k hp.ne_zero⟩
        simpa using Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hm
      exact Nat.mul_le_mul h1 h2
  have hmul : (sigma 1 b * sigma 1 (p ^ k) - b * p ^ k) * p + sigma 1 b +
      b * p ^ (k + 1) = sigma 1 b * (sigma 1 (p ^ k) * p + 1) := by
    have hsub : (sigma 1 b * sigma 1 (p ^ k) - b * p ^ k) * p + b * p ^ k * p =
        sigma 1 b * sigma 1 (p ^ k) * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
    have hp1 : b * p ^ (k + 1) = b * p ^ k * p := by rw [pow_succ]; ring
    rw [hp1]
    linarith [hsub]
  omega

private lemma two_mul_K_ge_of_1155 {M : ℕ} (hM0 : M ≠ 0) (h1155 : 1155 ∣ M) :
    M ≤ 2 * (sigma 1 M - M) := by
  have hle := sigma_mul_le_of_dvd h1155 hM0
  rw [sigma_1155] at hle
  have h1 : 3 * M * 1155 ≤ 2 * sigma 1 M * 1155 := by omega
  have h3M : 3 * M ≤ 2 * sigma 1 M := Nat.le_of_mul_le_mul_right h1 (by norm_num)
  omega

/- ### Section 2: `SubSum`, `CoversGood`, and Lifting Lemmas -/

private def SubSum (D : Finset ℕ) (z : ℕ) : Prop :=
  ∃ T ⊆ D, T.sum id = z

private lemma subSum_mono {D1 D2 : Finset ℕ} {z : ℕ} (hsub : D1 ⊆ D2) (h : SubSum D1 z) :
    SubSum D2 z := by
  obtain ⟨T, hT, hsum⟩ := h
  exact ⟨T, hT.trans hsub, hsum⟩

private lemma subSum_complement {D : Finset ℕ} {z : ℕ} (h : SubSum D z) :
    SubSum D (D.sum id - z) := by
  obtain ⟨T, hT, hsum⟩ := h
  refine ⟨D \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (D \ T).sum id + T.sum id = D.sum id := Finset.sum_sdiff hT
  rw [hsum] at hadd
  omega

private lemma pseudoperfect_of_subSum_E {n : ℕ} (hn0 : 0 < n) (hn_ab : n.Abundant)
    (hE : SubSum n.properDivisors (sigma 1 n - 2 * n)) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := hE
  have h2n := two_mul_lt_sigma_of_abundant hn_ab
  refine ⟨hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id := Finset.sum_sdiff hT
  rw [sum_properDivisors_eq, hsum] at hadd
  change (n.properDivisors \ T).sum id = n
  omega

private def CoversGood (u L g : ℕ) : Prop :=
  1 ≤ g ∧
  (∀ z, L ≤ z → z ≤ sigma 1 u - u - L → SubSum u.properDivisors z) ∧
  (∀ k, k ≤ L → ∃ j < g, j ≤ k ∧ SubSum u.properDivisors (k - j))

private lemma coversGood_gap_all {u L g : ℕ} (hc : CoversGood u L g)
    (h2L : 2 * L ≤ sigma 1 u - u) (hgL : g ≤ L) :
    ∀ k ≤ sigma 1 u - u, ∃ j < g, j ≤ k ∧ SubSum u.properDivisors (k - j) := by
  obtain ⟨hg1, hmid, hlow⟩ := hc
  set K := sigma 1 u - u
  intro k hk
  by_cases hkL : k ≤ L
  · exact hlow k hkL
  · by_cases hkKL : k ≤ K - L
    · exact ⟨0, by omega, Nat.zero_le k, by simpa using hmid k (by omega) hkKL⟩
    · set m := K - k
      have hm_lt : m < L := by omega
      by_cases hmg : m + g - 1 ≤ L
      · obtain ⟨j', hj'g, hj'le, hsum⟩ := hlow (m + g - 1) hmg
        refine ⟨g - 1 - j', by omega, by omega, ?_⟩
        have hcomp := subSum_complement hsum
        rw [sum_properDivisors_eq] at hcomp
        have heq : K - (m + g - 1 - j') = k - (g - 1 - j') := by omega
        rwa [heq] at hcomp
      · refine ⟨L - m, by omega, by omega, ?_⟩
        have hcomp := subSum_complement (hmid L le_rfl (by omega))
        rw [sum_properDivisors_eq] at hcomp
        have heq : K - L = k - (L - m) := by omega
        rwa [heq] at hcomp

private lemma sum_image_mul {p : ℕ} (hp : 0 < p) (T : Finset ℕ) :
    (T.image (p * ·)).sum id = p * T.sum id := by
  have hinj : Function.Injective (fun d : ℕ => p * d) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hp h
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  change ∑ d ∈ T, p * d = p * ∑ d ∈ T, d
  rw [← Finset.mul_sum]

private lemma image_mul_subset_properDivisors {v p : ℕ} (hp : 0 < p)
    {T : Finset ℕ} (hT : T ⊆ v.properDivisors) :
    T.image (p * ·) ⊆ (v * p).properDivisors := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp (hT hd)
  refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
  · have : p * d ∣ p * v := Nat.mul_dvd_mul_left p hdv
    simpa [mul_comm] using this
  · calc p * d < p * v := Nat.mul_lt_mul_of_pos_left hlt hp
      _ = v * p := mul_comm p v

private lemma properDivisors_subset_mul {u q : ℕ} (hq : 0 < q) :
    u.properDivisors ⊆ (u * q).properDivisors := by
  intro x hx
  obtain ⟨hxu, hlt⟩ := Nat.mem_properDivisors.mp hx
  refine Nat.mem_properDivisors.mpr ⟨hxu.trans (dvd_mul_right u q), ?_⟩
  calc x < u := hlt
    _ = u * 1 := (mul_one u).symm
    _ ≤ u * q := Nat.mul_le_mul_left u hq

private lemma divisors_subset_properDivisors_mul {b k : ℕ} (hb : 0 < b) (hk : 1 < k) :
    b.divisors ⊆ (b * k).properDivisors := by
  intro x hx
  obtain ⟨hxb, _⟩ := Nat.mem_divisors.mp hx
  refine Nat.mem_properDivisors.mpr ⟨hxb.trans (dvd_mul_right b k), ?_⟩
  calc x ≤ b := Nat.le_of_dvd hb hxb
    _ = b * 1 := (mul_one b).symm
    _ < b * k := Nat.mul_lt_mul_of_pos_left hk hb

private lemma disjoint_image_mul_of_not_dvd {p b : ℕ} (hpb : ¬ p ∣ b)
    (T1 : Finset ℕ) {T2 : Finset ℕ} (hT2 : T2 ⊆ b.divisors) :
    Disjoint (T1.image (p * ·)) T2 := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨hxb, _⟩ := Nat.mem_divisors.mp (hT2 hx2)
  exact hpb ((dvd_mul_right p d).trans hxb)

private lemma coversGood_step_one {u v p L g : ℕ} (hp : p.Prime) (hv0 : 0 < v)
    (hpu : ¬ p ∣ u) (huv : u ∣ v)
    (hcu : CoversGood u L g) (hcv : CoversGood v L g)
    (h2Lu : 2 * L ≤ sigma 1 u - u) (h2Lv : 2 * L ≤ sigma 1 v - v) (hgL : g ≤ L)
    (hgp : g * p ≤ sigma 1 u - u - 2 * L + 1) :
    ∀ z, L ≤ z → z ≤ (sigma 1 v - v) * p + (sigma 1 u - u) - L →
      SubSum (v * p).properDivisors z := by
  set Ku := sigma 1 u - u
  set Kv := sigma 1 v - v
  intro z hzL hzR
  have hu_sub_v : u.properDivisors ⊆ v.properDivisors := by
    obtain ⟨k, rfl⟩ := huv
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp at hv0
      · exact hk0
    exact properDivisors_subset_mul hk
  have hu_sub_vp : u.properDivisors ⊆ (v * p).properDivisors :=
    hu_sub_v.trans (properDivisors_subset_mul hp.pos)
  by_cases hz1 : z ≤ Ku - L
  · exact subSum_mono hu_sub_vp (hcu.2.1 z hzL hz1)
  · by_cases hz2 : Kv * p + L ≤ z
    · have hsL : L ≤ z - Kv * p := by omega
      have hsR : z - Kv * p ≤ Ku - L := by omega
      obtain ⟨T2, hT2, hsum2⟩ := hcu.2.1 (z - Kv * p) hsL hsR
      have hT1_sub : v.properDivisors.image (p * ·) ⊆ (v * p).properDivisors :=
        image_mul_subset_properDivisors hp.pos (Finset.Subset.refl _)
      have hT2_div : T2 ⊆ u.divisors := hT2.trans Nat.properDivisors_subset_divisors
      have hdisj := disjoint_image_mul_of_not_dvd hpu v.properDivisors hT2_div
      refine ⟨v.properDivisors.image (p * ·) ∪ T2,
        Finset.union_subset hT1_sub (hT2.trans hu_sub_vp), ?_⟩
      rw [Finset.sum_union hdisj, sum_image_mul hp.pos, sum_properDivisors_eq, hsum2]
      have hcomm : p * (sigma 1 v - v) = Kv * p := mul_comm p Kv
      rw [hcomm]; omega
    · set q := (z - L) / p
      set r := (z - L) % p
      have hqr : p * q + r = z - L := Nat.div_add_mod (z - L) p
      have hr_lt : r < p := Nat.mod_lt (z - L) hp.pos
      have hq_le : q ≤ Kv := by
        have h1 : p * q < p * (Kv + 1) := by
          have : z - L < Kv * p := by omega
          have : p * q ≤ z - L := by omega
          nlinarith
        have h2 : q < Kv + 1 := Nat.lt_of_mul_lt_mul_left h1
        omega
      obtain ⟨j, hjg, hjq, ⟨T1, hT1, hsum1⟩⟩ := coversGood_gap_all hcv h2Lv hgL q hq_le
      set s := L + r + j * p
      have hs_eq : p * (q - j) + s = z := by
        have h1 : p * (q - j) + p * j = p * q := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hjq]
        have h2 : j * p = p * j := mul_comm j p
        omega
      have hsL : L ≤ s := by omega
      have hsR : s ≤ Ku - L := by
        have hjp : (j + 1) * p ≤ g * p := Nat.mul_le_mul_right p hjg
        have : j * p + p = (j + 1) * p := by ring
        omega
      obtain ⟨T2, hT2, hsum2⟩ := hcu.2.1 s hsL hsR
      have hT1_sub : T1.image (p * ·) ⊆ (v * p).properDivisors :=
        image_mul_subset_properDivisors hp.pos hT1
      have hT2_div : T2 ⊆ u.divisors := hT2.trans Nat.properDivisors_subset_divisors
      have hdisj := disjoint_image_mul_of_not_dvd hpu T1 hT2_div
      refine ⟨T1.image (p * ·) ∪ T2,
        Finset.union_subset hT1_sub (hT2.trans hu_sub_vp), ?_⟩
      rw [Finset.sum_union hdisj, sum_image_mul hp.pos, hsum1, hsum2]
      exact hs_eq

private lemma coversGood_mul_prime_pow {u p e L g : ℕ} (hp : p.Prime) (hu0 : 0 < u)
    (hpu : ¬ p ∣ u) (hcu : CoversGood u L g)
    (h2Lu : 2 * L ≤ sigma 1 u - u) (hgL : g ≤ L)
    (hgp : g * p ≤ sigma 1 u - u - 2 * L + 1)
    (hu_comp : u + 2 * L ≤ (sigma 1 u - u) * p + (sigma 1 u - u)) :
    CoversGood (u * p ^ e) L g := by
  induction e with
  | zero => simpa using hcu
  | succ e ih =>
    have hpow_eq : u * p ^ (e + 1) = (u * p ^ e) * p := by rw [pow_succ]; ring
    rw [hpow_eq]
    set v := u * p ^ e
    have hv0 : 0 < v := Nat.mul_pos hu0 (pow_pos hp.pos e)
    have hKu_le_Kv : sigma 1 u - u ≤ sigma 1 v - v := by
      have hsub := properDivisors_subset_mul (u := u) (q := p ^ e) (pow_pos hp.pos e)
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
      exact hle
    have h2Lv : 2 * L ≤ sigma 1 v - v := le_trans h2Lu hKu_le_Kv
    have hstep := coversGood_step_one hp hv0 hpu (dvd_mul_right u (p ^ e))
      hcu ih h2Lu h2Lv hgL hgp
    have hK_eq : sigma 1 (v * p) - v * p = (sigma 1 v - v) * p + sigma 1 u := by
      have := K_mul_prime_pow_succ (b := u) (p := p) (k := e) hp hpu
      rwa [show u * p ^ (e + 1) = v * p by rw [pow_succ]; ring] at this
    refine ⟨hcu.1, ?_, ?_⟩
    · intro z hzL hzR
      by_cases hzmid : z ≤ (sigma 1 v - v) * p + (sigma 1 u - u) - L
      · exact hstep z hzL hzmid
      · have hw_ge : L ≤ (sigma 1 (v * p) - v * p) - z := by omega
        have hsig_u : u ≤ sigma 1 u := by
          rw [sigma_apply]
          have hm : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hu0⟩
          simpa using Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hm
        have hw_le : (sigma 1 (v * p) - v * p) - z ≤ (sigma 1 v - v) * p + (sigma 1 u - u) - L := by
          have h1 : (sigma 1 (v * p) - v * p) - z ≤ sigma 1 u - (sigma 1 u - u) + L := by omega
          have h2 : sigma 1 u - (sigma 1 u - u) = u := by omega
          have h3 : (sigma 1 u - u) * p ≤ (sigma 1 v - v) * p := Nat.mul_le_mul_right p hKu_le_Kv
          omega
        have hcomp := subSum_complement (hstep ((sigma 1 (v * p) - v * p) - z) hw_ge hw_le)
        rw [sum_properDivisors_eq] at hcomp
        have heq : sigma 1 (v * p) - v * p - (sigma 1 (v * p) - v * p - z) = z := by omega
        rwa [heq] at hcomp
    · intro k hk
      obtain ⟨j, hjg, hjk, hsum⟩ := ih.2.2 k hk
      exact ⟨j, hjg, hjk, subSum_mono (properDivisors_subset_mul hp.pos) hsum⟩

private lemma coversGood_mul_base_pow {b p k0 e L g B : ℕ} (hp : p.Prime) (hb0 : 0 < b)
    (hpb : ¬ p ∣ b)
    (hc0 : CoversGood (b * p ^ k0) L g)
    (hres : ∀ r < p, ∃ s ≤ B, s % p = r ∧ SubSum b.divisors s)
    (hoverlap : p * L + B ≤ sigma 1 (b * p ^ k0) - b * p ^ k0 - L)
    (hcomp_bound : sigma 1 b + p * L ≤ (sigma 1 (b * p ^ k0) - b * p ^ k0 - L) * p) :
    CoversGood (b * p ^ (k0 + e)) L g := by
  induction e with
  | zero => simpa using hc0
  | succ e ih =>
    have hpow_eq : b * p ^ (k0 + (e + 1)) = (b * p ^ (k0 + e)) * p := by
      rw [show k0 + (e + 1) = (k0 + e) + 1 by omega, pow_succ]; ring
    rw [hpow_eq]
    set v := b * p ^ (k0 + e)
    have hK0_le_Kv : sigma 1 (b * p ^ k0) - b * p ^ k0 ≤ sigma 1 v - v := by
      have hvd : b * p ^ k0 * p ^ e = v := by simp only [v, pow_add]; ring
      have hsub := properDivisors_subset_mul (u := b * p ^ k0) (q := p ^ e) (pow_pos hp.pos e)
      rw [hvd] at hsub
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
      exact hle
    have hK_eq : sigma 1 (v * p) - v * p = (sigma 1 v - v) * p + sigma 1 b := by
      have := K_mul_prime_pow_succ (b := b) (p := p) (k := k0 + e) hp hpb
      rwa [show b * p ^ (k0 + e + 1) = v * p by rw [pow_succ]; ring] at this
    have hb_sub_vp : b.divisors ⊆ (v * p).properDivisors := by
      have h1 : b * (p ^ (k0 + e) * p) = v * p := by ring
      rw [← h1]
      refine divisors_subset_properDivisors_mul hb0 ?_
      have h2 : 2 ≤ p := hp.two_le
      have h3 : 1 ≤ p ^ (k0 + e) := Nat.one_le_pow _ _ hp.pos
      nlinarith
    have hstep : ∀ z, L ≤ z → z ≤ (sigma 1 v - v - L) * p → SubSum (v * p).properDivisors z := by
      intro z hzL hzR
      by_cases hz1 : z ≤ sigma 1 v - v - L
      · exact subSum_mono (properDivisors_subset_mul hp.pos) (ih.2.1 z hzL hz1)
      · obtain ⟨s, hsB, hsmod, ⟨T2, hT2, hsum2⟩⟩ := hres (z % p) (Nat.mod_lt z hp.pos)
        have hzs : s ≤ z := by
          have : B ≤ sigma 1 v - v - L := by omega
          omega
        have hdvd_p : p ∣ (z - s) := (Nat.modEq_iff_dvd' hzs).mp hsmod
        set q := (z - s) / p
        have hqp : p * q + s = z := by
          rw [Nat.mul_div_cancel' hdvd_p, Nat.sub_add_cancel hzs]
        have hqL : L ≤ q := by
          have h1 : p * L + s ≤ sigma 1 v - v - L := by omega
          have h2 : p * L ≤ p * q := by omega
          exact Nat.le_of_mul_le_mul_left h2 hp.pos
        have hqR : q ≤ sigma 1 v - v - L := by
          have h1 : p * q ≤ p * (sigma 1 v - v - L) := by
            have h2 : p * q ≤ z := by omega
            have h3 : (sigma 1 v - v - L) * p = p * (sigma 1 v - v - L) := mul_comm _ _
            omega
          exact Nat.le_of_mul_le_mul_left h1 hp.pos
        obtain ⟨T1, hT1, hsum1⟩ := ih.2.1 q hqL hqR
        have hT1_sub : T1.image (p * ·) ⊆ (v * p).properDivisors :=
          image_mul_subset_properDivisors hp.pos hT1
        have hdisj := disjoint_image_mul_of_not_dvd hpb T1 hT2
        refine ⟨T1.image (p * ·) ∪ T2,
          Finset.union_subset hT1_sub (hT2.trans hb_sub_vp), ?_⟩
        rw [Finset.sum_union hdisj, sum_image_mul hp.pos, hsum1, hsum2]
        exact hqp
    refine ⟨hc0.1, ?_, ?_⟩
    · intro z hzL hzR
      by_cases hzmid : z ≤ (sigma 1 v - v - L) * p
      · exact hstep z hzL hzmid
      · have hw_ge : L ≤ (sigma 1 (v * p) - v * p) - z := by omega
        have hw_le : (sigma 1 (v * p) - v * p) - z ≤ (sigma 1 v - v - L) * p := by
          have hL_le_Kv : L ≤ sigma 1 v - v := by
            have h1 : p * L ≤ sigma 1 v - v - L := by omega
            have h2 : 1 * L ≤ p * L := Nat.mul_le_mul_right L hp.pos
            omega
          have hsub_mul : (sigma 1 v - v - L) * p + L * p = (sigma 1 v - v) * p := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hL_le_Kv]
          have h2 : (sigma 1 (b * p ^ k0) - b * p ^ k0 - L) * p ≤ (sigma 1 v - v - L) * p :=
            Nat.mul_le_mul_right p (Nat.sub_le_sub_right hK0_le_Kv L)
          have hLp : L * p = p * L := mul_comm L p
          omega
        have hcomp := subSum_complement (hstep ((sigma 1 (v * p) - v * p) - z) hw_ge hw_le)
        rw [sum_properDivisors_eq] at hcomp
        have heq : sigma 1 (v * p) - v * p - (sigma 1 (v * p) - v * p - z) = z := by omega
        rwa [heq] at hcomp
    · intro k hk
      obtain ⟨j, hjg, hjk, hsum⟩ := ih.2.2 k hk
      exact ⟨j, hjg, hjk, subSum_mono (properDivisors_subset_mul hp.pos) hsum⟩

/- ### Section 3: Base `1155` and `1155 * 1193 * p6` covering -/

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | x :: xs =>
    let m := subsetMask xs
    m ||| (m <<< x)

private lemma subsetMask_sound (L : List ℕ) (hnd : L.Nodup) :
    ∀ z, (subsetMask L).testBit z = true → SubSum L.toFinset z := by
  induction L with
  | nil =>
    intro z hz
    simp only [subsetMask] at hz
    have hz0 : z = 0 := by
      cases z with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
    exact ⟨∅, Finset.empty_subset _, by simp [hz0]⟩
  | cons x xs ih =>
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    intro z hz
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at hz
    rcases hz with h1 | h2
    · obtain ⟨T, hT, hsum⟩ := ih hxs_nd z h1
      refine ⟨T, hT.trans ?_, hsum⟩
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hy))
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hxz, hbit⟩ := h2
      obtain ⟨T, hT, hsum⟩ := ih hxs_nd (z - x) hbit
      have hx_not_T : x ∉ T := fun hxT => hx_not (List.mem_toFinset.mp (hT hxT))
      refine ⟨insert x T, ?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | hyT
        · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp (hT hyT)))
      · rw [Finset.sum_insert hx_not_T, id_eq, hsum]; omega

private def allBitsFast (mask lo cnt : ℕ) : Bool :=
  let ones := (1 <<< cnt) - 1
  Nat.beq ((mask >>> lo) &&& ones) ones

private lemma allBitsFast_sound {mask lo cnt : ℕ} (h : allBitsFast mask lo cnt = true) :
    ∀ i < cnt, mask.testBit (lo + i) = true := by
  intro i hi
  simp only [allBitsFast, Nat.beq_eq] at h
  have h1 : 1 <<< cnt = 2 ^ cnt := by rw [Nat.shiftLeft_eq, one_mul]
  have hbit := congrArg (fun x => x.testBit i) h
  rw [Nat.testBit_and, Nat.testBit_shiftRight, h1, Nat.testBit_two_pow_sub_one] at hbit
  simp only [decide_eq_true hi, Bool.and_true] at hbit
  exact hbit

private def pdivs1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private lemma mask1155_ok :
    let m := subsetMask pdivs1155
    allBitsFast m 3 1144 && m.testBit 0 && m.testBit 1 && m.testBit 1148 && m.testBit 1149 = true := by
  decide

private lemma pdivs1155_nodup : pdivs1155.Nodup := by decide

private lemma pdivs1155_subset : pdivs1155.toFinset ⊆ (1155 : ℕ).properDivisors := by
  intro x hx
  have hx' := List.mem_toFinset.mp hx
  simp only [pdivs1155, List.mem_cons, List.not_mem_nil, or_false] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩

private lemma subSum_1155_proper {z : ℕ} (hz : z ≤ 1149) (h2 : z ≠ 2) (h1147 : z ≠ 1147) :
    SubSum (1155 : ℕ).properDivisors z := by
  have hok := mask1155_ok
  simp only [Bool.and_eq_true] at hok
  have hbit : (subsetMask pdivs1155).testBit z = true := by
    by_cases hz0 : z = 0
    · subst hz0; exact hok.1.1.1.2
    · by_cases hz1 : z = 1
      · subst hz1; exact hok.1.1.2
      · by_cases hz48 : z = 1148
        · subst hz48; exact hok.1.2
        · by_cases hz49 : z = 1149
          · subst hz49; exact hok.2
          · have h := allBitsFast_sound hok.1.1.1.1 (z - 3) (by omega)
            rwa [show 3 + (z - 3) = z by omega] at h
  exact subSum_mono pdivs1155_subset (subsetMask_sound pdivs1155 pdivs1155_nodup z hbit)

private def good1155 (x : ℕ) : Prop :=
  x ≤ 2304 ∧ x ≠ 2 ∧ x ≠ 1147 ∧ ¬(1150 ≤ x ∧ x ≤ 1154) ∧ x ≠ 1157 ∧ x ≠ 2302

private lemma subSum_1155_divs {z : ℕ} (hz : good1155 z) :
    SubSum (1155 : ℕ).divisors z := by
  rcases hz with ⟨h2304, h2, h1147, hmid, h1157, h2302⟩
  by_cases hle : z ≤ 1149
  · exact subSum_mono Nat.properDivisors_subset_divisors (subSum_1155_proper hle h2 h1147)
  · have hge : 1155 ≤ z := by omega
    obtain ⟨T, hT, hsum⟩ := subSum_1155_proper (z := z - 1155) (by omega) (by omega) (by omega)
    have hnot : (1155 : ℕ) ∉ T := fun hm => by
      have := (Nat.mem_properDivisors.mp (hT hm)).2; omega
    refine ⟨insert 1155 T, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hxT
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by norm_num⟩
      · exact Nat.properDivisors_subset_divisors (hT hxT)
    · rw [Finset.sum_insert hnot, id_eq, hsum]; omega

private lemma good1155_gap6 {t : ℕ} (ht : t ≤ 2304) :
    ∃ j < 6, j ≤ t ∧ good1155 (t - j) := by
  by_cases h0 : good1155 t
  · exact ⟨0, by omega, by omega, by simpa using h0⟩
  · by_cases ht2 : t = 2
    · exact ⟨1, by omega, by omega, by simp [good1155, ht2]⟩
    · by_cases ht47 : t = 1147
      · exact ⟨1, by omega, by omega, by simp [good1155, ht47]⟩
      · by_cases htmid : 1150 ≤ t ∧ t ≤ 1154
        · refine ⟨t - 1149, by omega, by omega, ?_⟩
          rw [show t - (t - 1149) = 1149 by omega]; simp [good1155]
        · by_cases ht57 : t = 1157
          · exact ⟨1, by omega, by omega, by simp [good1155, ht57]⟩
          · have ht02 : t = 2302 := by unfold good1155 at h0; omega
            exact ⟨1, by omega, by omega, by simp [good1155, ht02]⟩

private def S3 (p6 : ℕ) : Finset ℕ :=
  (1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1193 * ·) ∪ (1155 : ℕ).divisors.image (p6 * ·)

private lemma not_dvd_1155_of_gt {p : ℕ} (hp : 1155 < p) : ¬ p ∣ 1155 := fun h => by
  have := Nat.le_of_dvd (by norm_num) h; omega

private lemma S3_disjoint_and_sum {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1193 * ·)) ∧
    Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1193 * ·))
      ((1155 : ℕ).divisors.image (p6 * ·)) ∧
    (S3 p6).sum id = 2304 * (1 + 1193 + p6) := by
  have hp6P : p6.Prime := by rcases hp6 with rfl | rfl <;> norm_num
  have hd1 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1193 * ·)) :=
    (disjoint_image_mul_of_not_dvd (not_dvd_1155_of_gt (by omega)) _ (Finset.Subset.refl _)).symm
  have hd2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (1193 * ·))
      ((1155 : ℕ).divisors.image (p6 * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d2, hd2, rfl⟩ := Finset.mem_image.mp hx2
    simp only [Finset.mem_union] at hx1
    rcases hx1 with h1 | h2
    · exact not_dvd_1155_of_gt (by omega) ((dvd_mul_right p6 d2).trans (Nat.mem_divisors.mp h1).1)
    · obtain ⟨d1, hd1', heq⟩ := Finset.mem_image.mp h2
      have hdvd : p6 ∣ 1193 * d1 := ⟨d2, by linarith⟩
      rcases hp6P.dvd_mul.mp hdvd with h1193 | hd1d
      · have := Nat.le_of_dvd (by norm_num) h1193; omega
      · exact not_dvd_1155_of_gt (by omega) (hd1d.trans (Nat.mem_divisors.mp hd1').1)
  refine ⟨hd1, hd2, ?_⟩
  have hsum1155 : (1155 : ℕ).divisors.sum id = 2304 := by
    have : sigma 1 1155 = (1155 : ℕ).divisors.sum id := by simp [sigma_apply]
    rw [← this, sigma_1155]
  unfold S3
  rw [Finset.sum_union hd2, Finset.sum_union hd1,
      sum_image_mul (by norm_num), sum_image_mul (by omega : 0 < p6), hsum1155]
  ring

private lemma subSum_S3_of_triple {p6 a b c : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229)
    (ha : good1155 a) (hb : good1155 b) (hc : good1155 c) :
    SubSum (S3 p6) (a + 1193 * b + p6 * c) := by
  obtain ⟨hd1, hd2, _⟩ := S3_disjoint_and_sum hp6
  obtain ⟨Ta, hTa, hsa⟩ := subSum_1155_divs ha
  obtain ⟨Tb, hTb, hsb⟩ := subSum_1155_divs hb
  obtain ⟨Tc, hTc, hsc⟩ := subSum_1155_divs hc
  have hTb_im : Tb.image (1193 * ·) ⊆ (1155 : ℕ).divisors.image (1193 * ·) :=
    Finset.image_subset_image hTb
  have hTc_im : Tc.image (p6 * ·) ⊆ (1155 : ℕ).divisors.image (p6 * ·) :=
    Finset.image_subset_image hTc
  have hd_ab : Disjoint Ta (Tb.image (1193 * ·)) :=
    hd1.mono hTa hTb_im
  have hd_abc : Disjoint (Ta ∪ Tb.image (1193 * ·)) (Tc.image (p6 * ·)) :=
    hd2.mono (Finset.union_subset_union hTa hTb_im) hTc_im
  refine ⟨Ta ∪ Tb.image (1193 * ·) ∪ Tc.image (p6 * ·), ?_, ?_⟩
  · exact Finset.union_subset (Finset.union_subset_union hTa hTb_im |>.trans Finset.subset_union_left)
      (hTc_im.trans Finset.subset_union_right)
  · rw [Finset.sum_union hd_abc, Finset.sum_union hd_ab,
        sum_image_mul (by norm_num), sum_image_mul (by omega : 0 < p6), hsa, hsb, hsc]

private lemma S3_subset_properDivisors {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    S3 p6 ⊆ (1155 * 1193 * p6).properDivisors := by
  intro x hx
  simp only [S3, Finset.mem_union] at hx
  rcases hx with (h1 | h2) | h3
  · obtain ⟨hd, _⟩ := Nat.mem_divisors.mp h1
    have hle := Nat.le_of_dvd (by norm_num) hd
    exact Nat.mem_properDivisors.mpr ⟨hd.trans (dvd_mul_of_dvd_left (dvd_mul_right 1155 1193) p6), by omega⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨hd', _⟩ := Nat.mem_divisors.mp hd
    have hle := Nat.le_of_dvd (by norm_num) hd'
    refine Nat.mem_properDivisors.mpr ⟨?_, by omega⟩
    have : 1193 * d ∣ 1155 * 1193 := by rw [mul_comm]; exact Nat.mul_dvd_mul_right hd' 1193
    exact this.trans (dvd_mul_right _ p6)
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h3
    obtain ⟨hd', _⟩ := Nat.mem_divisors.mp hd
    have hle := Nat.le_of_dvd (by norm_num) hd'
    have hmul_le : p6 * d ≤ p6 * 1155 := Nat.mul_le_mul_left p6 hle
    refine Nat.mem_properDivisors.mpr ⟨?_, by rcases hp6 with rfl | rfl <;> omega⟩
    have : p6 * d ∣ 1155 * p6 := by rw [mul_comm]; exact Nat.mul_dvd_mul_right hd' p6
    exact this.trans ⟨1193, by ring⟩

private lemma S3_covers_slab {p6 c0 z : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229)
    (hc0 : good1155 c0) (hc1 : good1155 (c0 + 1))
    (hlo : p6 * c0 + 4772 ≤ z) (hhi : z ≤ p6 * c0 + 1300000) :
    SubSum (S3 p6) z := by
  set rem := z - p6 * c0
  set q := rem / 1193
  set r := rem % 1193
  have hqr : 1193 * q + r = rem := Nat.div_add_mod rem 1193
  have hr_lt : r < 1193 := Nat.mod_lt rem (by norm_num)
  have hq_lo : 4 ≤ q := by omega
  have hq_hi : q ≤ 1089 := by omega
  have hq_good : good1155 q := by unfold good1155; omega
  have hqm1_good : good1155 (q - 1) := by unfold good1155; omega
  by_cases hr_good : good1155 r
  · have hsum := subSum_S3_of_triple hp6 hr_good hq_good hc0
    rwa [show r + 1193 * q + p6 * c0 = z by omega] at hsum
  · by_cases hr2 : r = 2
    · have ha : good1155 1195 := by unfold good1155; omega
      have hsum := subSum_S3_of_triple hp6 ha hqm1_good hc0
      have h1 : 1193 * (q - 1) + 1193 = 1193 * q := by omega
      rwa [show 1195 + 1193 * (q - 1) + p6 * c0 = z by omega] at hsum
    · have hr_hole : r = 1147 ∨ (1150 ≤ r ∧ r ≤ 1154) ∨ r = 1157 := by
        unfold good1155 at hr_good; omega
      set d := p6 - 1193
      have hd_eq : p6 = 1193 + d := by omega
      have ha : good1155 (r - d) := by unfold good1155; omega
      have hsum := subSum_S3_of_triple hp6 ha hqm1_good hc1
      have heq : (r - d) + 1193 * (q - 1) + p6 * (c0 + 1) = z := by
        have h1 : 1193 * (q - 1) + 1193 = 1193 * q := by omega
        have h2 : p6 * (c0 + 1) = p6 * c0 + p6 := by ring
        omega
      rwa [heq] at hsum

private lemma S3_covers_mid {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    ∀ z, 4772 ≤ z → z ≤ 2304 * (1 + 1193 + p6) - 4772 → SubSum (S3 p6) z := by
  have hc0_0 : good1155 0 := by norm_num [good1155]
  have hc0_1 : good1155 (0 + 1) := by norm_num [good1155]
  have hc1_0 : good1155 1000 := by norm_num [good1155]
  have hc1_1 : good1155 (1000 + 1) := by norm_num [good1155]
  have hc2_0 : good1155 1800 := by norm_num [good1155]
  have hc2_1 : good1155 (1800 + 1) := by norm_num [good1155]
  have hhalf : ∀ z, 4772 ≤ z → z ≤ 2791297 → SubSum (S3 p6) z := by
    intro z hzL hzR
    by_cases h1 : z ≤ 1300000
    · exact S3_covers_slab (c0 := 0) hp6 hc0_0 hc0_1 (by simpa using hzL) (by simpa using h1)
    · by_cases h2 : z ≤ 2500000
      · exact S3_covers_slab (c0 := 1000) hp6 hc1_0 hc1_1 (by omega) (by omega)
      · exact S3_covers_slab (c0 := 1800) hp6 hc2_0 hc2_1 (by omega) (by omega)
  intro z hzL hzR
  by_cases hz : z ≤ 2791297
  · exact hhalf z hzL hz
  · have hcomp := subSum_complement (hhalf (2304 * (1 + 1193 + p6) - z) (by omega) (by omega))
    rw [(S3_disjoint_and_sum hp6).2.2] at hcomp
    have heq : 2304 * (1 + 1193 + p6) - (2304 * (1 + 1193 + p6) - z) = z := by omega
    rw [heq] at hcomp
    exact hcomp

private lemma S3_maxGap_low {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    ∀ k ≤ 4772, ∃ j < 6, j ≤ k ∧ SubSum (S3 p6) (k - j) := by
  intro k hk
  by_cases h1 : k ≤ 2304
  · obtain ⟨j, hj6, hjk, ha⟩ := good1155_gap6 h1
    refine ⟨j, hj6, hjk, ?_⟩
    have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 0)
      (by unfold good1155; omega : good1155 0)
    rwa [show k - j + 1193 * 0 + p6 * 0 = k - j by omega] at hsum
  · by_cases h2 : k ≤ 3497
    · obtain ⟨j, hj6, hjk, ha⟩ := good1155_gap6 (t := k - 1193) (by omega)
      refine ⟨j, hj6, by omega, ?_⟩
      have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 1)
        (by unfold good1155; omega : good1155 0)
      rwa [show k - 1193 - j + 1193 * 1 + p6 * 0 = k - j by omega] at hsum
    · by_cases h3 : k ≤ 4720
      · obtain ⟨j, hj6, hjk, ha⟩ := good1155_gap6 (t := k - 1193 - p6) (by omega)
        refine ⟨j, hj6, by omega, ?_⟩
        have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 1)
          (by unfold good1155; omega : good1155 1)
        rwa [show k - 1193 - p6 - j + 1193 * 1 + p6 * 1 = k - j by omega] at hsum
      · obtain ⟨j, hj6, hjk, ha⟩ := good1155_gap6 (t := k - 3 * 1193) (by omega)
        refine ⟨j, hj6, by omega, ?_⟩
        have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 3)
          (by unfold good1155; omega : good1155 0)
        rwa [show k - 3 * 1193 - j + 1193 * 3 + p6 * 0 = k - j by omega] at hsum

private lemma S3_low_mod12 {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    ∀ z ≤ 4772, z % 12 = 6 → ¬(p6 = 1223 ∧ z = 3570) → SubSum (S3 p6) z := by
  intro z hz hmod hne
  by_cases h1 : z ≤ 2304
  · have ha : good1155 z := by unfold good1155; omega
    have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 0)
      (by unfold good1155; omega : good1155 0)
    rwa [show z + 1193 * 0 + p6 * 0 = z by omega] at hsum
  · by_cases h2 : z ≤ 3494
    · by_cases hz2346 : z = 2346
      · have ha : good1155 (z - p6) := by unfold good1155; omega
        have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 0)
          (by unfold good1155; omega : good1155 1)
        rwa [show z - p6 + 1193 * 0 + p6 * 1 = z by omega] at hsum
      · have ha : good1155 (z - 1193) := by unfold good1155; omega
        have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 1)
          (by unfold good1155; omega : good1155 0)
        rwa [show z - 1193 + 1193 * 1 + p6 * 0 = z by omega] at hsum
    · by_cases h3 : z ≤ 3576
      · have ha : good1155 (z - 1193 - p6) := by unfold good1155; omega
        have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 1)
          (by unfold good1155; omega : good1155 1)
        rwa [show z - 1193 - p6 + 1193 * 1 + p6 * 1 = z by omega] at hsum
      · have ha : good1155 (z - 3 * 1193) := by unfold good1155; omega
        have hsum := subSum_S3_of_triple hp6 ha (by unfold good1155; omega : good1155 3)
          (by unfold good1155; omega : good1155 0)
        rwa [show z - 3 * 1193 + 1193 * 3 + p6 * 0 = z by omega] at hsum

private lemma sigma_base_eq {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    sigma 1 (1155 * 1193 * p6) = 2304 * 1194 * (p6 + 1) := by
  have hp5P : Nat.Prime 1193 := by norm_num
  have hp6P : p6.Prime := by rcases hp6 with rfl | rfl <;> norm_num
  have hcop1 : Nat.Coprime 1155 1193 := (hp5P.coprime_iff_not_dvd.mpr (not_dvd_1155_of_gt (by omega))).symm
  have hcop2 : Nat.Coprime (1155 * 1193) p6 := (hp6P.coprime_iff_not_dvd.mpr (fun h => by
    rcases hp6P.dvd_mul.mp h with h1 | h2
    · exact not_dvd_1155_of_gt (by omega) h1
    · have := Nat.le_of_dvd (by norm_num) h2; omega)).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop2,
      isMultiplicative_sigma.map_mul_of_coprime hcop1,
      sigma_1155, sigma_one_prime hp5P, sigma_one_prime hp6P]

private lemma coversGood_base {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    CoversGood (1155 * 1193 * p6) 4772 6 := by
  have hp5P : Nat.Prime 1193 := by norm_num
  have hp6P : p6.Prime := by rcases hp6 with rfl | rfl <;> norm_num
  have hS3_sub := S3_subset_properDivisors hp6
  set Q := 1193 * p6
  set M_S3 := 2304 * (1 + 1193 + p6)
  have hK_eq : sigma 1 (1155 * 1193 * p6) - 1155 * 1193 * p6 = 1149 * Q + M_S3 := by
    rw [sigma_base_eq hp6]
    have : 2304 * 1194 * (p6 + 1) = 1155 * 1193 * p6 + (1149 * (1193 * p6) + 2304 * (1 + 1193 + p6)) := by ring
    omega
  have hdisj_Q : ∀ T1 ⊆ (1155 : ℕ).properDivisors, ∀ T2 ⊆ S3 p6,
      Disjoint (T1.image (Q * ·)) T2 := by
    intro T1 _ T2 hT2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
    have hxS3 := hT2 hx2
    simp only [S3, Finset.mem_union] at hxS3
    rcases hxS3 with (h1 | h2) | h3
    · have hp5d : 1193 ∣ 1155 := ((dvd_mul_right 1193 p6).trans (dvd_mul_right Q d)).trans (Nat.mem_divisors.mp h1).1
      exact not_dvd_1155_of_gt (by omega) hp5d
    · obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp h2
      have hp6d : p6 ∣ 1193 * d' := ⟨1193 * d, by simp only [Q] at heq; linarith⟩
      rcases hp6P.dvd_mul.mp hp6d with h1193 | hd'd
      · have := Nat.le_of_dvd (by norm_num) h1193; omega
      · exact not_dvd_1155_of_gt (by omega) (hd'd.trans (Nat.mem_divisors.mp hd').1)
    · obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp h3
      have hp5d : 1193 ∣ p6 * d' := ⟨p6 * d, by simp only [Q] at heq; linarith⟩
      rcases hp5P.dvd_mul.mp hp5d with hp6' | hd'd
      · rcases hp6P.eq_one_or_self_of_dvd 1193 hp6' with h1 | h2 <;> omega
      · exact not_dvd_1155_of_gt (by omega) (hd'd.trans (Nat.mem_divisors.mp hd').1)
  have hp6_pos : 0 < p6 := by omega
  have hQ_pos : 0 < Q := Nat.mul_pos (by norm_num) hp6_pos
  have hQ_sub : ∀ T ⊆ (1155 : ℕ).properDivisors, T.image (Q * ·) ⊆ (1155 * 1193 * p6).properDivisors := by
    intro T hT
    have h := image_mul_subset_properDivisors (v := 1155) (p := Q) hQ_pos hT
    rwa [show 1155 * Q = 1155 * 1193 * p6 by simp [Q]; ring] at h
  refine ⟨by omega, ?_, ?_⟩
  · intro z hzL hzR
    rw [hK_eq] at hzR
    by_cases hz1 : z ≤ M_S3 - 4772
    · exact subSum_mono hS3_sub (S3_covers_mid hp6 z hzL hz1)
    · by_cases hz2 : 1149 * Q + 4772 ≤ z
      · obtain ⟨T2, hT2, hsum2⟩ := S3_covers_mid hp6 (z - 1149 * Q) (by omega) (by omega)
        refine ⟨(1155 : ℕ).properDivisors.image (Q * ·) ∪ T2,
          Finset.union_subset (hQ_sub _ (Finset.Subset.refl _)) (hT2.trans hS3_sub), ?_⟩
        rw [Finset.sum_union (hdisj_Q _ (Finset.Subset.refl _) T2 hT2),
            sum_image_mul hQ_pos, sum_properDivisors_eq, sigma_1155, hsum2]
        have hcomm : Q * (2304 - 1155) = 1149 * Q := by ring
        rw [hcomm]; omega
      · set q := (z - 4772) / Q
        set r := (z - 4772) % Q
        have hqr : Q * q + r = z - 4772 := Nat.div_add_mod (z - 4772) Q
        have hr_lt : r < Q := Nat.mod_lt (z - 4772) hQ_pos
        have hq_le : q ≤ 1148 := by
          have h1 : Q * q < Q * 1149 := by
            have : z - 4772 < 1149 * Q := by omega
            have : Q * q ≤ z - 4772 := by omega
            nlinarith
          have h2 : q < 1149 := Nat.lt_of_mul_lt_mul_left h1
          omega
        have hq_step : ∃ j < 2, j ≤ q ∧ SubSum (1155 : ℕ).properDivisors (q - j) := by
          have hq0 : 0 ≤ q := Nat.zero_le q
          by_cases hbad : q = 2 ∨ q = 1147
          · exact ⟨1, by omega, by omega, subSum_1155_proper (z := q - 1) (by omega) (by omega) (by omega)⟩
          · exact ⟨0, by omega, by omega, by simpa using subSum_1155_proper (z := q) (by omega) (by omega) (by omega)⟩
        obtain ⟨j, hj2, hjq, ⟨T1, hT1, hsum1⟩⟩ := hq_step
        set s := 4772 + r + j * Q
        have hs_eq : Q * (q - j) + s = z := by
          have h1 : Q * (q - j) + Q * j = Q * q := by rw [← Nat.mul_add, Nat.sub_add_cancel hjq]
          have h2 : j * Q = Q * j := mul_comm j Q
          omega
        have hsR : s ≤ M_S3 - 4772 := by
          have : j * Q ≤ Q := by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
          rcases hp6 with rfl | rfl <;> simp only [Q, M_S3] at hr_lt this ⊢ <;> omega
        obtain ⟨T2, hT2, hsum2⟩ := S3_covers_mid hp6 s (by omega) hsR
        refine ⟨T1.image (Q * ·) ∪ T2,
          Finset.union_subset (hQ_sub T1 hT1) (hT2.trans hS3_sub), ?_⟩
        rw [Finset.sum_union (hdisj_Q T1 hT1 T2 hT2), sum_image_mul hQ_pos, hsum1, hsum2]
        exact hs_eq
  · intro k hk
    obtain ⟨j, hj6, hjk, hsum⟩ := S3_maxGap_low hp6 k hk
    exact ⟨j, hj6, hjk, subSum_mono hS3_sub hsum⟩

private lemma res_mod_1193 {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    ∀ r < 1193, ∃ s ≤ 2386, s % 1193 = r ∧ SubSum (1155 * p6).divisors s := by
  have hp6_pos : 0 < p6 := by omega
  have h1155p6_ne : 1155 * p6 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by norm_num) hp6_pos)
  have hd_disj : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (p6 * ·)) :=
    (disjoint_image_mul_of_not_dvd (not_dvd_1155_of_gt (by omega)) _ (Finset.Subset.refl _)).symm
  have h1155_sub : (1155 : ℕ).divisors ⊆ (1155 * p6).divisors :=
    Nat.divisors_subset_of_dvd h1155p6_ne (dvd_mul_right 1155 p6)
  intro r hr
  by_cases hgood : good1155 r
  · exact ⟨r, by omega, Nat.mod_eq_of_lt hr, subSum_mono h1155_sub (subSum_1155_divs hgood)⟩
  · by_cases hr2 : r = 2
    · exact ⟨1195, by omega, by omega, subSum_mono h1155_sub (subSum_1155_divs (by unfold good1155; omega))⟩
    · set d := p6 - 1193
      have hr_hole : r = 1147 ∨ (1150 ≤ r ∧ r ≤ 1154) ∨ r = 1157 := by
        by_contra h; exact hgood ⟨by omega, hr2, by omega, by omega, by omega, by omega⟩
      have ha : good1155 (r - d) := by rcases hp6 with rfl | rfl <;> (unfold good1155; omega)
      obtain ⟨Ta, hTa, hsa⟩ := subSum_1155_divs ha
      have hdisj : Disjoint Ta ({p6} : Finset ℕ) := by
        have hsub1 : ({p6} : Finset ℕ) ⊆ (1155 : ℕ).divisors.image (p6 * ·) := by
          intro x hx; simp only [Finset.mem_singleton] at hx; rw [hx]
          exact Finset.mem_image.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by norm_num⟩, mul_one p6⟩
        exact hd_disj.mono hTa hsub1
      have hmod_eq : ((r - d) + p6) % 1193 = r := by
        have h1 : (r - d) + p6 = r + 1193 := by omega
        rw [h1]; omega
      refine ⟨(r - d) + p6, by omega, hmod_eq, Ta ∪ {p6}, ?_, ?_⟩
      · refine Finset.union_subset (hTa.trans h1155_sub) ?_
        intro x hx; simp only [Finset.mem_singleton] at hx; rw [hx]
        exact Nat.mem_divisors.mpr ⟨dvd_mul_left p6 1155, h1155p6_ne⟩
      · rw [Finset.sum_union hdisj, hsa, Finset.sum_singleton, id_eq]

private lemma res_mod_p6 {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    ∀ r < p6, ∃ s ≤ 2386, s % p6 = r ∧ SubSum (1155 * 1193).divisors s := by
  have hd_disj : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (1193 * ·)) :=
    (disjoint_image_mul_of_not_dvd (not_dvd_1155_of_gt (by omega)) _ (Finset.Subset.refl _)).symm
  have h1155_sub : (1155 : ℕ).divisors ⊆ (1155 * 1193).divisors :=
    Nat.divisors_subset_of_dvd (by norm_num) (dvd_mul_right 1155 1193)
  intro r hr
  by_cases hgood : good1155 r
  · exact ⟨r, by omega, Nat.mod_eq_of_lt hr, subSum_mono h1155_sub (subSum_1155_divs hgood)⟩
  · by_cases hr2 : r = 2
    · refine ⟨2 + p6, by omega, by rcases hp6 with rfl | rfl <;> omega,
        subSum_mono h1155_sub (subSum_1155_divs (by unfold good1155; omega))⟩
    · set d := p6 - 1193
      have hr_hole : r = 1147 ∨ (1150 ≤ r ∧ r ≤ 1154) ∨ r = 1157 := by
        by_contra h; exact hgood ⟨by omega, hr2, by omega, by omega, by omega, by omega⟩
      have ha : good1155 (r + d) := by rcases hp6 with rfl | rfl <;> (unfold good1155; omega)
      obtain ⟨Ta, hTa, hsa⟩ := subSum_1155_divs ha
      have hdisj : Disjoint Ta ({1193} : Finset ℕ) := by
        have hsub1 : ({1193} : Finset ℕ) ⊆ (1155 : ℕ).divisors.image (1193 * ·) := by
          intro x hx; simp only [Finset.mem_singleton] at hx; rw [hx]
          exact Finset.mem_image.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by norm_num⟩, mul_one 1193⟩
        exact hd_disj.mono hTa hsub1
      have hmod_eq : ((r + d) + 1193) % p6 = r := by
        have h1 : (r + d) + 1193 = r + p6 := by omega
        rw [h1]; rcases hp6 with rfl | rfl <;> omega
      refine ⟨(r + d) + 1193, by omega, hmod_eq, Ta ∪ {1193}, ?_, ?_⟩
      · refine Finset.union_subset (hTa.trans h1155_sub) ?_
        intro x hx; simp only [Finset.mem_singleton] at hx; rw [hx]
        exact Nat.mem_divisors.mpr ⟨dvd_mul_left 1193 1155, by norm_num⟩
      · rw [Finset.sum_union hdisj, hsa, Finset.sum_singleton, id_eq]

/- ### Section 4: Unified Solver for `p6 ∈ {1223, 1229}` and `OMA.solution` -/

private lemma solve_p6 {p6 p7 p8 e5 e6 e7 e8 n : ℕ}
    (hp6 : p6 = 1223 ∨ p6 = 1229)
    (hp7P : p7.Prime) (hp7_odd : Odd p7) (hp7_lo : p6 + 2 ≤ p7)
    (hp8P : p8.Prime) (hp8_odd : Odd p8) (hp8_lo : p7 + 2 ≤ p8)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hn_eq : n = 1155 * 1193 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8)
    (hn_lt : n < 10 ^ 21) (hn_weird : n.Weird) : False := by
  have hp5P : Nat.Prime 1193 := by norm_num
  have hp6P : p6.Prime := by rcases hp6 with rfl | rfl <;> norm_num
  have hn_ab : n.Abundant := hn_weird.1
  have hn_not_pp : ¬ n.Pseudoperfect := hn_weird.2
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
      (pow_pos hp5P.pos e5)) (pow_pos hp6P.pos e6)) (pow_pos hp7P.pos e7)) (pow_pos hp8P.pos e8)
  have hbase_K : 1679000000 ≤ sigma 1 (1155 * 1193 * p6) - 1155 * 1193 * p6 := by
    rw [sigma_base_eq hp6]; rcases hp6 with rfl | rfl <;> omega
  -- Coprimality helpers
  have hcop_5_1155p6 : ¬ 1193 ∣ 1155 * p6 := fun h => by
    rcases hp5P.dvd_mul.mp h with h1 | h2
    · exact not_dvd_1155_of_gt (by omega) h1
    · rcases hp6P.eq_one_or_self_of_dvd 1193 h2 with h1 | h2 <;> omega
  have hcop_6_1155_5e : ¬ p6 ∣ 1155 * 1193 ^ e5 := fun h => by
    rcases hp6P.dvd_mul.mp h with h1 | h2
    · exact not_dvd_1155_of_gt (by omega) h1
    · have := Nat.le_of_dvd (by norm_num) (hp6P.dvd_of_dvd_pow h2); omega
  have hcop_7_M6 : ¬ p7 ∣ 1155 * 1193 ^ e5 * p6 ^ e6 := fun h => by
    rcases hp7P.dvd_mul.mp h with h1 | h2
    · rcases hp7P.dvd_mul.mp h1 with h11 | h12
      · exact not_dvd_1155_of_gt (by omega) h11
      · have := Nat.le_of_dvd (by norm_num) (hp7P.dvd_of_dvd_pow h12); omega
    · have := Nat.le_of_dvd (by omega) (hp7P.dvd_of_dvd_pow h2); omega
  have hcop_8_M7 : ¬ p8 ∣ 1155 * 1193 ^ e5 * p6 ^ e6 * p7 ^ e7 := fun h => by
    rcases hp8P.dvd_mul.mp h with h1 | h2
    · rcases hp8P.dvd_mul.mp h1 with h11 | h12
      · rcases hp8P.dvd_mul.mp h11 with h111 | h112
        · exact not_dvd_1155_of_gt (by omega) h111
        · have := Nat.le_of_dvd (by norm_num) (hp8P.dvd_of_dvd_pow h112); omega
      · have := Nat.le_of_dvd (by omega) (hp8P.dvd_of_dvd_pow h12); omega
    · have := Nat.le_of_dvd hp7P.pos (hp8P.dvd_of_dvd_pow h2); omega
  -- Exact factorization of sigma 1 n
  have hsig_n : sigma 1 n = 2304 * sigma 1 (1193 ^ e5) * sigma 1 (p6 ^ e6) *
      sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) := by
    have hc1 : Nat.Coprime 1155 (1193 ^ e5) :=
      (hp5P.coprime_iff_not_dvd.mpr (not_dvd_1155_of_gt (by omega))).symm.pow_right e5
    have hc2 : Nat.Coprime (1155 * 1193 ^ e5) (p6 ^ e6) :=
      (hp6P.coprime_iff_not_dvd.mpr hcop_6_1155_5e).symm.pow_right e6
    have hc3 : Nat.Coprime (1155 * 1193 ^ e5 * p6 ^ e6) (p7 ^ e7) :=
      (hp7P.coprime_iff_not_dvd.mpr hcop_7_M6).symm.pow_right e7
    have hc4 : Nat.Coprime (1155 * 1193 ^ e5 * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
      (hp8P.coprime_iff_not_dvd.mpr hcop_8_M7).symm.pow_right e8
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hc4,
        isMultiplicative_sigma.map_mul_of_coprime hc3,
        isMultiplicative_sigma.map_mul_of_coprime hc2,
        isMultiplicative_sigma.map_mul_of_coprime hc1, sigma_1155]
  -- E % 12 = 6
  set E := sigma 1 n - 2 * n
  have h2n_lt : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hn_ab
  have hn_odd : Odd n := by
    rw [hn_eq]
    have h1 : Odd (1155 : ℕ) := ⟨577, rfl⟩
    have h2 : Odd (1193 : ℕ) := ⟨596, rfl⟩
    have h3 : Odd p6 := by rcases hp6 with rfl | rfl; exact ⟨611, rfl⟩; exact ⟨614, rfl⟩
    exact Odd.mul (Odd.mul (Odd.mul (Odd.mul h1 (Odd.pow h2)) (Odd.pow h3)) (Odd.pow hp7_odd)) (Odd.pow hp8_odd)
  have hE_mod12 : E % 12 = 6 := by
    have h12_sig : 12 ∣ sigma 1 n := by
      rw [hsig_n]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by norm_num : 12 ∣ 2304) _) _) _) _
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by norm_num : 3 ∣ 1155) _) _) _) _
    obtain ⟨a, ha⟩ := h12_sig
    obtain ⟨b, hb⟩ := h3_n
    obtain ⟨k, hk⟩ := hn_odd
    omega
  -- Helper: sigma 1 b ≤ sigma 1 (b * p) - b * p
  have hsig_le_K : ∀ {b p : ℕ}, 0 < b → 1 < p → sigma 1 b ≤ sigma 1 (b * p) - b * p := by
    intro b p hb0 hp1
    have hsub := divisors_subset_properDivisors_mul hb0 hp1
    rw [← sum_properDivisors_eq, sigma_apply]
    simp only [pow_one]
    exact Finset.sum_le_sum_of_subset hsub
  -- Step 1: Lift 1193^(e5 - 1)
  have hc_e5 : CoversGood (1155 * 1193 ^ e5 * p6) 4772 6 := by
    set b1 := 1155 * p6
    have hb1_0 : 0 < b1 := Nat.mul_pos (by norm_num) (by omega)
    have heq1 : b1 * 1193 ^ 1 = 1155 * 1193 * p6 := by simp [b1]; ring
    have hK1 : 1679000000 ≤ sigma 1 (b1 * 1193 ^ 1) - b1 * 1193 ^ 1 := by rw [heq1]; exact hbase_K
    have hcomp1 : sigma 1 b1 + 1193 * 4772 ≤ (sigma 1 (b1 * 1193 ^ 1) - b1 * 1193 ^ 1 - 4772) * 1193 := by
      have h1 : sigma 1 b1 ≤ sigma 1 (b1 * 1193 ^ 1) - b1 * 1193 ^ 1 := by
        simpa [pow_one] using hsig_le_K hb1_0 (by norm_num : 1 < 1193)
      omega
    have hc := coversGood_mul_base_pow hp5P hb1_0 hcop_5_1155p6 (k0 := 1) (e := e5 - 1)
      (heq1.symm ▸ coversGood_base hp6) (res_mod_1193 hp6) (by omega) hcomp1
    rwa [show b1 * 1193 ^ (1 + (e5 - 1)) = 1155 * 1193 ^ e5 * p6 by
      rw [show 1 + (e5 - 1) = e5 by omega]; simp [b1]; ring] at hc
  -- Step 2: Lift p6^(e6 - 1)
  set M6 := 1155 * 1193 ^ e5 * p6 ^ e6
  have hM6_pos : 0 < M6 := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hp5P.pos e5)) (pow_pos hp6P.pos e6)
  have hc_M6 : CoversGood M6 4772 6 := by
    set b2 := 1155 * 1193 ^ e5
    have hb2_0 : 0 < b2 := Nat.mul_pos (by norm_num) (pow_pos hp5P.pos e5)
    have heq2 : b2 * p6 ^ 1 = 1155 * 1193 ^ e5 * p6 := by simp [b2]
    have hK2 : 1679000000 ≤ sigma 1 (b2 * p6 ^ 1) - b2 * p6 ^ 1 := by
      have hsub : (1155 * 1193 * p6).properDivisors ⊆ (b2 * p6 ^ 1).properDivisors := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' he5
        have hmul : b2 * p6 ^ 1 = (1155 * 1193 * p6) * 1193 ^ k := by simp [b2, hk, pow_succ]; ring
        rw [hmul]; exact properDivisors_subset_mul (pow_pos hp5P.pos k)
      have hle := Finset.sum_le_sum_of_subset (f := id) hsub
      rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
      omega
    have hres2 : ∀ r < p6, ∃ s ≤ 2386, s % p6 = r ∧ SubSum b2.divisors s := by
      intro r hr
      obtain ⟨s, hsB, hsmod, hsum⟩ := res_mod_p6 hp6 r hr
      have hdvd : 1155 * 1193 ∣ b2 := Nat.mul_dvd_mul_left 1155 (dvd_pow_self 1193 (by omega))
      exact ⟨s, hsB, hsmod, subSum_mono (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hb2_0) hdvd) hsum⟩
    have hcomp2 : sigma 1 b2 + p6 * 4772 ≤ (sigma 1 (b2 * p6 ^ 1) - b2 * p6 ^ 1 - 4772) * p6 := by
      have h1 : sigma 1 b2 ≤ sigma 1 (b2 * p6 ^ 1) - b2 * p6 ^ 1 := by
        simpa [pow_one] using hsig_le_K hb2_0 (by omega : 1 < p6)
      have h2 : (sigma 1 (b2 * p6 ^ 1) - b2 * p6 ^ 1 - 4772) * 1223 ≤
          (sigma 1 (b2 * p6 ^ 1) - b2 * p6 ^ 1 - 4772) * p6 :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hc := coversGood_mul_base_pow hp6P hb2_0 hcop_6_1155_5e (k0 := 1) (e := e6 - 1)
      (heq2.symm ▸ hc_e5) hres2 (by omega) hcomp2
    rwa [show b2 * p6 ^ (1 + (e6 - 1)) = M6 by
      rw [show 1 + (e6 - 1) = e6 by omega]] at hc
  -- Step 3: Lift p7^e7 and p8^e8 using n < 10^21 size bounds
  have hK_M6 : 1679000000 ≤ sigma 1 M6 - M6 := by
    have hsub : (1155 * 1193 * p6).properDivisors ⊆ M6.properDivisors := by
      obtain ⟨k5, hk5⟩ := Nat.exists_eq_add_of_le' he5
      obtain ⟨k6, hk6⟩ := Nat.exists_eq_add_of_le' he6
      have hmul : M6 = (1155 * 1193 * p6) * (1193 ^ k5 * p6 ^ k6) := by
        simp only [M6, hk5, hk6, pow_succ]; ring
      rw [hmul]; exact properDivisors_subset_mul (Nat.mul_pos (pow_pos hp5P.pos k5) (pow_pos hp6P.pos k6))
    have hle := Finset.sum_le_sum_of_subset (f := id) hsub
    rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
    omega
  have hp7_lt : p7 < 10 ^ 6 := by
    by_contra hge; push Not at hge
    have h5 : 1193 ≤ 1193 ^ e5 := Nat.le_self_pow (by omega) 1193
    have h6 : 1223 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
    have h7 : 10 ^ 6 ≤ p7 ^ e7 := le_trans hge (Nat.le_self_pow (by omega) p7)
    have h8 : 10 ^ 6 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (by omega) p8)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 h5) h6) h7) h8
    rw [← hn_eq] at hprod
    have hbig : 10 ^ 21 < 1155 * 1193 * 1223 * 10 ^ 6 * 10 ^ 6 := by norm_num
    omega
  have hc_M7 : CoversGood (M6 * p7 ^ e7) 4772 6 := by
    have h2K := two_mul_K_ge_of_1155 (Nat.ne_of_gt hM6_pos)
      (dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _)
    have hKp7 : (sigma 1 M6 - M6) * 1225 ≤ (sigma 1 M6 - M6) * p7 :=
      Nat.mul_le_mul_left _ (by omega)
    exact coversGood_mul_prime_pow hp7P hM6_pos hcop_7_M6 hc_M6
      (le_trans (by norm_num) hK_M6) (by norm_num)
      (by clear * - hp7_lt hK_M6; omega) (by clear * - h2K hKp7 hK_M6; omega)
  set M7 := M6 * p7 ^ e7
  have hM7_pos : 0 < M7 := Nat.mul_pos hM6_pos (pow_pos hp7P.pos e7)
  have hK_M7 : 2050000000000 ≤ sigma 1 M7 - M7 := by
    have hsub : (M6 * p7 ^ 1).properDivisors ⊆ M7.properDivisors := by
      obtain ⟨k7, hk7⟩ := Nat.exists_eq_add_of_le' he7
      have hmul : M7 = (M6 * p7 ^ 1) * p7 ^ k7 := by simp only [M7, hk7, pow_succ]; ring
      rw [hmul]; exact properDivisors_subset_mul (pow_pos hp7P.pos k7)
    have hle := Finset.sum_le_sum_of_subset (f := id) hsub
    rw [sum_properDivisors_eq, sum_properDivisors_eq] at hle
    have hK_step := K_mul_prime_pow_succ (b := M6) (p := p7) (k := 0) hp7P hcop_7_M6
    simp only [pow_zero, zero_add, mul_one] at hK_step
    have h1 : 1679000000 * 1225 ≤ (sigma 1 M6 - M6) * p7 := Nat.mul_le_mul hK_M6 (by omega)
    omega
  have hp8_lt : p8 < 10 ^ 9 := by
    by_contra hge; push Not at hge
    have h5 : 1193 ≤ 1193 ^ e5 := Nat.le_self_pow (by omega) 1193
    have h6 : 1223 ≤ p6 ^ e6 := le_trans (by omega) (Nat.le_self_pow (by omega) p6)
    have h7 : 1225 ≤ p7 ^ e7 := le_trans (by omega) (Nat.le_self_pow (by omega) p7)
    have h8 : 10 ^ 9 ≤ p8 ^ e8 := le_trans hge (Nat.le_self_pow (by omega) p8)
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 h5) h6) h7) h8
    rw [← hn_eq] at hprod
    have hbig : 10 ^ 21 < 1155 * 1193 * 1223 * 1225 * 10 ^ 9 := by norm_num
    omega
  have hc_n : CoversGood n 4772 6 := by
    have h2K := two_mul_K_ge_of_1155 (Nat.ne_of_gt hM7_pos)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _) _)
    have hKp8 : (sigma 1 M7 - M7) * 1227 ≤ (sigma 1 M7 - M7) * p8 :=
      Nat.mul_le_mul_left _ (by omega)
    have hc := coversGood_mul_prime_pow (e := e8) hp8P hM7_pos hcop_8_M7 hc_M7
      (le_trans (by norm_num) hK_M7) (by norm_num)
      (by clear * - hp8_lt hK_M7; omega) (by clear * - h2K hKp8 hK_M7; omega)
    rwa [show M7 * p8 ^ e8 = n by rw [hn_eq]] at hc
  -- Step 4: Close all E
  apply hn_not_pp
  apply pseudoperfect_of_subSum_E hn_pos hn_ab
  by_cases hE_ge : 4772 ≤ E
  · have hn_ge : 4772 ≤ n := by
      have h1 : 1155 * 1193 ≤ n := by
        rw [hn_eq]
        have h5 : 1193 ≤ 1193 ^ e5 := Nat.le_self_pow (by omega) 1193
        have h6 : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6P.pos
        have h7 : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ hp7P.pos
        have h8 : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8P.pos
        have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 h5) h6) h7) h8
        simpa using hprod
      omega
    exact hc_n.2.1 E hE_ge (by omega)
  · by_cases hexc : p6 = 1223 ∧ E = 3570
    · -- Only low hole: p6 = 1223 and E = 3570. Abundancy gives 1229 <= p7 <= 2122, p7 != 1230.
      obtain ⟨hp6_1223, hE3570⟩ := hexc
      have hp7_le2122 : p7 ≤ 2122 := by
        by_contra hgt; push Not at hgt
        have hs5 := sigma_prime_pow_mul_pred_lt hp5P e5
        have hs6 := sigma_prime_pow_mul_pred_lt hp6P e6
        have hs7 := sigma_prime_pow_mul_pred_le_of_le (p := 2123) (e := e7) hp7P hgt (by omega)
        have hs8 := sigma_prime_pow_mul_pred_le_of_le (p := 2123) (e := e8) hp8P (by omega) (by omega)
        have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hs5 hs6) hs7) hs8
        have hmul := Nat.mul_lt_mul_of_pos_left hprod (by norm_num : 0 < 2304)
        have hL : 2304 * (sigma 1 (1193 ^ e5) * (1193 - 1) * (sigma 1 (p6 ^ e6) * (p6 - 1)) *
            (sigma 1 (p7 ^ e7) * (2123 - 1)) * (sigma 1 (p8 ^ e8) * (2123 - 1))) =
            sigma 1 n * (1192 * 1222 * 2122 * 2122) := by
          rw [hsig_n, hp6_1223]; ring
        have hR : 2304 * (1193 * 1193 ^ e5 * (p6 * p6 ^ e6) * (2123 * p7 ^ e7) * (2123 * p8 ^ e8)) * 1155 =
            n * (2304 * 1193 * 1223 * 2123 * 2123) := by
          simp only [hn_eq, M7, M6, hp6_1223]; ring
        have hstrict : sigma 1 n * (1192 * 1222 * 2122 * 2122) * 1155 <
            n * (2304 * 1193 * 1223 * 2123 * 2123) := by
          rw [← hL, ← hR]; exact Nat.mul_lt_mul_of_pos_right hmul (by norm_num)
        have hcoeff : 2304 * 1193 * 1223 * 2123 * 2123 ≤ 2 * (1192 * 1222 * 2122 * 2122) * 1155 := by norm_num
        have hab1 : 2 * n * ((1192 * 1222 * 2122 * 2122) * 1155) <
            sigma 1 n * ((1192 * 1222 * 2122 * 2122) * 1155) :=
          Nat.mul_lt_mul_of_pos_right h2n_lt (by norm_num)
        nlinarith
      have hp7_ge1229 : 1229 ≤ p7 := by
        rw [hp6_1223] at hp7_lo
        by_contra hlt; push Not at hlt
        interval_cases p7 <;> exact absurd hp7P (by norm_num)
      have hp7_ne1230 : p7 ≠ 1230 := fun h => by subst h; obtain ⟨k, hk⟩ := hp7_odd; omega
      set a := 3570 - 1193 - p7
      obtain ⟨T, hT, hsumT⟩ := subSum_1155_proper (z := a) (by omega) (by omega) (by omega)
      have h1193_not : (1193 : ℕ) ∉ T := fun hm => by
        have := (Nat.mem_properDivisors.mp (hT hm)).2; omega
      have hp7_not : p7 ∉ insert (1193 : ℕ) T := fun hm => by
        simp only [Finset.mem_insert] at hm
        rcases hm with h1 | h2
        · omega
        · have := (Nat.mem_properDivisors.mp (hT h2)).2; omega
      have h1155_dvd : 1155 ∣ n := by
        rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 1155 _) _) _) _
      have h1193_dvd : 1193 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self 1193 (by omega)) 1155) _) _) _
      have hp7_dvd : p7 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p7 (by omega)) _) _
      have hn_gt_p7 : p7 < n := by
        have : 1155 * p7 ≤ n := by
          rw [hn_eq]
          have h5 : 1 ≤ 1193 ^ e5 := Nat.one_le_pow _ _ hp5P.pos
          have h6 : 1 ≤ p6 ^ e6 := Nat.one_le_pow _ _ hp6P.pos
          have h7 : p7 ≤ p7 ^ e7 := Nat.le_self_pow (by omega) p7
          have h8 : 1 ≤ p8 ^ e8 := Nat.one_le_pow _ _ hp8P.pos
          have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 h5) h6) h7) h8
          simpa using hprod
        omega
      refine ⟨insert p7 (insert 1193 T), ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxT
        · exact Nat.mem_properDivisors.mpr ⟨hp7_dvd, hn_gt_p7⟩
        · exact Nat.mem_properDivisors.mpr ⟨h1193_dvd, by omega⟩
        · obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp (hT hxT)
          exact Nat.mem_properDivisors.mpr ⟨hd.trans h1155_dvd, by omega⟩
      · rw [Finset.sum_insert hp7_not, Finset.sum_insert h1193_not, id_eq, id_eq, hsumT]
        omega
    · have hbase_sub : (1155 * 1193 * p6).properDivisors ⊆ n.properDivisors := by
        obtain ⟨k5, hk5⟩ := Nat.exists_eq_add_of_le' he5
        obtain ⟨k6, hk6⟩ := Nat.exists_eq_add_of_le' he6
        have hmul : n = (1155 * 1193 * p6) * (1193 ^ k5 * p6 ^ k6 * p7 ^ e7 * p8 ^ e8) := by
          simp only [hn_eq, M7, M6, hk5, hk6, pow_succ]; ring
        rw [hmul]
        exact properDivisors_subset_mul (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (pow_pos hp5P.pos k5) (pow_pos hp6P.pos k6)) (pow_pos hp7P.pos e7)) (pow_pos hp8P.pos e8))
      exact subSum_mono ((S3_subset_properDivisors hp6).trans hbase_sub)
        (S3_low_mod12 hp6 E (by omega) hE_mod12 hexc)

private lemma closes_p6 {p6 : ℕ} (hp6 : p6 = 1223 ∨ p6 = 1229) :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1193, 1, false), (p6, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) (p6 + 2)) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hfa, hfold, hlen⟩ _ n hn_lt hn_weird _
  rcases xs with _ | ⟨x3, _ | ⟨x5, _ | ⟨x7, _ | ⟨x11, _ | ⟨x1193, _ | ⟨xp6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hfa)
  obtain ⟨⟨_, h3_1, _, h3_e⟩, ⟨_, h5_1, _, h5_e⟩, ⟨_, h7_1, _, h7_e⟩,
    ⟨_, h11_1, _, h11_e⟩, ⟨_, h1193_1, he5⟩, ⟨_, hp6_1, he6⟩⟩ := hfa
  rcases ys with _ | ⟨y7, _ | ⟨y8, _ | ⟨_, _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.foldr_cons, List.foldr_nil] at hfold
    obtain ⟨hp7_lo, _, hp7P, hp7_odd, he7, hp8_lo, _, hp8P, hp8_odd, he8, _⟩ := hfold
    have hn_eq : n = 1155 * 1193 ^ x1193.2 * p6 ^ xp6.2 * y7.1 ^ y7.2 * y8.1 ^ y8.2 := by
      simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one,
        ← h3_1, ← h3_e, ← h5_1, ← h5_e, ← h7_1, ← h7_e, ← h11_1, ← h11_e, ← h1193_1, ← hp6_1]
      ring
    exact solve_p6 hp6 hp7P hp7_odd hp7_lo hp8P hp8_odd hp8_lo
      he5 he6 he7 he8 hn_eq hn_lt hn_weird
  · simp at hlen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1.H2 :=
  ⟨closes_p6 (Or.inl rfl), closes_p6 (Or.inr rfl)⟩
