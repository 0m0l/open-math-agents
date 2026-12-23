import OMAReductions.R_oeis_a158361_R2
import Mathlib

/-!
# A158361, the divisor-sum bound (step `oeis-a158361.R2.H1`)

For `1 ≤ k ≤ K`, `4k² - 1 = (2k - 1)(2k + 1)`, so `τ(4k² - 1) ≤ τ(2k - 1) τ(2k + 1)`.
Every `n ≤ 2K + 1` has `τ(n) ≤ 2 #{a ≤ m : a ∣ n}` with `m = ⌊√(2K + 1)⌋` (pair `d` with `n / d`).
Hence the sum is at most `4 Σ_{a, b ≤ m} #{k ≤ K : a ∣ 2k - 1, b ∣ 2k + 1}`. For such `a, b`
both are odd and coprime (a common factor divides 2), and all admissible `k` are congruent
modulo `ab`, so each count is at most `K / (ab) + 1`. Summing gives `4 (K H_m² + m²)`.
-/

namespace OMA.P_oeis_a158361_R2_H1

open Finset

lemma card_divisors_le (n m : ℕ) (hm : n.sqrt ≤ m) :
    n.divisors.card ≤ 2 * ((Icc 1 m).filter (· ∣ n)).card := by
  set A := (Icc 1 m).filter (· ∣ n) with hA
  have hsub : n.divisors ⊆ A ∪ A.image (fun e => n / e) := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rcases le_or_gt d n.sqrt with h | h
    · exact mem_union_left _ (by rw [hA, mem_filter, mem_Icc]; exact ⟨⟨hd0, h.trans hm⟩, hdn⟩)
    · apply mem_union_right
      obtain ⟨e, he⟩ := hdn
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · rw [h0, mul_zero] at he; exact absurd he hn0
        · exact h0
      have hesq : e ≤ n.sqrt := by
        by_contra hc
        push Not at hc
        have h1 := Nat.lt_succ_sqrt n
        have h2 : n.sqrt.succ * n.sqrt.succ ≤ d * e := Nat.mul_le_mul h hc
        rw [← he] at h2
        exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl n)
      refine mem_image.mpr ⟨e, ?_, ?_⟩
      · rw [hA, mem_filter, mem_Icc]
        exact ⟨⟨he0, hesq.trans hm⟩, ⟨d, by rw [he, mul_comm]⟩⟩
      · show n / e = d
        rw [he, Nat.mul_div_cancel _ he0]
  calc n.divisors.card ≤ (A ∪ A.image (fun e => n / e)).card := card_le_card hsub
    _ ≤ A.card + (A.image (fun e => n / e)).card := card_union_le _ _
    _ ≤ A.card + A.card := Nat.add_le_add_left card_image_le _
    _ = 2 * A.card := by ring

lemma count_le (K a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (((Icc 1 K).filter (fun k => a ∣ 2 * k - 1 ∧ b ∣ 2 * k + 1)).card : ℝ) ≤
      (K : ℝ) / ((a : ℝ) * b) + 1 := by
  set T := (Icc 1 K).filter (fun k => a ∣ 2 * k - 1 ∧ b ∣ 2 * k + 1) with hT
  have hcong : ∀ k ∈ T, ∀ k' ∈ T, k ≡ k' [MOD a * b] := by
    intro k hk k' hk'
    rw [hT, mem_filter, mem_Icc] at hk hk'
    obtain ⟨⟨hk1, -⟩, hak, hbk⟩ := hk
    obtain ⟨⟨hk1', -⟩, hak', hbk'⟩ := hk'
    have hodd : Odd a := Odd.of_dvd_nat (by rw [Nat.odd_iff]; omega) hak
    have hcop2a : Nat.Coprime 2 a := Nat.coprime_two_left.mpr hodd
    have hcop2b : Nat.Coprime 2 b :=
      Nat.coprime_two_left.mpr (Odd.of_dvd_nat (by rw [Nat.odd_iff]; omega) hbk)
    have hab : Nat.Coprime a b := by
      have h1 : Nat.gcd a b ∣ 2 * k - 1 := (Nat.gcd_dvd_left a b).trans hak
      have h2 : Nat.gcd a b ∣ 2 * k + 1 := (Nat.gcd_dvd_right a b).trans hbk
      have h3 : Nat.gcd a b ∣ 2 := by
        refine (Nat.dvd_add_right h1).mp ?_
        rwa [show 2 * k - 1 + 2 = 2 * k + 1 by omega]
      have hgo : Odd (Nat.gcd a b) := Odd.of_dvd_nat hodd (Nat.gcd_dvd_left a b)
      rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h | h
      · exact h
      · rw [h] at hgo; exact absurd hgo (by decide)
    have ma : k ≡ k' [MOD a] := by
      have e1 : 2 * k - 1 ≡ 2 * k' - 1 [MOD a] :=
        (Nat.modEq_zero_iff_dvd.mpr hak).trans (Nat.modEq_zero_iff_dvd.mpr hak').symm
      have e2 : 2 * k ≡ 2 * k' [MOD a] := by
        have := e1.add_right 1
        rwa [show 2 * k - 1 + 1 = 2 * k by omega, show 2 * k' - 1 + 1 = 2 * k' by omega] at this
      exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hcop2a) e2
    have mb : k ≡ k' [MOD b] := by
      have e1 : 2 * k + 1 ≡ 2 * k' + 1 [MOD b] :=
        (Nat.modEq_zero_iff_dvd.mpr hbk).trans (Nat.modEq_zero_iff_dvd.mpr hbk').symm
      exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hcop2b)
        (Nat.ModEq.add_right_cancel' 1 e1)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨ma, mb⟩
  have hc : 0 < a * b := Nat.mul_pos ha hb
  have hcard : T.card ≤ (range (K / (a * b) + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun k => k / (a * b))
    · intro k hk
      have hk' : k ∈ T := by simpa using hk
      rw [hT, mem_filter, mem_Icc] at hk'
      have : k / (a * b) < K / (a * b) + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hk'.1.2)
      simpa using this
    · intro k hk k' hk' heq
      have h := hcong k (by simpa using hk) k' (by simpa using hk')
      simp only at heq
      unfold Nat.ModEq at h
      calc k = a * b * (k / (a * b)) + k % (a * b) := (Nat.div_add_mod k _).symm
        _ = a * b * (k' / (a * b)) + k' % (a * b) := by rw [heq, h]
        _ = k' := Nat.div_add_mod k' _
  rw [card_range] at hcard
  calc (T.card : ℝ) ≤ ((K / (a * b) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((K / (a * b) : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (K : ℝ) / ((a : ℝ) * b) + 1 := by
        have := Nat.cast_div_le (α := ℝ) (m := K) (n := a * b)
        push_cast at this
        linarith

lemma fac (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 - 1 = (2 * k - 1) * (2 * k + 1) := by
  have h1 : 1 ≤ 4 * k ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 * k := by omega
  zify [h1, h2]
  ring

lemma per_k (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (4 * k ^ 2 - 1).divisors.card ≤
      4 * ((Icc 1 (2 * K + 1).sqrt ×ˢ Icc 1 (2 * K + 1).sqrt).filter
        (fun ab : ℕ × ℕ => ab.1 ∣ 2 * k - 1 ∧ ab.2 ∣ 2 * k + 1)).card := by
  set m := (2 * K + 1).sqrt with hm
  have hA := card_divisors_le (2 * k - 1) m (Nat.sqrt_le_sqrt (by omega))
  have hB := card_divisors_le (2 * k + 1) m (Nat.sqrt_le_sqrt (by omega))
  have hmul : (4 * k ^ 2 - 1).divisors.card ≤
      (2 * k - 1).divisors.card * (2 * k + 1).divisors.card := by
    rw [fac k hk1, Nat.divisors_mul]
    exact Finset.card_mul_le
  rw [Finset.filter_product (p := fun a => a ∣ 2 * k - 1) (q := fun b => b ∣ 2 * k + 1),
    card_product]
  calc (4 * k ^ 2 - 1).divisors.card
      ≤ (2 * k - 1).divisors.card * (2 * k + 1).divisors.card := hmul
    _ ≤ (2 * ((Icc 1 m).filter (· ∣ 2 * k - 1)).card) *
        (2 * ((Icc 1 m).filter (· ∣ 2 * k + 1)).card) := Nat.mul_le_mul hA hB
    _ = 4 * (((Icc 1 m).filter (· ∣ 2 * k - 1)).card *
        ((Icc 1 m).filter (· ∣ 2 * k + 1)).card) := by ring

lemma swap_sum (K m : ℕ) :
    ∑ k ∈ Icc 1 K, ((Icc 1 m ×ˢ Icc 1 m).filter
        (fun ab : ℕ × ℕ => ab.1 ∣ 2 * k - 1 ∧ ab.2 ∣ 2 * k + 1)).card =
      ∑ ab ∈ Icc 1 m ×ˢ Icc 1 m,
        ((Icc 1 K).filter (fun k => ab.1 ∣ 2 * k - 1 ∧ ab.2 ∣ 2 * k + 1)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma step1 (K m : ℕ) (hm : m = (2 * K + 1).sqrt) :
    ∑ k ∈ Icc 1 K, (4 * k ^ 2 - 1).divisors.card ≤
      4 * ∑ ab ∈ Icc 1 m ×ˢ Icc 1 m,
        ((Icc 1 K).filter (fun k => ab.1 ∣ 2 * k - 1 ∧ ab.2 ∣ 2 * k + 1)).card := by
  rw [← swap_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [mem_Icc] at hk
  subst hm
  exact per_k K k hk.1 hk.2

lemma step2 (K m : ℕ) :
    ((∑ ab ∈ Icc 1 m ×ˢ Icc 1 m,
        ((Icc 1 K).filter (fun k => ab.1 ∣ 2 * k - 1 ∧ ab.2 ∣ 2 * k + 1)).card : ℕ) : ℝ) ≤
      ∑ ab ∈ Icc 1 m ×ˢ Icc 1 m, ((K : ℝ) / ((ab.1 : ℝ) * ab.2) + 1) := by
  push_cast
  apply Finset.sum_le_sum
  intro ab hab
  rw [mem_product, mem_Icc, mem_Icc] at hab
  exact count_le K ab.1 ab.2 (by omega) (by omega)

lemma step3 (K m : ℕ) :
    ∑ ab ∈ Icc 1 m ×ˢ Icc 1 m, ((K : ℝ) / ((ab.1 : ℝ) * ab.2) + 1) =
      (K : ℝ) * (∑ j ∈ Icc 1 m, (1 : ℝ) / j) ^ 2 + (m : ℝ) ^ 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, card_product, Nat.card_Icc,
    Finset.sum_product, sq, Finset.sum_mul_sum, Finset.mul_sum]
  simp only [nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · push_cast
    ring

end OMA.P_oeis_a158361_R2_H1

open Finset OMA.P_oeis_a158361_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a158361_R2.H1 := by
  intro K _
  have h1 := step1 K _ rfl
  have h2 := step2 K (2 * K + 1).sqrt
  have h3 := step3 K (2 * K + 1).sqrt
  have hcast := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at hcast h2
  rw [h3] at h2
  push_cast
  linarith
