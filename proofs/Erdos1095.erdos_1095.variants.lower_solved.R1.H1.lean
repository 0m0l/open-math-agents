import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1
import Mathlib

/-!
# Proof of `Erdos1095.erdos_1095.variants.lower_solved.R1.H1`

We prove that for all sufficiently large `k` and every `n` with `k + 1 < n < k ^ 3`,
there exists a prime `p ≤ k` dividing `n.choose k`.
-/

open Filter Finset Real Complex
open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace Erdos1095H1

/- ### Section 1: Elementary Kummer/Lucas facts and Range 1 (`k + 1 < n ≤ k + k^{11/20}`) -/

private lemma kummer_mod_le {n k p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ n.choose k) :
    k % p ≤ n % p := by
  by_contra! h
  have : Fact p.Prime := ⟨hp⟩
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
  exact hndvd (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod))

private lemma card_mul_two_or_three_Ioc (k r : ℕ) :
    r / 2 ≤ ((Finset.Ioc k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)).card := by
  have hsub : ((Finset.Ioc k (k + r)).filter (fun m => 2 ∣ m)) ⊆
      (Finset.Ioc k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m) := by
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, Or.inl hm.2⟩
  refine le_trans ?_ (Finset.card_le_card hsub)
  let f : ℕ → ℕ := fun j => 2 * (k / 2 + 1 + j)
  have hfinj : Function.Injective f := fun a b h => by dsimp [f] at h; omega
  have hmap : (Finset.range (r / 2)).image f ⊆ (Finset.Ioc k (k + r)).filter (fun m => 2 ∣ m) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, ⟨k / 2 + 1 + j, rfl⟩⟩
  calc r / 2 = (Finset.range (r / 2)).card := (Finset.card_range _).symm
    _ = ((Finset.range (r / 2)).image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ ((Finset.Ioc k (k + r)).filter (fun m => 2 ∣ m)).card := Finset.card_le_card hmap

private lemma card_mul_two_or_three_six (a : ℕ) :
    4 ≤ ((Finset.Ioc a (a + 6)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)).card := by
  have h6 : Finset.Ioc a (a + 6) = (Finset.Icc 1 6).image (fun j => a + j) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hx; exact ⟨x - a, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  have hinj : Function.Injective (fun j => a + j) := add_right_injective a
  rw [h6, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have hfeq : (Finset.Icc 1 6).filter (fun j => 2 ∣ a + j ∨ 3 ∣ a + j) =
      (Finset.Icc 1 6).filter (fun j => 2 ∣ a % 6 + j ∨ 3 ∣ a % 6 + j) :=
    Finset.filter_congr (fun j _ => by omega)
  rw [hfeq]
  have hfin : ∀ r : Fin 6,
      4 ≤ ((Finset.Icc 1 6).filter (fun j => 2 ∣ r.val + j ∨ 3 ∣ r.val + j)).card := by decide
  exact hfin ⟨a % 6, Nat.mod_lt a (by norm_num)⟩

private lemma card_mul_two_or_three_Ioc_six (k r : ℕ) :
    4 * (r / 6) ≤ ((Finset.Ioc k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)).card := by
  let S := (Finset.Ioc k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)
  let B : Finset ℕ := Finset.range (r / 6)
  have hblk : ∀ q ∈ B,
      4 ≤ ((Finset.Ioc (k + 6 * q) (k + 6 * (q + 1))).filter (fun m => 2 ∣ m ∨ 3 ∣ m)).card := by
    intro q _
    rw [show k + 6 * (q + 1) = (k + 6 * q) + 6 by omega]
    exact card_mul_two_or_three_six (k + 6 * q)
  let g : ℕ → Finset ℕ := fun q =>
    (Finset.Ioc (k + 6 * q) (k + 6 * (q + 1))).filter (fun m => 2 ∣ m ∨ 3 ∣ m)
  have hdisj : Set.PairwiseDisjoint (B : Set ℕ) g := by
    intro q1 _ q2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [g, Finset.mem_filter, Finset.mem_Ioc] at hx1 hx2
    omega
  have hsub : B.biUnion g ⊆ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨q, hq, hxq⟩
    rw [Finset.mem_range] at hq
    simp only [g, S, Finset.mem_filter, Finset.mem_Ioc] at hxq ⊢
    exact ⟨⟨by omega, by omega⟩, hxq.2⟩
  calc 4 * (r / 6) = ∑ _q ∈ B, 4 := by simp [B, mul_comm]
    _ ≤ ∑ q ∈ B, (g q).card := Finset.sum_le_sum hblk
    _ = (B.biUnion g).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma prod_Ioc_eq_choose_mul_factorial (k r : ℕ) :
    ∏ m ∈ Finset.Ioc k (k + r), m = (k + r).choose r * r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIoc : Finset.Ioc k (k + (r + 1)) = insert (k + r + 1) (Finset.Ioc k (k + r)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.prod_insert (by simp), ih]
    have hch := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ k + (r + 1) by omega)
    have hch' := Nat.choose_mul_factorial_mul_factorial (show r ≤ k + r by omega)
    have hsub1 : k + (r + 1) - (r + 1) = k := by omega
    have hsub2 : k + r - r = k := by omega
    rw [hsub1] at hch; rw [hsub2] at hch'
    have hfac : (k + (r + 1)).factorial = (k + r + 1) * (k + r).factorial := by
      rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.factorial_succ]
    have hmul : (k + r + 1) * ((k + r).choose r * r.factorial) * k.factorial =
        (k + (r + 1)).choose (r + 1) * (r + 1).factorial * k.factorial := by
      calc (k + r + 1) * ((k + r).choose r * r.factorial) * k.factorial
          = (k + r + 1) * ((k + r).choose r * r.factorial * k.factorial) := by ring
        _ = (k + r + 1) * (k + r).factorial := by rw [hch']
        _ = (k + (r + 1)).factorial := hfac.symm
        _ = (k + (r + 1)).choose (r + 1) * (r + 1).factorial * k.factorial := hch.symm
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) hmul

private lemma range1_exists_prime_dvd {k n : ℕ} (hk : 100000 ≤ k) (hkn : k + 1 < n)
    (hr_le : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) ^ (11 / 20 : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k := by
  by_contra! hno
  set r := n - k
  have hr2 : 2 ≤ r := by omega
  have hnr : n = k + r := by omega
  have hr_lt_k : r < k := by
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hpow : (k : ℝ) ^ (11 / 20 : ℝ) < (k : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < k)) (by norm_num)
    rw [Real.rpow_one] at hpow
    have : (r : ℝ) < (k : ℝ) := lt_of_le_of_lt hr_le hpow
    exact_mod_cast this
  have hchoose_eq : n.choose k = (k + r).choose r := by
    rw [hnr, ← Nat.choose_symm (show r ≤ k + r by omega), Nat.add_sub_cancel]
  have hno_r : ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ (k + r).choose r := by
    intro p hp hpk; rw [← hchoose_eq]; exact hno p hp hpk
  let S := (Finset.Ioc k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)
  have hS_smooth : ∀ m ∈ S, ∀ q : ℕ, q.Prime → q ∣ m → q ≤ k := by
    intro m hm q hq hqm
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hm
    rcases hm.2 with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht2 : 2 ≤ t := by omega
      by_contra! hqk
      have hq_not_dvd_2 : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      have hqt : q ∣ t := (hq.dvd_mul.mp (ht ▸ hqm)).resolve_left hq_not_dvd_2
      have := Nat.le_of_dvd (by omega) hqt
      omega
    · have ht2 : 2 ≤ t := by omega
      by_contra! hqk
      have hq_not_dvd_3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      have hqt : q ∣ t := (hq.dvd_mul.mp (ht ▸ hqm)).resolve_left hq_not_dvd_3
      have := Nat.le_of_dvd (by omega) hqt
      omega
  have hcop : Nat.Coprime (∏ m ∈ S, m) ((k + r).choose r) := by
    apply Nat.Coprime.prod_left
    intro m hm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let q := (m.gcd ((k + r).choose r)).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hqg : q ∣ m.gcd ((k + r).choose r) := Nat.minFac_dvd _
    exact hno_r q hq (hS_smooth m hm q hq (dvd_trans hqg (Nat.gcd_dvd_left _ _)))
      (dvd_trans hqg (Nat.gcd_dvd_right _ _))
  have hdvd_prod : (∏ m ∈ S, m) ∣ ∏ m ∈ Finset.Ioc k (k + r), m :=
    Finset.prod_dvd_prod_of_subset S (Finset.Ioc k (k + r)) id (Finset.filter_subset _ _)
  rw [prod_Ioc_eq_choose_mul_factorial] at hdvd_prod
  have hdvd_fac : (∏ m ∈ S, m) ∣ r.factorial :=
    hcop.dvd_of_dvd_mul_left hdvd_prod
  have hprod_le : ∏ m ∈ S, m ≤ r.factorial := Nat.le_of_dvd (Nat.factorial_pos r) hdvd_fac
  have hk_pow_le : k ^ S.card ≤ r ^ r := by
    calc k ^ S.card = ∏ _m ∈ S, k := by simp
      _ ≤ ∏ m ∈ S, m := Finset.prod_le_prod' (fun m hm => by
            simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hm; omega)
      _ ≤ r.factorial := hprod_le
      _ ≤ r ^ r := Nat.factorial_le_pow r
  by_cases hr40 : r ≤ 40
  · have hScard : r / 2 ≤ S.card := card_mul_two_or_three_Ioc k r
    have h1 : k ^ (r / 2) ≤ r ^ r := le_trans (Nat.pow_le_pow_right (by omega) hScard) hk_pow_le
    by_cases hr3 : r ≤ 3
    · have hScard1 : 1 ≤ r / 2 := by omega
      have h2 : k ≤ r ^ r := by
        simpa [pow_one] using le_trans (Nat.pow_le_pow_right (by omega) hScard1) h1
      have h3 : r ^ r ≤ 3 ^ 3 := by interval_cases r <;> norm_num
      omega
    · have h2r5 : 2 * r ≤ 5 * (r / 2) := by omega
      have hpow5 : (k ^ (r / 2)) ^ 5 ≤ (r ^ r) ^ 5 := Nat.pow_le_pow_left h1 5
      rw [← pow_mul, ← pow_mul] at hpow5
      have hleft : k ^ (2 * r) ≤ k ^ (r / 2 * 5) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hright : r ^ (r * 5) ≤ 40 ^ (5 * r) := by
        rw [mul_comm r 5]; exact Nat.pow_le_pow_left hr40 _
      have hcmp : (k ^ 2) ^ r ≤ (40 ^ 5) ^ r := by
        rw [← pow_mul, ← pow_mul]; exact le_trans hleft (le_trans hpow5 hright)
      have hk2 : 40 ^ 5 < k ^ 2 := by nlinarith
      have := Nat.pow_lt_pow_left hk2 (show r ≠ 0 by omega)
      omega
  · have hr41 : 41 ≤ r := by omega
    have hScard : 4 * (r / 6) ≤ S.card := card_mul_two_or_three_Ioc_six k r
    have h7 : 7 * r ≤ 12 * S.card := by omega
    have hk_r : (k : ℝ) ^ (S.card : ℝ) ≤ (r : ℝ) ^ (r : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]; exact_mod_cast hk_pow_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hlog : (S.card : ℝ) * Real.log k ≤ (r : ℝ) * Real.log r := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hk_pos _) hk_r
      rwa [Real.log_rpow hk_pos, Real.log_rpow hr_pos] at h1
    have hlog_r : Real.log r ≤ (11 / 20 : ℝ) * Real.log k := by
      have h1 := Real.log_le_log hr_pos hr_le
      rwa [Real.log_rpow hk_pos] at h1
    have hlog_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have h7r : (7 : ℝ) * (r : ℝ) ≤ 12 * (S.card : ℝ) := by exact_mod_cast h7
    nlinarith

/- ### Section 2: Chebyshev 1852 bounds (`0.921 x ≤ θ(x) ≤ 1.106 x`) and Divisor Bound -/

private noncomputable def Tfun (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, Real.log n
private noncomputable def psi (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, Λ n
private noncomputable def theta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p

private lemma Tfun_lower (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N + 1 ≤ Tfun N := by
  induction N, hN using Nat.le_induction with
  | base => simp [Tfun]
  | succ n hn ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    unfold Tfun at ih ⊢
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have heq : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog_le
    have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_le hn_pos.le
      rwa [mul_one_div_cancel hn_pos.ne'] at this
    push_cast at hmul ⊢
    linarith

private lemma Tfun_upper (N : ℕ) (hN : 1 ≤ N) :
    Tfun N ≤ (N : ℝ) * Real.log N - N + 2 + Real.log N := by
  have hharm : ∀ m : ℕ, 1 ≤ m →
      Tfun m ≤ (m : ℝ) * Real.log m - m + 1 + ∑ j ∈ Finset.Icc 2 m, (1 / (j : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [Tfun]
    | succ n hn ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      unfold Tfun at ih ⊢
      rw [hIcc, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_le : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ -(1 / ((n + 1 : ℕ) : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        have heq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hn1_pos.ne']; ring
        linarith
      rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog_le
      have hlog_ge : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        linarith
      have hmul : (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ≤
          (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge hn_pos.le
      have hfrac : (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      rw [hfrac] at hmul
      push_cast at hmul ⊢
      linarith
  have hsum_le : ∑ j ∈ Finset.Icc 2 N, (1 / (j : ℝ)) ≤ Real.log N + 1 := by
    have hstep : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Icc 2 m, (1 / (j : ℝ)) ≤ Real.log m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have hIcc2 : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc2, Finset.sum_insert (by simp)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlog_le : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ -(1 / ((n + 1 : ℕ) : ℝ)) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
          have heq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hn1_pos.ne']; ring
          linarith
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog_le
        linarith
    linarith [hstep N hN]
  linarith [hharm N hN]

private lemma Tfun_eq_sum_psi (N : ℕ) :
    Tfun N = ∑ m ∈ Finset.Icc 1 N, psi (N / m) := by
  unfold Tfun psi
  have hlog : ∀ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [Finset.sum_congr rfl hlog]
  have h1 : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, Λ d =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then Λ d else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    constructor
    · rintro ⟨hdn, hn0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), le_trans (Nat.le_of_dvd (by omega) hdn) hn.2⟩, hdn⟩
    · rintro ⟨⟨_, _⟩, hdn⟩; exact ⟨hdn, by omega⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then Λ d else 0) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), Λ d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const]
    congr 1
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hbij : ((Finset.Icc 1 N).filter (fun n => d ∣ n)) =
        (Finset.Icc 1 (N / d)).image (fun m => d * m) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, m, rfl⟩
        exact ⟨m, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hmN⟩,
          ⟨m, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd_pos h)]
  rw [h2]
  have h3 : ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), Λ d =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, if d * m ≤ N then Λ d else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro ⟨hm1, hmN⟩
      have hdm : d * m ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hmN
      exact ⟨⟨hm1, le_trans (Nat.le_mul_of_pos_left m hd_pos) hdm⟩, hdm⟩
    · intro ⟨⟨hm1, _⟩, hdm⟩
      exact ⟨hm1, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩
  rw [h3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨⟨hd1, _⟩, hdm⟩
    exact ⟨hd1, (Nat.le_div_iff_mul_le hm_pos).mpr hdm⟩
  · intro ⟨hd1, hdN⟩
    have hdm : d * m ≤ N := (Nat.le_div_iff_mul_le hm_pos).mp hdN
    exact ⟨⟨hd1, le_trans (Nat.le_mul_of_pos_right d hm_pos) hdm⟩, hdm⟩

private lemma psi_mono : Monotone psi := by
  intro a b hab
  unfold psi
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private def chebCoeff (m : ℕ) : ℤ :=
  (1 : ℤ) - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

private def chebPrefix (M : ℕ) : ℤ := ∑ m ∈ Finset.Icc 1 M, chebCoeff m

private lemma chebCoeff_period (m : ℕ) : chebCoeff (m + 30) = chebCoeff m := by
  unfold chebCoeff
  have h2 : 2 ∣ m + 30 ↔ 2 ∣ m := by omega
  have h3 : 3 ∣ m + 30 ↔ 3 ∣ m := by omega
  have h5 : 5 ∣ m + 30 ↔ 5 ∣ m := by omega
  have h30 : 30 ∣ m + 30 ↔ 30 ∣ m := by omega
  simp [h2, h3, h5, h30]

private lemma chebPrefix_period (M : ℕ) : chebPrefix (M + 30) = chebPrefix M := by
  have hsum30 : ∑ j ∈ Finset.Icc 1 30, chebCoeff j = 0 := by decide
  have hsplit : Finset.Icc 1 (M + 30) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (M + 30) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (M + 30)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  unfold chebPrefix
  rw [hsplit, Finset.sum_union hdisj]
  suffices h0 : ∑ m ∈ Finset.Icc (M + 1) (M + 30), chebCoeff m = 0 by omega
  have hshift : ∀ k : ℕ, ∑ m ∈ Finset.Icc (k + 1) (k + 30), chebCoeff m =
      ∑ j ∈ Finset.Icc 1 30, chebCoeff j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Finset.Icc (k + 2) (k + 31) = insert (k + 31) (Finset.Icc (k + 2) (k + 30)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc (k + 1) (k + 30) = insert (k + 1) (Finset.Icc (k + 2) (k + 30)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 30 = k + 31 by omega, h1,
        Finset.sum_insert (by simp)]
      rw [h2, Finset.sum_insert (by simp)] at ih
      have hp : chebCoeff (k + 31) = chebCoeff (k + 1) := by
        simpa [show k + 1 + 30 = k + 31 by omega] using chebCoeff_period (k + 1)
      omega
  rw [hshift M, hsum30]

private lemma chebPrefix_bounds (M : ℕ) : 0 ≤ chebPrefix M ∧ chebPrefix M ≤ 1 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM : M < 30
    · have : ∀ m : Fin 30, 0 ≤ chebPrefix m.val ∧ chebPrefix m.val ≤ 1 := by decide
      exact this ⟨M, hM⟩
    · have hsub : M = (M - 30) + 30 := by omega
      rw [hsub, chebPrefix_period]
      exact ih (M - 30) (by omega)

private lemma chebPrefix_small :
    chebPrefix 1 = 1 ∧ chebPrefix 2 = 1 ∧ chebPrefix 3 = 1 ∧ chebPrefix 4 = 1 ∧
    chebPrefix 5 = 1 ∧ chebPrefix 6 = 0 := by decide

private lemma chebU_eq_sum (N : ℕ) :
    Tfun N - Tfun (N / 2) - Tfun (N / 3) - Tfun (N / 5) + Tfun (N / 30) =
      ∑ m ∈ Finset.Icc 1 N, (chebCoeff m : ℝ) * psi (N / m) := by
  have hdiv : ∀ d : ℕ, 1 ≤ d →
      Tfun (N / d) = ∑ m ∈ Finset.Icc 1 N, (if d ∣ m then (1 : ℝ) else 0) * psi (N / m) := by
    intro d hd
    rw [Tfun_eq_sum_psi]
    have hbij : (Finset.Icc 1 N).filter (fun m => d ∣ m) =
        (Finset.Icc 1 (N / d)).image (fun q => d * q) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, q, rfl⟩
        exact ⟨q, ⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqN⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hqN⟩,
          ⟨q, rfl⟩⟩
    have hsum : ∑ m ∈ Finset.Icc 1 N, (if d ∣ m then (1 : ℝ) else 0) * psi (N / m) =
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => d ∣ m), psi (N / m) := by
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    rw [hsum, hbij, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.div_div_eq_div_mul]
  rw [Tfun_eq_sum_psi N, hdiv 2 (by norm_num), hdiv 3 (by norm_num),
    hdiv 5 (by norm_num), hdiv 30 (by norm_num)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold chebCoeff
  split_ifs <;> push_cast <;> ring

private lemma chebU_bounds_psi (N : ℕ) (hN : 6 ≤ N) :
    psi N - psi (N / 6) ≤
      Tfun N - Tfun (N / 2) - Tfun (N / 3) - Tfun (N / 5) + Tfun (N / 30) ∧
    Tfun N - Tfun (N / 2) - Tfun (N / 3) - Tfun (N / 5) + Tfun (N / 30) ≤ psi N := by
  rw [chebU_eq_sum]
  have habel : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.Icc 1 M, (chebCoeff m : ℝ) * psi (N / m) =
        (chebPrefix M : ℝ) * psi (N / M) +
          ∑ m ∈ Finset.Icc 1 (M - 1), (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp [chebPrefix]
    | succ m hm ih =>
      have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hpref : chebPrefix (m + 1) = chebPrefix m + chebCoeff (m + 1) := by
        unfold chebPrefix; rw [hIcc1, Finset.sum_insert (by simp)]; ring
      rw [hIcc1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel, hIcc2,
        Finset.sum_insert (by simp; omega), hpref]
      push_cast; ring
  rw [habel N (by omega)]
  have hdiff_nn : ∀ m ∈ Finset.Icc 1 (N - 1), 0 ≤ psi (N / m) - psi (N / (m + 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hle : N / (m + 1) ≤ N / m := Nat.div_le_div_left (by omega) (by omega)
    linarith [psi_mono hle]
  have hpsi_nn : ∀ x, 0 ≤ psi x := fun x =>
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hS_lo : ∀ m, (0 : ℝ) ≤ (chebPrefix m : ℝ) := fun m => by exact_mod_cast (chebPrefix_bounds m).1
  have hS_hi : ∀ m, (chebPrefix m : ℝ) ≤ 1 := fun m => by exact_mod_cast (chebPrefix_bounds m).2
  constructor
  · have hsub5 : Finset.Icc 1 5 ⊆ Finset.Icc 1 (N - 1) := Finset.Icc_subset_Icc_right (by omega)
    have hge5 : ∑ m ∈ Finset.Icc 1 5, (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) ≤
        ∑ m ∈ Finset.Icc 1 (N - 1), (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub5 (fun m hm _ => mul_nonneg (hS_lo m) (hdiff_nn m hm))
    have h5eq : ∑ m ∈ Finset.Icc 1 5, (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) =
        psi N - psi (N / 6) := by
      have hIcc5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
      rw [hIcc5]
      simp [chebPrefix_small.1, chebPrefix_small.2.1, chebPrefix_small.2.2.1,
        chebPrefix_small.2.2.2.1, chebPrefix_small.2.2.2.2.1]
    have h0 : 0 ≤ (chebPrefix N : ℝ) * psi (N / N) := mul_nonneg (hS_lo N) (hpsi_nn _)
    linarith
  · have hle : (chebPrefix N : ℝ) * psi (N / N) +
        ∑ m ∈ Finset.Icc 1 (N - 1), (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) ≤
        1 * psi (N / N) + ∑ m ∈ Finset.Icc 1 (N - 1), 1 * (psi (N / m) - psi (N / (m + 1))) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (hS_hi N) (hpsi_nn _))
        (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hS_hi m) (hdiff_nn m hm))
    have htel : ∀ M : ℕ, 1 ≤ M →
        psi (N / M) + ∑ m ∈ Finset.Icc 1 (M - 1), (psi (N / m) - psi (N / (m + 1))) = psi N := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hIcc2, Finset.sum_insert (by simp; omega)]
        linarith
    have := htel N (by omega)
    simp only [one_mul] at hle
    linarith

private lemma log_three_div_two_bounds :
    (40546 / 100000 : ℝ) < Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) < (40547 / 100000 : ℝ) := by
  have h1 := Real.exp_bound (x := (40546 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  have h2 := Real.exp_bound (x := (40547 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1 h2
  rw [abs_le] at h1 h2
  have he1 : Real.exp (40546 / 100000 : ℝ) < (3 / 2 : ℝ) := by norm_num at h1; linarith
  have he2 : (3 / 2 : ℝ) < Real.exp (40547 / 100000 : ℝ) := by norm_num at h2; linarith
  constructor
  · have := Real.log_lt_log (Real.exp_pos _) he1; rwa [Real.log_exp] at this
  · have := Real.log_lt_log (by norm_num) he2; rwa [Real.log_exp] at this

private lemma log_five_div_four_bounds :
    (22314 / 100000 : ℝ) < Real.log (5 / 4 : ℝ) ∧ Real.log (5 / 4 : ℝ) < (22315 / 100000 : ℝ) := by
  have h1 := Real.exp_bound (x := (22314 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  have h2 := Real.exp_bound (x := (22315 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1 h2
  rw [abs_le] at h1 h2
  have he1 : Real.exp (22314 / 100000 : ℝ) < (5 / 4 : ℝ) := by norm_num at h1; linarith
  have he2 : (5 / 4 : ℝ) < Real.exp (22315 / 100000 : ℝ) := by norm_num at h2; linarith
  constructor
  · have := Real.log_lt_log (Real.exp_pos _) he1; rwa [Real.log_exp] at this
  · have := Real.log_lt_log (by norm_num) he2; rwa [Real.log_exp] at this

private lemma chebA_bounds :
    let A : ℝ := Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30
    (9212 / 10000 : ℝ) ≤ A ∧ A ≤ (9214 / 10000 : ℝ) := by
  have h2lo : (69314 / 100000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h2hi : Real.log 2 < (69315 / 100000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have h3eq : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h5eq : Real.log (5 : ℝ) = 2 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [← h4, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h30eq : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h32 := log_three_div_two_bounds
  have h54 := log_five_div_four_bounds
  dsimp only
  rw [h30eq, h3eq, h5eq]
  constructor <;> linarith

private lemma Tfun_div_approx (N d : ℕ) (hd : 1 ≤ d) (hNd : d ≤ N) :
    |(Tfun (N / d) - ((N : ℝ) / d * Real.log (N / d) - (N : ℝ) / d))| ≤
      2 * Real.log N + 4 := by
  have hq : 1 ≤ N / d := Nat.div_pos hNd (by omega)
  have hlo := Tfun_lower (N / d) hq
  have hhi := Tfun_upper (N / d) hq
  have hq_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have hq_ge : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have : N < (N / d + 1) * d := by
      have := Nat.lt_mul_div_succ N (show 0 < d by omega); linarith
    exact_mod_cast this.le
  have hq_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hq
  have hNd_pos : (0 : ℝ) < (N : ℝ) / d := div_pos (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hd)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_q_le : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / d) :=
    Real.log_le_log hq_pos hq_le
  have hlog_Nd_le : Real.log ((N : ℝ) / d) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hNd_pos (div_le_self hN_pos.le (by exact_mod_cast hd))
  have hlog_q_nn : 0 ≤ Real.log ((N / d : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have hlog_diff : Real.log ((N : ℝ) / d) - Real.log ((N / d : ℕ) : ℝ) ≤ 1 / ((N / d : ℕ) : ℝ) := by
    rw [← Real.log_div hNd_pos.ne' hq_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hNd_pos hq_pos)
    have h2 : ((N : ℝ) / d) / ((N / d : ℕ) : ℝ) - 1 ≤ 1 / ((N / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hq_pos, add_mul, one_mul, div_mul_cancel₀ _ hq_pos.ne']
      linarith
    linarith
  have hmul_diff : ((N / d : ℕ) : ℝ) * (Real.log ((N : ℝ) / d) - Real.log ((N / d : ℕ) : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlog_diff hq_pos.le
    rwa [mul_one_div_cancel hq_pos.ne'] at this
  have h1 : ((N / d : ℕ) : ℝ) * Real.log ((N / d : ℕ) : ℝ) ≤
      (N : ℝ) / d * Real.log ((N : ℝ) / d) :=
    mul_le_mul hq_le hlog_q_le hlog_q_nn hNd_pos.le
  have h2 : (N : ℝ) / d * Real.log ((N : ℝ) / d) - ((N / d : ℕ) : ℝ) * Real.log ((N / d : ℕ) : ℝ) ≤
      Real.log N + 1 := by
    have hsplit : (N : ℝ) / d * Real.log ((N : ℝ) / d) - ((N / d : ℕ) : ℝ) * Real.log ((N / d : ℕ) : ℝ) =
        ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) * Real.log ((N : ℝ) / d) +
        ((N / d : ℕ) : ℝ) * (Real.log ((N : ℝ) / d) - Real.log ((N / d : ℕ) : ℝ)) := by ring
    rw [hsplit]
    have ha : ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) * Real.log ((N : ℝ) / d) ≤ 1 * Real.log N :=
      mul_le_mul (by linarith) hlog_Nd_le (by linarith) (by norm_num)
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma chebU_asymp (N : ℕ) (hN : 30 ≤ N) :
    let U := Tfun N - Tfun (N / 2) - Tfun (N / 3) - Tfun (N / 5) + Tfun (N / 30)
    (9212 / 10000 : ℝ) * N - (10 * Real.log N + 20) ≤ U ∧
    U ≤ (9214 / 10000 : ℝ) * N + (10 * Real.log N + 20) := by
  have h1 := Tfun_div_approx N 1 (by norm_num) (by omega)
  have h2 := Tfun_div_approx N 2 (by norm_num) (by omega)
  have h3 := Tfun_div_approx N 3 (by norm_num) (by omega)
  have h5 := Tfun_div_approx N 5 (by norm_num) (by omega)
  have h30 := Tfun_div_approx N 30 (by norm_num) (by omega)
  simp only [Nat.cast_one, Nat.cast_ofNat, div_one, Nat.div_one] at h1 h2 h3 h5 h30
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmain :
      ((N : ℝ) * Real.log N - N) -
      ((N : ℝ) / 2 * Real.log ((N : ℝ) / 2) - (N : ℝ) / 2) -
      ((N : ℝ) / 3 * Real.log ((N : ℝ) / 3) - (N : ℝ) / 3) -
      ((N : ℝ) / 5 * Real.log ((N : ℝ) / 5) - (N : ℝ) / 5) +
      ((N : ℝ) / 30 * Real.log ((N : ℝ) / 30) - (N : ℝ) / 30) =
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * N := by
    rw [Real.log_div hN_pos.ne' (by norm_num), Real.log_div hN_pos.ne' (by norm_num),
      Real.log_div hN_pos.ne' (by norm_num), Real.log_div hN_pos.ne' (by norm_num)]
    ring
  rw [abs_le] at h1 h2 h3 h5 h30
  have hA := chebA_bounds
  dsimp only at hA ⊢
  have hAlo : (9212 / 10000 : ℝ) * N ≤
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * N :=
    mul_le_mul_of_nonneg_right hA.1 hN_pos.le
  have hAhi : (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * N ≤
      (9214 / 10000 : ℝ) * N :=
    mul_le_mul_of_nonneg_right hA.2 hN_pos.le
  constructor <;> linarith

private lemma psi_upper_all (N : ℕ) :
    psi N ≤ (110568 / 100000 : ℝ) * N + 20 * (Real.log (N + 2)) ^ 2 + 100 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN30 : N < 30
    · have hpsi_le : psi N ≤ (N : ℝ) * Real.log (N + 2) := by
        unfold psi
        calc ∑ n ∈ Finset.Icc 1 N, Λ n
            ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log (N + 2) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn' := Finset.mem_Icc.mp hn
              calc Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
                _ ≤ Real.log (N + 2) := Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast (by omega : n ≤ N + 2))
          _ = (N : ℝ) * Real.log (N + 2) := by simp
      have hlog32 : Real.log ((N : ℝ) + 2) ≤ 4 := by
        have h1 : (N : ℝ) + 2 ≤ Real.exp 4 := by
          have := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 5
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
          norm_num at this
          have hN' : (N : ℝ) ≤ 29 := by exact_mod_cast (by omega : N ≤ 29)
          linarith
        have := Real.log_le_log (by positivity) h1
        rwa [Real.log_exp] at this
      have hN' : (N : ℝ) ≤ 29 := by exact_mod_cast (by omega : N ≤ 29)
      have h1 : (N : ℝ) * Real.log (N + 2) ≤ 29 * 4 := by
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) + 2 by linarith)]
      have hsq : 0 ≤ (Real.log ((N : ℝ) + 2)) ^ 2 := sq_nonneg _
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      -- Note: 29 * 4 = 116; when N >= 16, 1.10568 * N + 100 >= 117.6; when N < 16, 16 * 4 = 64 <= 100!
      by_cases hN16 : N < 16
      · have : (N : ℝ) * Real.log (N + 2) ≤ 15 * 4 := by
          have : (N : ℝ) ≤ 15 := by exact_mod_cast (by omega : N ≤ 15)
          nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) + 2 by linarith)]
        linarith
      · have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 16 ≤ N)
        linarith
    · have hN30 : 30 ≤ N := by omega
      have hU := (chebU_bounds_psi N (by omega)).1
      have hU_hi := (chebU_asymp N hN30).2
      have hih := ih (N / 6) (Nat.div_lt_self (by omega) (by norm_num))
      have hdiv_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := Nat.cast_div_le
      have hlog_step : Real.log (((N / 6 : ℕ) : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) - 1 := by
        have hpos1 : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) + 2 := by positivity
        have hpos2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have hratio : (((N / 6 : ℕ) : ℝ) + 2) * Real.exp 1 ≤ (N : ℝ) + 2 := by
          have he : Real.exp 1 ≤ 3 := by
            have := Real.exp_one_lt_d9; linarith
          have hN30' : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN30
          nlinarith
        have hlg := Real.log_le_log (mul_pos hpos1 (Real.exp_pos 1)) hratio
        rw [Real.log_mul hpos1.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlg
        linarith
      have hlog_ge2 : (2 : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
        have he2 : Real.exp 2 ≤ (N : ℝ) + 2 := by
          have h1 := Real.exp_one_lt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          have hN30' : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN30
          nlinarith [Real.exp_pos 1]
        have := Real.log_le_log (Real.exp_pos 2) he2
        rwa [Real.log_exp] at this
      have hsq_diff : (Real.log (((N / 6 : ℕ) : ℝ) + 2)) ^ 2 ≤
          (Real.log ((N : ℝ) + 2)) ^ 2 - 2 * Real.log ((N : ℝ) + 2) + 1 := by
        have hnn : 0 ≤ Real.log (((N / 6 : ℕ) : ℝ) + 2) := Real.log_nonneg (by linarith)
        nlinarith
      have hlogN_le : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by linarith)
      linarith

private lemma psi_sub_theta_le (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ psi N - theta N ∧ psi N - theta N ≤ 2 * Real.sqrt N * (Real.log N + 1) ^ 2 := by
  unfold psi theta
  have htheta_eq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Λ p :=
    Finset.sum_congr rfl fun p hp =>
      (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  rw [htheta_eq]
  have hdiff : ∑ n ∈ Finset.Icc 1 N, Λ n - ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Λ p =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime (fun n => Λ n)
    linarith
  rw [hdiff]
  refine ⟨Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
  let S := (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hS_eq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n = ∑ n ∈ S, Λ n := by
    symm
    refine Finset.sum_subset (fun n hn => by
      simp only [S, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) ?_
    intro n hn hnS
    simp only [S, Finset.mem_filter] at hn hnS
    have hnp : ¬ IsPrimePow n := fun hpp => hnS ⟨hn.1, hn.2, hpp⟩
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  rw [hS_eq]
  let Pset := (Finset.Icc 1 (Nat.sqrt N)).filter Nat.Prime
  let Kset := Finset.Icc 2 (Nat.log 2 N)
  have hS_sub : S ⊆ (Pset ×ˢ Kset).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hnotp, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hnotp; exact hnotp hp
    have hp_sq : p ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right hp.pos hk2) hnN
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
    have hk_le : k ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_left hp.two_le k) hnN)
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩, hp⟩,
       Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
  have hcard_S : (S.card : ℝ) ≤ Real.sqrt N * (Nat.log 2 N : ℝ) := by
    have h1 : S.card ≤ (Pset ×ˢ Kset).card := le_trans (Finset.card_le_card hS_sub) Finset.card_image_le
    have h2 : Pset.card ≤ Nat.sqrt N := by
      calc Pset.card ≤ (Finset.Icc 1 (Nat.sqrt N)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Nat.sqrt N := by simp
    have h3 : Kset.card ≤ Nat.log 2 N := by simp [Kset]
    have h4 : S.card ≤ Nat.sqrt N * Nat.log 2 N := by
      rw [Finset.card_product] at h1; exact le_trans h1 (Nat.mul_le_mul h2 h3)
    have hsq_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le N
    calc (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast h4
      _ ≤ Real.sqrt N * (Nat.log 2 N : ℝ) := mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _)
  have hlog2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlg := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at hlg
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc ∑ n ∈ S, Λ n
      ≤ ∑ _n ∈ S, Real.log N := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := (Finset.mem_filter.mp hn).1
        have hn'' := Finset.mem_Icc.mp hn'
        exact le_trans ArithmeticFunction.vonMangoldt_le_log
          (Real.log_le_log (by exact_mod_cast hn''.1) (by exact_mod_cast hn''.2))
    _ = (S.card : ℝ) * Real.log N := by simp
    _ ≤ (Real.sqrt N * (2 * Real.log N)) * Real.log N := by
        have h1 : (S.card : ℝ) ≤ Real.sqrt N * (2 * Real.log N) :=
          le_trans hcard_S (mul_le_mul_of_nonneg_left hlog2 (Real.sqrt_nonneg _))
        exact mul_le_mul_of_nonneg_right h1 hlogN_nn
    _ ≤ 2 * Real.sqrt N * (Real.log N + 1) ^ 2 := by
        have hsq : Real.log (N : ℝ) ^ 2 ≤ (Real.log N + 1) ^ 2 := by nlinarith
        have hsnn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
        nlinarith

private lemma theta_eventually_bounds :
    ∀ᶠ N : ℕ in atTop, (921 / 1000 : ℝ) * N ≤ theta N ∧ theta N ≤ (1106 / 1000 : ℝ) * N := by
  have hlo1 : ∀ᶠ N : ℕ in atTop,
      10 * Real.log N + 20 + 2 * Real.sqrt N * (Real.log N + 1) ^ 2 ≤ (2 / 10000 : ℝ) * N := by
    have hlog := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 by norm_num)
    have hrp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hev := hrp.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 1000000 by norm_num))
    filter_upwards [hlog, hev, eventually_ge_atTop (100000 : ℕ)] with N hlg hlt hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    simp only [Function.comp, Real.norm_eq_abs] at hlg
    rw [abs_of_nonneg (Real.log_nonneg hN1), abs_of_pos (Real.rpow_pos_of_pos hNpos _), one_mul] at hlg
    have hlog1 : Real.log (N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith
    have hsq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hterm : 2 * Real.sqrt (N : ℝ) * (Real.log N + 1) ^ 2 ≤ 8 * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (Real.log (N : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
        nlinarith [Real.log_nonneg hN1]
      have h2 : (2 * (N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
        norm_num
      have h3 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [hsq]
      nlinarith [Real.rpow_pos_of_pos hNpos (1 / 2 : ℝ)]
    have hterm2 : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) * N := by
      calc (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ) + 1) := by norm_num
        _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hNpos _ _
        _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) * N := by rw [Real.rpow_one]
    have hlog_le_N : 10 * Real.log (N : ℝ) + 20 ≤ 30 * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith
    nlinarith
  have hhi1 : ∀ᶠ N : ℕ in atTop,
      20 * (Real.log ((N : ℝ) + 2)) ^ 2 + 100 ≤ (32 / 100000 : ℝ) * N := by
    have hlog := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).bound
      (show (0 : ℝ) < 1 by norm_num)
    have hrp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hev := hrp.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 10000000 by norm_num))
    filter_upwards [hlog, hev, eventually_ge_atTop (1000000 : ℕ)] with N hlg hlt hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    simp only [Function.comp, Real.norm_eq_abs] at hlg
    rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (N : ℝ) + 2) _), one_mul] at hlg
    have hsq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ ((N : ℝ) + 2) ^ (1 / 2 : ℝ) := by
      have h1 : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ (((N : ℝ) + 2) ^ (1 / 4 : ℝ)) ^ 2 := by
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) + 2 by linarith)]
      have h2 : (((N : ℝ) + 2) ^ (1 / 4 : ℝ)) ^ 2 = ((N : ℝ) + 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
      linarith
    have hadd : ((N : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hle : (N : ℝ) + 2 ≤ 4 * (N : ℝ) := by linarith
      calc ((N : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hle (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hNpos.le
        _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
            have : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            rw [this]
    have hsplit : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) * N := by
      calc (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by norm_num
        _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hNpos _ _
        _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * N := by rw [Real.rpow_one]
    have h100 : (100 : ℝ) ≤ 100 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith
    nlinarith
  filter_upwards [hlo1, hhi1, eventually_ge_atTop (30 : ℕ)] with N hlo hhi hN30
  have hU := chebU_bounds_psi N (by omega)
  have hUa := chebU_asymp N hN30
  have hst := psi_sub_theta_le N (by omega)
  have hup := psi_upper_all N
  dsimp only at hUa
  constructor <;> linarith

private lemma theta_dyadic_lower :
    ∀ᶠ P : ℕ in atTop, (7 / 10 : ℝ) * P ≤ theta (2 * P) - theta P := by
  have ht2 : Tendsto (fun P : ℕ => 2 * P) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b, fun P hP => by omega⟩
  filter_upwards [theta_eventually_bounds, ht2.eventually theta_eventually_bounds] with P hP h2P
  have hlo := h2P.1
  have hhi := hP.2
  push_cast at hlo
  linarith

private lemma theta_five_eighths_lower :
    ∀ᶠ k : ℕ in atTop, (2 / 100 : ℝ) * k ≤ theta (5 * k / 8) - theta (k / 2) := by
  have ht1 : Tendsto (fun k : ℕ => 5 * k / 8) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨2 * b + 8, fun k hk => by omega⟩
  have ht2 : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨2 * b + 2, fun k hk => by omega⟩
  filter_upwards [ht1.eventually theta_eventually_bounds, ht2.eventually theta_eventually_bounds,
    eventually_ge_atTop (10000 : ℕ)] with k h1 h2 hk
  have hlo := h1.1
  have hhi := h2.2
  have h58 : (5 : ℝ) * k / 8 - 1 ≤ ((5 * k / 8 : ℕ) : ℝ) := by
    have : 5 * k < 8 * (5 * k / 8 + 1) := by omega
    have : (5 : ℝ) * k < 8 * (((5 * k / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have h12 : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
  have hk' : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma divisors_card_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 ^ 1000 := ⟨2 ^ 1000, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2000 : ℝ) ^ B := ⟨(2000 : ℝ) ^ B, rfl⟩
  have hC_pos : 0 < C := by rw [hC]; exact pow_pos (by norm_num) B
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn0
  have hfact : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hn0).symm
  have hprod_cast : ((n.divisors.card : ℕ) : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [hcard, Nat.cast_prod]
  have hpow_cast : (n : ℝ) ^ (1 / 1000 : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ (1 / 1000 : ℝ) := by
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [hfact]
      push_cast; rfl
    rw [hcast, Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)]
  rw [hprod_cast, hpow_cast]
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < B then (2000 : ℝ) else 1) * ((p : ℝ) ^ (n.factorization p)) ^ (1 / 1000 : ℝ) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    set e := n.factorization p
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have he_div_nn : (0 : ℝ) ≤ (e : ℝ) / 1000 := div_nonneg (Nat.cast_nonneg e) (by norm_num)
    have hpe : ((p : ℝ) ^ e) ^ (1 / 1000 : ℝ) = (p : ℝ) ^ ((e : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring
    rw [hpe]
    split_ifs with hlt
    · have h2le : (2 : ℝ) ^ ((e : ℝ) / 1000) ≤ (p : ℝ) ^ ((e : ℝ) / 1000) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hprime.two_le) he_div_nn
      have hexp : 1 + (e : ℝ) * Real.log 2 / 1000 ≤ (2 : ℝ) ^ ((e : ℝ) / 1000) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := Real.add_one_le_exp (Real.log 2 * ((e : ℝ) / 1000))
        linarith only [this]
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
      have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      push_cast
      nlinarith only [h2le, hexp, hl2, he_nn]
    · have hge : B ≤ p := Nat.le_of_not_lt hlt
      have h2e : (2 : ℝ) ^ e ≤ (p : ℝ) ^ ((e : ℝ) / 1000) := by
        calc (2 : ℝ) ^ e = ((2 : ℝ) ^ (1000 : ℝ)) ^ ((e : ℝ) / 1000) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast]
              congr 1; ring
          _ ≤ (p : ℝ) ^ ((e : ℝ) / 1000) := by
              apply Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) _ he_div_nn
              rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact_mod_cast (hB ▸ hge)
      have he_le_2e : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt (@Nat.lt_two_pow_self e)
      have he_r : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast he_le_2e
      linarith only [h2e, he_r]
  have h1 : ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      (∏ p ∈ n.primeFactors, (if p < B then (2000 : ℝ) else 1)) *
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ (1 / 1000 : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) hterm
  have h2 : ∏ p ∈ n.primeFactors, (if p < B then (2000 : ℝ) else 1) ≤ C := by
    have hfilt : ∏ p ∈ n.primeFactors, (if p < B then (2000 : ℝ) else 1) =
        (2000 : ℝ) ^ (n.primeFactors.filter (· < B)).card := by
      rw [← Finset.prod_filter, Finset.prod_const]
    rw [hfilt, hC]
    have hcard_le : (n.primeFactors.filter (· < B)).card ≤ B := by
      have hsub : n.primeFactors.filter (· < B) ⊆ Finset.range B := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    exact pow_le_pow_right₀ (by norm_num) hcard_le
  have hprod_nn : 0 ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ (1 / 1000 : ℝ) :=
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hprod_nn)

/- ### Section 3: Van der Corput Derivative Tests (j = 1 and inductive j ≥ 2) -/

private noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, map_ofNat]

private lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma e_add_int (x : ℝ) (m : ℤ) : e (x + m) = e x := by
  rw [e_add]
  suffices h : e (m : ℝ) = 1 by rw [h, mul_one]
  unfold e
  rw [show (2 : ℂ) * Real.pi * Complex.I * (m : ℝ) = (m : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma norm_sum_e_neg (s : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ n ∈ s, e (-f n)‖ = ‖∑ n ∈ s, e (f n)‖ := by
  have h : ∑ n ∈ s, e (-f n) = starRingEnd ℂ (∑ n ∈ s, e (f n)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => e_neg (f n)
  rw [h, Complex.norm_conj]

private lemma two_mul_le_sin_pi {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have h := Real.mul_le_sin (show 0 ≤ Real.pi * x by positivity)
    (show Real.pi * x ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
  have hpi : (2 : ℝ) / Real.pi * (Real.pi * x) = 2 * x := by
    field_simp [Real.pi_pos.ne']
  linarith

private lemma one_sub_e_inv_formula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    (1 - e θ)⁻¹ = (1 / 2 : ℂ) + (Complex.I / 2) *
      ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
  set s : ℝ := Real.sin (Real.pi * θ)
  set c : ℝ := Real.cos (Real.pi * θ)
  have hsin_pos : 0 < s := lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi hθ0.le hθ1)
  have hsin_ne : (s : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
  have he_eq : e θ = (Real.cos (2 * (Real.pi * θ)) : ℂ) +
      (Real.sin (2 * (Real.pi * θ)) : ℂ) * Complex.I := by
    unfold e
    rw [show (2 : ℂ) * Real.pi * Complex.I * θ = ((2 * (Real.pi * θ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos2 : Real.cos (2 * (Real.pi * θ)) = 1 - 2 * s ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  have hsin2 : Real.sin (2 * (Real.pi * θ)) = 2 * s * c := Real.sin_two_mul _
  have hpyth : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * θ)
  have hmul : (1 - e θ) * ((1 / 2 : ℂ) + (Complex.I / 2) * ((c / s : ℝ) : ℂ)) = 1 := by
    rw [he_eq, hcos2, hsin2]
    push_cast
    field_simp [hsin_ne]
    linear_combination (2 * (s : ℂ)) * hpyth - (2 * (s : ℂ) * (c : ℂ) ^ 2) * Complex.I_sq
  exact inv_eq_of_mul_eq_one_right hmul

private lemma norm_one_sub_e_inv_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ‖(1 - e θ)⁻¹‖ ≤ 1 / (4 * θ) := by
  have hsin_ge : 2 * θ ≤ Real.sin (Real.pi * θ) := two_mul_le_sin_pi hθ0.le hθ1
  have hsin_pos : 0 < Real.sin (Real.pi * θ) := by linarith
  have hform := one_sub_e_inv_formula hθ0 hθ1
  rw [hform]
  set s := Real.sin (Real.pi * θ)
  set c := Real.cos (Real.pi * θ)
  have hnorm_sq : ‖(1 / 2 : ℂ) + (Complex.I / 2) * ((c / s : ℝ) : ℂ)‖ ^ 2 = 1 / (4 * s ^ 2) := by
    have hre : ((1 / 2 : ℂ) + (Complex.I / 2) * ((c / s : ℝ) : ℂ)).re = 1 / 2 := by simp
    have him : ((1 / 2 : ℂ) + (Complex.I / 2) * ((c / s : ℝ) : ℂ)).im = c / (2 * s) := by
      simp [div_eq_mul_inv]; field_simp [hsin_pos.ne']
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hpyth : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi * θ)
    field_simp [hsin_pos.ne']
    linarith
  have hnorm : ‖(1 / 2 : ℂ) + (Complex.I / 2) * ((c / s : ℝ) : ℂ)‖ = 1 / (2 * s) := by
    have hnn1 : 0 ≤ ‖(1 / 2 : ℂ) + (Complex.I / 2) * ((c / s : ℝ) : ℂ)‖ := norm_nonneg _
    have hnn2 : 0 ≤ 1 / (2 * s) := by positivity
    have hsq : ‖(1 / 2 : ℂ) + (Complex.I / 2) * ((c / s : ℝ) : ℂ)‖ ^ 2 = (1 / (2 * s)) ^ 2 := by
      rw [hnorm_sq]; ring
    nlinarith
  rw [hnorm]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma cot_pi_sub_nonneg {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1 / 2) :
    0 ≤ Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
      Real.cos (Real.pi * y) / Real.sin (Real.pi * y) := by
  have hsx : 0 < Real.sin (Real.pi * x) :=
    lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi hx0.le (le_trans hxy hy1))
  have hsy : 0 < Real.sin (Real.pi * y) :=
    lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi (le_trans hx0.le hxy) hy1)
  have heq : Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
      Real.cos (Real.pi * y) / Real.sin (Real.pi * y) =
      Real.sin (Real.pi * y - Real.pi * x) / (Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) := by
    rw [Real.sin_sub]
    field_simp [hsx.ne', hsy.ne']
  rw [heq]
  apply div_nonneg _ (mul_pos hsx hsy).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

private lemma kusmin_landau_core {a b : ℕ} {f : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hmono : (∀ n, a ≤ n → n + 2 < b → f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) ∨
             (∀ n, a ≤ n → n + 2 < b → f (n + 2) - f (n + 1) ≤ f (n + 1) - f n))
    (hlo : ∀ n, a ≤ n → n + 1 < b → lam ≤ f (n + 1) - f n)
    (hhi : ∀ n, a ≤ n → n + 1 < b → f (n + 1) - f n ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Ico a b, e (f n)‖ ≤ 1 + 1 / lam := by
  by_cases hba : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  by_cases hba1 : b = a + 1
  · subst hba1
    rw [show Finset.Ico a (a + 1) = {a} by ext x; simp, Finset.sum_singleton, norm_e]
    have : 0 ≤ 1 / lam := by positivity
    linarith
  have hba2 : a + 2 ≤ b := by omega
  let θ : ℕ → ℝ := fun n => f (n + 1) - f n
  let c : ℕ → ℂ := fun n => (1 - e (θ n))⁻¹
  have h1sub_ne : ∀ n, a ≤ n → n + 1 < b → 1 - e (θ n) ≠ 0 := by
    intro n ha hb h0
    have hθ0 : 0 < θ n := lt_of_lt_of_le hlam (hlo n ha hb)
    have hθ1 : θ n ≤ 1 / 2 := hhi n ha hb
    have hsin_pos : 0 < Real.sin (Real.pi * θ n) :=
      lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi hθ0.le hθ1)
    have hre1 : (e (θ n)).re = 1 := by
      have : e (θ n) = 1 := sub_eq_zero.mp h0 |>.symm
      rw [this]; simp
    have hre2 : (e (θ n)).re = Real.cos (2 * (Real.pi * θ n)) := by
      unfold e
      rw [show (2 : ℂ) * Real.pi * Complex.I * θ n = ((2 * (Real.pi * θ n) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [hre2, Real.cos_two_mul'] at hre1
    nlinarith [sq_pos_of_pos hsin_pos, Real.sin_sq_add_cos_sq (Real.pi * θ n)]
  have hterm : ∀ n, a ≤ n → n + 1 < b → e (f n) = c n * (e (f n) - e (f (n + 1))) := by
    intro n ha hb
    have hdiff : e (f n) - e (f (n + 1)) = e (f n) * (1 - e (θ n)) := by
      have : f (n + 1) = f n + θ n := by dsimp [θ]; ring
      rw [this, e_add]; ring
    rw [hdiff]
    dsimp [c]
    have hne := h1sub_ne n ha hb
    field_simp [hne]
  have hsbp : ∀ m : ℕ, a + 1 ≤ m → m ≤ b - 1 →
      ∑ n ∈ Finset.Ico a m, e (f n) =
        c a * e (f a) - c (m - 1) * e (f m) +
        ∑ n ∈ Finset.Ico a (m - 1), (c (n + 1) - c n) * e (f (n + 1)) := by
    intro m hm1 hmb
    induction m, hm1 using Nat.le_induction with
    | base =>
      rw [show Finset.Ico a (a + 1) = {a} by ext x; simp,
        show a + 1 - 1 = a by omega, Finset.Ico_self, Finset.sum_empty,
        Finset.sum_singleton, add_zero]
      have := hterm a (le_refl a) (by omega)
      linear_combination this
    | succ k hk ih =>
      have hIco1 : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hIco2 : Finset.Ico a k = insert (k - 1) (Finset.Ico a (k - 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco1, Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel, hIco2,
        Finset.sum_insert (by simp)]
      have htk := hterm k (by omega) (by omega)
      have hkm : k - 1 + 1 = k := by omega
      rw [hkm]
      linear_combination htk
  have hsplit_top : Finset.Ico a b = insert (b - 1) (Finset.Ico a (b - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit_top, Finset.sum_insert (by simp), hsbp (b - 1) (by omega) (le_refl _)]
  have hnorm_le : ‖e (f (b - 1)) + (c a * e (f a) - c (b - 1 - 1) * e (f (b - 1)) +
      ∑ n ∈ Finset.Ico a (b - 1 - 1), (c (n + 1) - c n) * e (f (n + 1)))‖ ≤
      1 + ‖c a‖ + ‖c (b - 2)‖ + ∑ n ∈ Finset.Ico a (b - 2), ‖c (n + 1) - c n‖ := by
    have hb2eq : b - 1 - 1 = b - 2 := by omega
    rw [hb2eq]
    calc ‖e (f (b - 1)) + (c a * e (f a) - c (b - 2) * e (f (b - 1)) +
            ∑ n ∈ Finset.Ico a (b - 2), (c (n + 1) - c n) * e (f (n + 1)))‖
        ≤ ‖e (f (b - 1))‖ + ‖c a * e (f a) - c (b - 2) * e (f (b - 1)) +
            ∑ n ∈ Finset.Ico a (b - 2), (c (n + 1) - c n) * e (f (n + 1))‖ := norm_add_le _ _
      _ ≤ 1 + (‖c a * e (f a)‖ + ‖c (b - 2) * e (f (b - 1))‖ +
            ‖∑ n ∈ Finset.Ico a (b - 2), (c (n + 1) - c n) * e (f (n + 1))‖) := by
          rw [norm_e]
          have h1 := norm_add_le (c a * e (f a) - c (b - 2) * e (f (b - 1)))
            (∑ n ∈ Finset.Ico a (b - 2), (c (n + 1) - c n) * e (f (n + 1)))
          have h2 := norm_sub_le (c a * e (f a)) (c (b - 2) * e (f (b - 1)))
          linarith
      _ ≤ 1 + ‖c a‖ + ‖c (b - 2)‖ + ∑ n ∈ Finset.Ico a (b - 2), ‖c (n + 1) - c n‖ := by
          have ha1 : ‖c a * e (f a)‖ = ‖c a‖ := by rw [norm_mul, norm_e, mul_one]
          have hb1 : ‖c (b - 2) * e (f (b - 1))‖ = ‖c (b - 2)‖ := by rw [norm_mul, norm_e, mul_one]
          have hsum : ‖∑ n ∈ Finset.Ico a (b - 2), (c (n + 1) - c n) * e (f (n + 1))‖ ≤
              ∑ n ∈ Finset.Ico a (b - 2), ‖c (n + 1) - c n‖ := by
            calc ‖∑ n ∈ Finset.Ico a (b - 2), (c (n + 1) - c n) * e (f (n + 1))‖
                ≤ ∑ n ∈ Finset.Ico a (b - 2), ‖(c (n + 1) - c n) * e (f (n + 1))‖ :=
                  norm_sum_le _ _
              _ = ∑ n ∈ Finset.Ico a (b - 2), ‖c (n + 1) - c n‖ :=
                  Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_e, mul_one]
          linarith
  have hca : ‖c a‖ ≤ 1 / (4 * lam) := by
    have hθa0 : 0 < θ a := lt_of_lt_of_le hlam (hlo a (le_refl a) (by omega))
    have hθa1 : θ a ≤ 1 / 2 := hhi a (le_refl a) (by omega)
    exact le_trans (norm_one_sub_e_inv_le hθa0 hθa1)
      (one_div_le_one_div_of_le (by positivity) (by linarith [hlo a (le_refl a) (by omega)]))
  have hcb : ‖c (b - 2)‖ ≤ 1 / (4 * lam) := by
    have hθb0 : 0 < θ (b - 2) := lt_of_lt_of_le hlam (hlo (b - 2) (by omega) (by omega))
    have hθb1 : θ (b - 2) ≤ 1 / 2 := hhi (b - 2) (by omega) (by omega)
    exact le_trans (norm_one_sub_e_inv_le hθb0 hθb1)
      (one_div_le_one_div_of_le (by positivity) (by linarith [hlo (b - 2) (by omega) (by omega)]))
  let cotPi : ℕ → ℝ := fun n => Real.cos (Real.pi * θ n) / Real.sin (Real.pi * θ n)
  have hcot_nn : ∀ n, a ≤ n → n + 1 < b → 0 ≤ cotPi n := by
    intro n ha hb
    have hθ0 : 0 < θ n := lt_of_lt_of_le hlam (hlo n ha hb)
    have hθ1 : θ n ≤ 1 / 2 := hhi n ha hb
    apply div_nonneg
    · exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · exact (lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi hθ0.le hθ1)).le
  have hcot_le : ∀ n, a ≤ n → n + 1 < b → cotPi n ≤ 1 / (2 * lam) := by
    intro n ha hb
    have hθ0 : 0 < θ n := lt_of_lt_of_le hlam (hlo n ha hb)
    have hθ1 : θ n ≤ 1 / 2 := hhi n ha hb
    have hs : 2 * lam ≤ Real.sin (Real.pi * θ n) :=
      le_trans (by linarith [hlo n ha hb]) (two_mul_le_sin_pi hθ0.le hθ1)
    have hcos : Real.cos (Real.pi * θ n) ≤ 1 := Real.cos_le_one _
    calc Real.cos (Real.pi * θ n) / Real.sin (Real.pi * θ n)
        ≤ 1 / Real.sin (Real.pi * θ n) := div_le_div_of_nonneg_right hcos (by linarith)
      _ ≤ 1 / (2 * lam) := one_div_le_one_div_of_le (by positivity) hs
  have hdiff_norm : ∀ n ∈ Finset.Ico a (b - 2),
      ‖c (n + 1) - c n‖ = |cotPi (n + 1) - cotPi n| / 2 := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have h1 := one_sub_e_inv_formula (lt_of_lt_of_le hlam (hlo (n + 1) (by omega) (by omega)))
      (hhi (n + 1) (by omega) (by omega))
    have h0 := one_sub_e_inv_formula (lt_of_lt_of_le hlam (hlo n (by omega) (by omega)))
      (hhi n (by omega) (by omega))
    change ‖(1 - e (θ (n + 1)))⁻¹ - (1 - e (θ n))⁻¹‖ = _
    rw [h1, h0]
    have hsub : ((1 / 2 : ℂ) + Complex.I / 2 * (cotPi (n + 1) : ℂ)) -
        ((1 / 2 : ℂ) + Complex.I / 2 * (cotPi n : ℂ)) =
        (Complex.I / 2) * ((cotPi (n + 1) - cotPi n : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  have htel_sum : ∑ n ∈ Finset.Ico a (b - 2), ‖c (n + 1) - c n‖ ≤ 1 / (4 * lam) := by
    rw [Finset.sum_congr rfl hdiff_norm]
    rcases hmono with hinc | hdec
    · have hterm_eq : ∀ n ∈ Finset.Ico a (b - 2),
          |cotPi (n + 1) - cotPi n| / 2 = (cotPi n - cotPi (n + 1)) / 2 := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hge : 0 ≤ cotPi n - cotPi (n + 1) :=
          cot_pi_sub_nonneg (lt_of_lt_of_le hlam (hlo n (by omega) (by omega)))
            (hinc n (by omega) (by omega)) (hhi (n + 1) (by omega) (by omega))
        rw [abs_of_nonpos (by linarith)]; ring
      rw [Finset.sum_congr rfl hterm_eq]
      have htel : ∀ m, a ≤ m → ∑ n ∈ Finset.Ico a m, (cotPi n - cotPi (n + 1)) / 2 =
          (cotPi a - cotPi m) / 2 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih]; ring
      rw [htel (b - 2) (by omega)]
      have h1 := hcot_le a (le_refl a) (by omega)
      have h2 := hcot_nn (b - 2) (by omega) (by omega)
      have hdiv : 1 / (4 * lam) = (1 / (2 * lam)) / 2 := by ring
      linarith
    · have hterm_eq : ∀ n ∈ Finset.Ico a (b - 2),
          |cotPi (n + 1) - cotPi n| / 2 = (cotPi (n + 1) - cotPi n) / 2 := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hge : 0 ≤ cotPi (n + 1) - cotPi n :=
          cot_pi_sub_nonneg (lt_of_lt_of_le hlam (hlo (n + 1) (by omega) (by omega)))
            (hdec n (by omega) (by omega)) (hhi n (by omega) (by omega))
        rw [abs_of_nonneg hge]
      rw [Finset.sum_congr rfl hterm_eq]
      have htel : ∀ m, a ≤ m → ∑ n ∈ Finset.Ico a m, (cotPi (n + 1) - cotPi n) / 2 =
          (cotPi m - cotPi a) / 2 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih]; ring
      rw [htel (b - 2) (by omega)]
      have h1 := hcot_le (b - 2) (by omega) (by omega)
      have h2 := hcot_nn a (le_refl a) (by omega)
      have hdiv : 1 / (4 * lam) = (1 / (2 * lam)) / 2 := by ring
      linarith
  have h14 : 1 / (4 * lam) + 1 / (4 * lam) + 1 / (4 * lam) ≤ 1 / lam := by
    have : 0 < 1 / lam := by positivity
    linarith [show 1 / (4 * lam) = (1 / 4) * (1 / lam) by ring]
  linarith

private lemma deriv_bounds_of_second_deriv {f : ℝ → ℝ} {u v lo hi : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Set.Icc u v, DifferentiableAt ℝ f x)
    (hlo : ∀ x ∈ Set.Icc u v, lo ≤ deriv f x)
    (hhi : ∀ x ∈ Set.Icc u v, deriv f x ≤ hi) :
    lo * (v - u) ≤ f v - f u ∧ f v - f u ≤ hi * (v - u) := by
  by_cases heq : u = v
  · subst heq; simp
  have hlt : u < v := lt_of_le_of_ne huv heq
  have hcont : ContinuousOn f (Set.Icc u v) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo u v) := fun x hx =>
    (hf x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
  have hcIcc : c ∈ Set.Icc u v := ⟨hc.1.le, hc.2.le⟩
  have hsub_pos : 0 < v - u := sub_pos.mpr hlt
  have heq_mul : f v - f u = deriv f c * (v - u) := by
    rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
  rw [heq_mul]
  exact ⟨mul_le_mul_of_nonneg_right (hlo c hcIcc) hsub_pos.le,
         mul_le_mul_of_nonneg_right (hhi c hcIcc) hsub_pos.le⟩

private lemma vdc_second_deriv {a b : ℕ} {f : ℝ → ℝ} {lam A : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hA : 1 ≤ A)
    (hf0 : ∀ x ∈ Set.Icc (a : ℝ) b, DifferentiableAt ℝ f x)
    (hf1 : ∀ x ∈ Set.Icc (a : ℝ) b, DifferentiableAt ℝ (deriv f) x)
    (hlo : ∀ x ∈ Set.Icc (a : ℝ) b, lam ≤ deriv (deriv f) x)
    (hhi : ∀ x ∈ Set.Icc (a : ℝ) b, deriv (deriv f) x ≤ A * lam) :
    ‖∑ n ∈ Finset.Ico a b, e (f n)‖ ≤
      16 * A * ((b - a : ℕ) : ℝ) *
        (Real.sqrt lam + ((b - a : ℕ) : ℝ)⁻¹ + ((b - a : ℕ) : ℝ)⁻¹ * (Real.sqrt lam)⁻¹) := by
  set N : ℝ := ((b - a : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < b - a by omega)
  have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ b - a by omega)
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have htriv : ‖∑ n ∈ Finset.Ico a b, e (f n)‖ ≤ N := by
    calc ‖∑ n ∈ Finset.Ico a b, e (f n)‖
        ≤ ∑ n ∈ Finset.Ico a b, ‖e (f n)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Ico a b, (1 : ℝ) := Finset.sum_congr rfl fun n _ => norm_e _
      _ = N := by simp [N]
  by_cases hlam_big : 1 / 4 ≤ lam
  · have hsq_ge : 1 / 2 ≤ Real.sqrt lam := by
      have : (1 / 2 : ℝ) ^ 2 ≤ lam := by linarith
      exact (Real.le_sqrt (by norm_num) hlam.le).mpr this
    have h1 : 0 ≤ N⁻¹ := by positivity
    have h2 : 0 ≤ N⁻¹ * (Real.sqrt lam)⁻¹ := by positivity
    have hAN : 2 * N ≤ 16 * A * N := by nlinarith only [hA, hN_pos]
    have hsum_ge : 1 / 2 ≤ Real.sqrt lam + N⁻¹ + N⁻¹ * (Real.sqrt lam)⁻¹ := by linarith only [hsq_ge, h1, h2]
    nlinarith only [htriv, hAN, hsum_ge, hN_pos]
  have hlam_lt : lam < 1 / 4 := lt_of_not_ge hlam_big
  set δ : ℝ := Real.sqrt lam
  have hδ_pos : 0 < δ := hsq_pos
  have hδ_lt : δ < 1 / 2 := by
    have hsq : δ ^ 2 = lam := Real.sq_sqrt hlam.le
    nlinarith
  by_cases hb1 : b = a + 1
  · have hN1 : N = 1 := by simp [N, hb1]
    have hpos1 : 0 ≤ δ := hδ_pos.le
    have hpos2 : 0 ≤ δ⁻¹ := by positivity
    rw [hN1] at htriv ⊢
    norm_num at htriv ⊢
    nlinarith only [htriv, hA, hpos1, hpos2]
  have hab2 : a + 2 ≤ b := by omega
  let θ : ℕ → ℝ := fun n => f (n + 1) - f n
  have hθ_mvt : ∀ n, a ≤ n → n + 1 < b →
      ∃ ξ ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ), θ n = deriv f ξ := by
    intro n ha hb
    have hsub : Set.Icc (n : ℝ) (n + 1 : ℝ) ⊆ Set.Icc (a : ℝ) b := fun x hx =>
      ⟨le_trans (by exact_mod_cast ha) hx.1,
       le_trans hx.2 (by exact_mod_cast (show n + 1 ≤ b by omega))⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (by linarith : (n : ℝ) < n + 1)
      (fun x hx => (hf0 x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf0 x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableWithinAt)
    refine ⟨ξ, hξ, ?_⟩
    dsimp [θ]
    rw [hslope]; field_simp; ring
  have hderiv_diff : ∀ x y, (a : ℝ) ≤ x → x ≤ y → y ≤ b →
      lam * (y - x) ≤ deriv f y - deriv f x ∧ deriv f y - deriv f x ≤ A * lam * (y - x) := by
    intro x y hax hxy hyb
    have hsub : Set.Icc x y ⊆ Set.Icc (a : ℝ) b := fun t ht => ⟨le_trans hax ht.1, le_trans ht.2 hyb⟩
    exact deriv_bounds_of_second_deriv hxy (fun t ht => hf1 t (hsub ht))
      (fun t ht => hlo t (hsub ht)) (fun t ht => hhi t (hsub ht))
  have hθ_mono : ∀ n m, a ≤ n → n ≤ m → m + 1 < b → θ n ≤ θ m := by
    intro n m ha hnm hb
    by_cases heq : n = m
    · subst heq; exact le_refl _
    obtain ⟨ξ1, hξ1, h1⟩ := hθ_mvt n ha (by omega)
    obtain ⟨ξ2, hξ2, h2⟩ := hθ_mvt m (by omega) hb
    have hle : ξ1 ≤ ξ2 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
      push_cast at this
      linarith [hξ1.2, hξ2.1]
    have h1Icc : (a : ℝ) ≤ ξ1 := le_trans (by exact_mod_cast ha) hξ1.1.le
    have h2Icc : ξ2 ≤ b := le_trans hξ2.2.le (by exact_mod_cast (show m + 1 ≤ b by omega))
    have hbd := (hderiv_diff ξ1 ξ2 h1Icc hle h2Icc).1
    nlinarith
  have hθ_gap : ∀ n m, a ≤ n → n + 2 ≤ m → m + 1 < b →
      lam * ((m - n - 1 : ℕ) : ℝ) ≤ θ m - θ n := by
    intro n m ha hnm hb
    obtain ⟨ξ1, hξ1, h1⟩ := hθ_mvt n ha (by omega)
    obtain ⟨ξ2, hξ2, h2⟩ := hθ_mvt m (by omega) hb
    have hle : ξ1 ≤ ξ2 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
      push_cast at this; linarith [hξ1.2, hξ2.1]
    have h1Icc : (a : ℝ) ≤ ξ1 := le_trans (by exact_mod_cast ha) hξ1.1.le
    have h2Icc : ξ2 ≤ b := le_trans hξ2.2.le (by exact_mod_cast (show m + 1 ≤ b by omega))
    have hbd := (hderiv_diff ξ1 ξ2 h1Icc hle h2Icc).1
    have hdiff_ge : ((m - n - 1 : ℕ) : ℝ) ≤ ξ2 - ξ1 := by
      have hcast : ((m - n - 1 : ℕ) : ℝ) = (m : ℝ) - ((n : ℝ) + 1) := by
        have : m - n - 1 + (n + 1) = m := by omega
        have : (((m - n - 1) + (n + 1) : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      linarith [hξ1.2, hξ2.1]
    nlinarith
  have hθ_span : θ (b - 2) - θ a ≤ A * lam * N := by
    by_cases h2eq : a = b - 2
    · rw [← h2eq, sub_self]; positivity
    obtain ⟨ξ1, hξ1, h1⟩ := hθ_mvt a (le_refl a) (by omega)
    obtain ⟨ξ2, hξ2, h2⟩ := hθ_mvt (b - 2) (by omega) (by omega)
    have h1Icc : (a : ℝ) ≤ ξ1 := le_trans (le_refl _) hξ1.1.le
    have h2Icc : ξ2 ≤ b := le_trans hξ2.2.le (by exact_mod_cast (show b - 2 + 1 ≤ b by omega))
    have hle : ξ1 ≤ ξ2 := by
      have : ((a + 1 : ℕ) : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by exact_mod_cast (show a + 1 ≤ b - 2 by omega)
      push_cast at this; linarith [hξ1.2, hξ2.1]
    have hbd := (hderiv_diff ξ1 ξ2 h1Icc hle h2Icc).2
    have hspan : ξ2 - ξ1 ≤ N := by
      have : (b : ℝ) - (a : ℝ) = N := by
        have hba' : a + (b - a) = b := by omega
        have : ((a + (b - a) : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hba'
        push_cast at this; dsimp [N]; linarith
      linarith
    have hAl_nn : 0 ≤ A * lam := by positivity
    nlinarith
  let mMin : ℤ := Int.floor (θ a + 1 / 2)
  let mMax : ℤ := Int.floor (θ (b - 2) + 1 / 2)
  have hm_le : mMin ≤ mMax := Int.floor_mono (by linarith [hθ_mono a (b - 2) (le_refl a) (by omega) (by omega)])
  let Mset : Finset ℤ := Finset.Icc mMin mMax
  let J : Finset ℕ := Finset.Ico a (b - 1)
  have hpart : ∑ n ∈ J, e (f n) =
      ∑ m ∈ Mset, ∑ n ∈ J.filter (fun n => Int.floor (θ n + 1 / 2) = m), e (f n) := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro n hn
    rw [Finset.mem_Ico] at hn
    simp only [Mset, Finset.mem_Icc]
    exact ⟨Int.floor_mono (by linarith [hθ_mono a n (le_refl a) hn.1 (by omega)]),
           Int.floor_mono (by linarith [hθ_mono n (b - 2) hn.1 (by omega) (by omega)])⟩
  have hfiber_bound : ∀ m ∈ Mset,
      ‖∑ n ∈ J.filter (fun n => Int.floor (θ n + 1 / 2) = m), e (f n)‖ ≤ 6 / δ := by
    intro m _
    let Im := J.filter (fun n => Int.floor (θ n + 1 / 2) = m)
    let ImNeg := Im.filter (fun n => θ n < (m : ℝ) - δ)
    let ImMid := Im.filter (fun n => (m : ℝ) - δ ≤ θ n ∧ θ n ≤ (m : ℝ) + δ)
    let ImPos := Im.filter (fun n => (m : ℝ) + δ < θ n)
    have hIm_split : ∑ n ∈ Im, e (f n) =
        ∑ n ∈ ImNeg, e (f n) + ∑ n ∈ ImMid, e (f n) + ∑ n ∈ ImPos, e (f n) := by
      have h1 : ∑ n ∈ Im, e (f n) = ∑ n ∈ ImNeg, e (f n) +
          ∑ n ∈ Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ)), e (f n) :=
        (Finset.sum_filter_add_sum_filter_not Im (fun n => θ n < (m : ℝ) - δ) _).symm
      have h2 : ∑ n ∈ Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ)), e (f n) =
          ∑ n ∈ (Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ))).filter (fun n => θ n ≤ (m : ℝ) + δ), e (f n) +
          ∑ n ∈ (Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ))).filter (fun n => ¬ (θ n ≤ (m : ℝ) + δ)), e (f n) :=
        (Finset.sum_filter_add_sum_filter_not _ (fun n => θ n ≤ (m : ℝ) + δ) _).symm
      have hmid_eq : (Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ))).filter (fun n => θ n ≤ (m : ℝ) + δ) = ImMid := by
        ext n; simp only [ImMid, Finset.mem_filter]; constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_of_not_gt h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, not_lt.mpr h2⟩, h3⟩
      have hpos_eq : (Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ))).filter (fun n => ¬ (θ n ≤ (m : ℝ) + δ)) = ImPos := by
        ext n; simp only [ImPos, Finset.mem_filter]; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, lt_of_not_ge h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, not_lt.mpr (by linarith)⟩, not_le.mpr h2⟩
      rw [h1, h2, hmid_eq, hpos_eq]; ring
    -- Bound ImMid
    have hMid_le : ‖∑ n ∈ ImMid, e (f n)‖ ≤ 2 + 2 / δ := by
      calc ‖∑ n ∈ ImMid, e (f n)‖
          ≤ ∑ n ∈ ImMid, ‖e (f n)‖ := norm_sum_le _ _
        _ = (ImMid.card : ℝ) := by simp [norm_e]
        _ ≤ 2 + 2 / δ := by
          by_cases hne : ImMid.Nonempty
          · let n1 := ImMid.min' hne
            let n2 := ImMid.max' hne
            have hn1 : n1 ∈ ImMid := Finset.min'_mem _ hne
            have hn2 : n2 ∈ ImMid := Finset.max'_mem _ hne
            have hsub : ImMid ⊆ Finset.Icc n1 n2 := fun x hx =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
            have h12 : n1 ≤ n2 := Finset.min'_le _ n2 hn2
            have hcard : ImMid.card ≤ n2 - n1 + 1 := by
              have hcl := Finset.card_le_card hsub
              simp only [Nat.card_Icc] at hcl
              omega
            by_cases hclose : n2 < n1 + 2
            · have : (ImMid.card : ℝ) ≤ 2 := by exact_mod_cast (show ImMid.card ≤ 2 by omega)
              have : 0 ≤ 2 / δ := by positivity
              linarith
            · have hn1J : n1 ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1
              have hn2J : n2 ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).1
              have hgap := hθ_gap n1 n2 (Finset.mem_Ico.mp hn1J).1 (by omega)
                (by have := (Finset.mem_Ico.mp hn2J).2; omega)
              have hθ1 : (m : ℝ) - δ ≤ θ n1 := (Finset.mem_filter.mp hn1).2.1
              have hθ2 : θ n2 ≤ (m : ℝ) + δ := (Finset.mem_filter.mp hn2).2.2
              have hlam_eq : lam = δ * δ := (Real.mul_self_sqrt hlam.le).symm
              have hdiff_le : ((n2 - n1 - 1 : ℕ) : ℝ) ≤ 2 / δ := by
                have hmul : lam * ((n2 - n1 - 1 : ℕ) : ℝ) ≤ 2 * δ := by linarith
                rw [hlam_eq] at hmul
                have : δ * ((n2 - n1 - 1 : ℕ) : ℝ) ≤ 2 := by nlinarith
                exact (le_div_iff₀ hδ_pos).mpr (by linarith)
              have hcard_r : (ImMid.card : ℝ) ≤ ((n2 - n1 - 1 : ℕ) : ℝ) + 2 := by
                exact_mod_cast (show ImMid.card ≤ n2 - n1 - 1 + 2 by omega)
              linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
            positivity
    -- Helper: any subset of J defined by a monotone interval of θ is a Finset.Ico
    have hPos_le : ‖∑ n ∈ ImPos, e (f n)‖ ≤ 1 + 1 / δ := by
      by_cases hne : ImPos.Nonempty
      · let u := ImPos.min' hne
        let v := ImPos.max' hne + 1
        have hu : u ∈ ImPos := Finset.min'_mem _ hne
        have hv : ImPos.max' hne ∈ ImPos := Finset.max'_mem _ hne
        have huv_eq : ImPos = Finset.Ico u v := by
          ext x
          simp only [Finset.mem_Ico]
          constructor
          · intro hx
            exact ⟨Finset.min'_le _ x hx, Nat.lt_succ_of_le (Finset.le_max' _ x hx)⟩
          · intro ⟨hux, hxv⟩
            have huJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
            have hvJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
            have hxJ : x ∈ J := Finset.mem_Ico.mpr
              ⟨le_trans (Finset.mem_Ico.mp huJ).1 hux, lt_of_le_of_lt (by omega) (Finset.mem_Ico.mp hvJ).2⟩
            have hθ_lo : θ u ≤ θ x := hθ_mono u x (Finset.mem_Ico.mp huJ).1 hux (by have := (Finset.mem_Ico.mp hxJ).2; omega)
            have hθ_hi : θ x ≤ θ (ImPos.max' hne) :=
              hθ_mono x (ImPos.max' hne) (Finset.mem_Ico.mp hxJ).1 (by omega) (by have := (Finset.mem_Ico.mp hvJ).2; omega)
            have hfl_u : Int.floor (θ u + 1 / 2) = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            have hfl_v : Int.floor (θ (ImPos.max' hne) + 1 / 2) = m :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            have hfl_x : Int.floor (θ x + 1 / 2) = m := le_antisymm
              (hfl_v ▸ Int.floor_mono (by linarith)) (hfl_u ▸ Int.floor_mono (by linarith))
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxJ, hfl_x⟩,
              lt_of_lt_of_le (Finset.mem_filter.mp hu).2 hθ_lo⟩
        rw [huv_eq]
        let g : ℕ → ℝ := fun n => f n - (m : ℝ) * (n : ℝ)
        have hsum_eq : ∑ n ∈ Finset.Ico u v, e (f n) = ∑ n ∈ Finset.Ico u v, e (g n) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have h2 : f n = g n + ((m * (n : ℤ) : ℤ) : ℝ) := by dsimp [g]; push_cast; ring
          rw [h2, e_add_int]
        rw [hsum_eq]
        apply kusmin_landau_core hδ_pos
        · left
          intro n hnu hnv
          have hnI : n ∈ ImPos := huv_eq ▸ Finset.mem_Ico.mpr ⟨hnu, by omega⟩
          have hn1I : n + 1 ∈ ImPos := huv_eq ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hnJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hnI).1).1
          have hn1J := (Finset.mem_filter.mp (Finset.mem_filter.mp hn1I).1).1
          have hmono' := hθ_mono n (n + 1) (Finset.mem_Ico.mp hnJ).1 (by omega)
            (by have := (Finset.mem_Ico.mp hn1J).2; omega)
          dsimp [g, θ] at hmono' ⊢; push_cast at hmono' ⊢
          have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
          rw [h2] at hmono'; linarith
        · intro n hnu hnv
          have hnI : n ∈ ImPos := huv_eq ▸ Finset.mem_Ico.mpr ⟨hnu, by omega⟩
          have hgt : (m : ℝ) + δ < θ n := (Finset.mem_filter.mp hnI).2
          dsimp [g, θ] at hgt ⊢; push_cast; linarith
        · intro n hnu hnv
          have hnI : n ∈ ImPos := huv_eq ▸ Finset.mem_Ico.mpr ⟨hnu, by omega⟩
          have hfl : Int.floor (θ n + 1 / 2) = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hnI).1).2
          have hlt := Int.lt_floor_add_one (θ n + 1 / 2)
          rw [hfl] at hlt
          dsimp [g, θ] at hlt ⊢; push_cast; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
    have hNeg_le : ‖∑ n ∈ ImNeg, e (f n)‖ ≤ 1 + 1 / δ := by
      by_cases hne : ImNeg.Nonempty
      · let u := ImNeg.min' hne
        let v := ImNeg.max' hne + 1
        have hu : u ∈ ImNeg := Finset.min'_mem _ hne
        have hv : ImNeg.max' hne ∈ ImNeg := Finset.max'_mem _ hne
        have huv_eq : ImNeg = Finset.Ico u v := by
          ext x
          simp only [Finset.mem_Ico]
          constructor
          · intro hx
            exact ⟨Finset.min'_le _ x hx, Nat.lt_succ_of_le (Finset.le_max' _ x hx)⟩
          · intro ⟨hux, hxv⟩
            have huJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
            have hvJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
            have hxJ : x ∈ J := Finset.mem_Ico.mpr
              ⟨le_trans (Finset.mem_Ico.mp huJ).1 hux, lt_of_le_of_lt (by omega) (Finset.mem_Ico.mp hvJ).2⟩
            have hθ_lo : θ u ≤ θ x := hθ_mono u x (Finset.mem_Ico.mp huJ).1 hux (by have := (Finset.mem_Ico.mp hxJ).2; omega)
            have hθ_hi : θ x ≤ θ (ImNeg.max' hne) :=
              hθ_mono x (ImNeg.max' hne) (Finset.mem_Ico.mp hxJ).1 (by omega) (by have := (Finset.mem_Ico.mp hvJ).2; omega)
            have hfl_u : Int.floor (θ u + 1 / 2) = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            have hfl_v : Int.floor (θ (ImNeg.max' hne) + 1 / 2) = m :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            have hfl_x : Int.floor (θ x + 1 / 2) = m := le_antisymm
              (hfl_v ▸ Int.floor_mono (by linarith)) (hfl_u ▸ Int.floor_mono (by linarith))
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxJ, hfl_x⟩,
              lt_of_le_of_lt hθ_hi (Finset.mem_filter.mp hv).2⟩
        rw [huv_eq]
        let g : ℕ → ℝ := fun n => (m : ℝ) * (n : ℝ) - f n
        have hsum_eq : ‖∑ n ∈ Finset.Ico u v, e (f n)‖ = ‖∑ n ∈ Finset.Ico u v, e (g n)‖ := by
          rw [← norm_sum_e_neg]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          have h2 : -f n = g n + (((-m) * (n : ℤ) : ℤ) : ℝ) := by dsimp [g]; push_cast; ring
          rw [h2, e_add_int]
        rw [hsum_eq]
        apply kusmin_landau_core hδ_pos
        · right
          intro n hnu hnv
          have hnI : n ∈ ImNeg := huv_eq ▸ Finset.mem_Ico.mpr ⟨hnu, by omega⟩
          have hn1I : n + 1 ∈ ImNeg := huv_eq ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hnJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hnI).1).1
          have hn1J := (Finset.mem_filter.mp (Finset.mem_filter.mp hn1I).1).1
          have hmono' := hθ_mono n (n + 1) (Finset.mem_Ico.mp hnJ).1 (by omega)
            (by have := (Finset.mem_Ico.mp hn1J).2; omega)
          dsimp [g, θ] at hmono' ⊢; push_cast at hmono' ⊢
          have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
          rw [h2] at hmono'; linarith
        · intro n hnu hnv
          have hnI : n ∈ ImNeg := huv_eq ▸ Finset.mem_Ico.mpr ⟨hnu, by omega⟩
          have hlt : θ n < (m : ℝ) - δ := (Finset.mem_filter.mp hnI).2
          dsimp [g, θ] at hlt ⊢; push_cast; linarith
        · intro n hnu hnv
          have hnI : n ∈ ImNeg := huv_eq ▸ Finset.mem_Ico.mpr ⟨hnu, by omega⟩
          have hfl : Int.floor (θ n + 1 / 2) = m := (Finset.mem_filter.mp (Finset.mem_filter.mp hnI).1).2
          have hge := Int.floor_le (θ n + 1 / 2)
          rw [hfl] at hge
          dsimp [g, θ] at hge ⊢; push_cast; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
    have htri : ‖∑ n ∈ Im, e (f n)‖ ≤ 4 + 4 / δ := by
      rw [hIm_split]
      have h1 := norm_add_le (∑ n ∈ ImNeg, e (f n) + ∑ n ∈ ImMid, e (f n)) (∑ n ∈ ImPos, e (f n))
      have h2 := norm_add_le (∑ n ∈ ImNeg, e (f n)) (∑ n ∈ ImMid, e (f n))
      have h4eq : 4 / δ = 1 / δ + 2 / δ + 1 / δ := by ring
      linarith only [h1, h2, hMid_le, hPos_le, hNeg_le, h4eq]
    have h4le : (4 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith
    have h6eq : 6 / δ = 2 / δ + 4 / δ := by ring
    change ‖∑ n ∈ Im, e (f n)‖ ≤ 6 / δ
    linarith only [htri, h4le, h6eq]
  have hMcard : (Mset.card : ℝ) ≤ A * lam * N + 2 := by
    have hcard : (Mset.card : ℤ) = mMax - mMin + 1 := by
      rw [Int.card_Icc]; omega
    have hcard_r : (Mset.card : ℝ) = (mMax : ℝ) - (mMin : ℝ) + 1 := by exact_mod_cast hcard
    have hmax_le : (mMax : ℝ) ≤ θ (b - 2) + 1 / 2 := Int.floor_le _
    have hmin_ge : θ a + 1 / 2 - 1 < (mMin : ℝ) := by linarith [Int.lt_floor_add_one (θ a + 1 / 2)]
    linarith
  have htop : Finset.Ico a b = insert (b - 1) J := by
    ext x; simp only [J, Finset.mem_Ico, Finset.mem_insert]; omega
  have htotal : ‖∑ n ∈ Finset.Ico a b, e (f n)‖ ≤ 1 + (A * lam * N + 2) * (6 / δ) := by
    rw [htop, Finset.sum_insert (by simp [J])]
    calc ‖e (f ((b - 1 : ℕ) : ℝ)) + ∑ n ∈ J, e (f n)‖
        ≤ ‖e (f ((b - 1 : ℕ) : ℝ))‖ + ‖∑ n ∈ J, e (f n)‖ := norm_add_le _ _
      _ = 1 + ‖∑ m ∈ Mset, ∑ n ∈ J.filter (fun n => Int.floor (θ n + 1 / 2) = m), e (f n)‖ := by
          rw [norm_e, hpart]
      _ ≤ 1 + ∑ m ∈ Mset, ‖∑ n ∈ J.filter (fun n => Int.floor (θ n + 1 / 2) = m), e (f n)‖ := by
          linarith [norm_sum_le Mset (fun m => ∑ n ∈ J.filter (fun n => Int.floor (θ n + 1 / 2) = m), e (f n))]
      _ ≤ 1 + ∑ _m ∈ Mset, (6 / δ) := by linarith [Finset.sum_le_sum hfiber_bound]
      _ = 1 + (Mset.card : ℝ) * (6 / δ) := by simp
      _ ≤ 1 + (A * lam * N + 2) * (6 / δ) := by
          have : 0 ≤ 6 / δ := by positivity
          nlinarith
  have hsimp : (A * lam * N + 2) * (6 / δ) = 6 * A * N * δ + 12 * δ⁻¹ := by
    have hsq : lam = δ * δ := (Real.mul_self_sqrt hlam.le).symm
    rw [hsq]; field_simp [hδ_pos.ne']; ring
  have hRHS : 16 * A * N * (δ + N⁻¹ + N⁻¹ * δ⁻¹) =
      16 * A * N * δ + 16 * A + 16 * A * δ⁻¹ := by
    field_simp [hN_pos.ne', hδ_pos.ne']
  rw [hsimp] at htotal
  rw [hRHS]
  have h1 : 0 ≤ A * N * δ := by positivity
  have h2 : 0 ≤ δ⁻¹ := by positivity
  nlinarith

private lemma weyl_vdc_ineq {a b H : ℕ} {f : ℕ → ℝ} (hab : a < b) (hH1 : 1 ≤ H) (hHN : H ≤ b - a) :
    ‖∑ n ∈ Finset.Ico a b, e (f n)‖ ^ 2 ≤
      (2 * ((b - a : ℕ) : ℝ) / H) *
        (((b - a : ℕ) : ℝ) +
          2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖) := by
  set N := b - a
  set S : ℂ := ∑ n ∈ Finset.Ico a b, e (f n)
  let v : ℕ → ℂ := fun k => if H ≤ k ∧ k < N + H then e (f (a + k - H)) else 0
  have hshift : ∀ j ∈ Finset.range H, ∑ m ∈ Finset.range (N + H), v (m + j) = S := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hfilt : ∑ m ∈ Finset.range (N + H), v (m + j) =
        ∑ m ∈ (Finset.range (N + H)).filter (fun m => H ≤ m + j ∧ m + j < N + H),
          e (f (a + (m + j) - H)) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_nbij (fun m => a + (m + j) - H) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_Ico]; omega
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm1 hm2
      dsimp only at heq; omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn
      refine ⟨n - a + H - j, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
    · intro m _; rfl
  have hHS : (H : ℂ) * S = ∑ m ∈ Finset.range (N + H), ∑ j ∈ Finset.range H, v (m + j) := by
    rw [Finset.sum_comm]
    calc (H : ℂ) * S = ∑ _j ∈ Finset.range H, S := by simp
      _ = ∑ j ∈ Finset.range H, ∑ m ∈ Finset.range (N + H), v (m + j) :=
          (Finset.sum_congr rfl hshift).symm
  have hCS : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, v (m + j)‖ ^ 2 := by
    have h1 : (H : ℝ) * ‖S‖ ≤ ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, v (m + j)‖ := by
      have : ‖(H : ℂ) * S‖ = (H : ℝ) * ‖S‖ := by rw [norm_mul, Complex.norm_natCast]
      rw [← this, hHS]
      exact norm_sum_le _ _
    have h2 : (∑ m ∈ Finset.range (N + H), (1 : ℝ) * ‖∑ j ∈ Finset.range H, v (m + j)‖) ^ 2 ≤
        (∑ _m ∈ Finset.range (N + H), (1 : ℝ) ^ 2) *
        (∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, v (m + j)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
    have hnn : 0 ≤ (H : ℝ) * ‖S‖ := by positivity
    have hsq : ((H : ℝ) * ‖S‖) ^ 2 ≤ (∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, v (m + j)‖) ^ 2 :=
      pow_le_pow_left₀ hnn h1 2
    have hsq_eq : ((H : ℝ) * ‖S‖) ^ 2 = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by ring
    linarith
  have hexpand : ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, v (m + j)‖ ^ 2 =
      (∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H,
        ∑ m ∈ Finset.range (N + H), v (m + j) * starRingEnd ℂ (v (m + k))).re := by
    have hre : ∀ m, ‖∑ j ∈ Finset.range H, v (m + j)‖ ^ 2 =
        (∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H, v (m + j) * starRingEnd ℂ (v (m + k))).re := by
      intro m
      have hmul := Complex.mul_conj' (∑ j ∈ Finset.range H, v (m + j))
      have hre_eq : (‖∑ j ∈ Finset.range H, v (m + j)‖ ^ 2 : ℝ) =
          ((∑ j ∈ Finset.range H, v (m + j)) * starRingEnd ℂ (∑ j ∈ Finset.range H, v (m + j))).re := by
        have := congr_arg Complex.re hmul
        simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using this.symm
      rw [hre_eq, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
    calc ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, v (m + j)‖ ^ 2
        = ∑ m ∈ Finset.range (N + H),
            (∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H, v (m + j) * starRingEnd ℂ (v (m + k))).re :=
          Finset.sum_congr rfl fun m _ => hre m
      _ = (∑ m ∈ Finset.range (N + H),
            ∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H, v (m + j) * starRingEnd ℂ (v (m + k))).re := by
          rw [Complex.re_sum]
      _ = (∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H,
            ∑ m ∈ Finset.range (N + H), v (m + j) * starRingEnd ℂ (v (m + k))).re := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hpair_eq : ∀ j ∈ Finset.range H, ∀ k ∈ Finset.range H, k ≤ j →
      ∑ m ∈ Finset.range (N + H), v (m + j) * starRingEnd ℂ (v (m + k)) =
        ∑ n ∈ Finset.Ico a (b - (j - k)), e (f (n + (j - k)) - f n) := by
    intro j hj k hk hkj
    rw [Finset.mem_range] at hj hk
    have hfilt : ∑ m ∈ Finset.range (N + H), v (m + j) * starRingEnd ℂ (v (m + k)) =
        ∑ m ∈ (Finset.range (N + H)).filter (fun m => H ≤ m + k ∧ m + j < N + H),
          e (f (a + (m + j) - H) - f (a + (m + k) - H)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [v]
      by_cases hcond : H ≤ m + k ∧ m + j < N + H
      · rw [if_pos (by omega : H ≤ m + j ∧ m + j < N + H),
          if_pos (by omega : H ≤ m + k ∧ m + k < N + H), if_pos hcond]
        exact (e_sub _ _).symm
      · rw [if_neg hcond]
        by_cases h1 : H ≤ m + j ∧ m + j < N + H
        · rw [if_pos h1, if_neg (by omega : ¬ (H ≤ m + k ∧ m + k < N + H))]; simp
        · rw [if_neg h1]; simp
    rw [hfilt]
    refine Finset.sum_nbij (fun m => a + (m + k) - H) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_Ico]; omega
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm1 hm2
      dsimp only at heq; omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn
      refine ⟨n - a + H - k, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      congr 1; congr 1; congr 1; omega
  have hinner_le : (∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H,
      ∑ m ∈ Finset.range (N + H), v (m + j) * starRingEnd ℂ (v (m + k))).re ≤
      (H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by
    let T : ℕ → ℕ → ℂ := fun j k => ∑ m ∈ Finset.range (N + H), v (m + j) * starRingEnd ℂ (v (m + k))
    have hdiag : ∀ j ∈ Finset.range H, (T j j).re = (N : ℝ) := by
      intro j hj
      dsimp [T]
      rw [hpair_eq j hj j hj (le_refl j)]
      simp only [Nat.sub_self, add_zero, sub_self]
      have he0 : e 0 = 1 := by unfold e; simp
      simp [he0, N]
    have hconj : ∀ j k, (T k j).re = (T j k).re := by
      intro j k
      have : T k j = starRingEnd ℂ (T j k) := by
        dsimp [T]; rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]
      rw [this, Complex.conj_re]
    have hre_le : ∀ j ∈ Finset.range H, ∀ k ∈ Finset.range H,
        (T j k).re ≤ if j = k then (N : ℝ)
          else ‖∑ n ∈ Finset.Ico a (b - (if k ≤ j then j - k else k - j)),
            e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖ := by
      intro j hj k hk
      split_ifs with heq hkj
      · subst heq; exact (hdiag j hj).le
      · dsimp [T]; rw [hpair_eq j hj k hk hkj]; exact Complex.re_le_norm _
      · rw [← hconj j k]; dsimp [T]; rw [hpair_eq k hk j hj (by omega)]; exact Complex.re_le_norm _
    calc (∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H, T j k).re
        = ∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H, (T j k).re := by
          simp only [Complex.re_sum]
      _ ≤ ∑ j ∈ Finset.range H, ∑ k ∈ Finset.range H,
            (if j = k then (N : ℝ)
             else ‖∑ n ∈ Finset.Ico a (b - (if k ≤ j then j - k else k - j)),
               e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hre_le j hj k hk
      _ = (H : ℝ) * (N : ℝ) +
          ∑ j ∈ Finset.range H, ∑ k ∈ (Finset.range H).filter (fun k => k < j),
            ‖∑ n ∈ Finset.Ico a (b - (j - k)), e (f (n + (j - k)) - f n)‖ +
          ∑ j ∈ Finset.range H, ∑ k ∈ (Finset.range H).filter (fun k => j < k),
            ‖∑ n ∈ Finset.Ico a (b - (k - j)), e (f (n + (k - j)) - f n)‖ := by
          have hsplit_k : ∀ j ∈ Finset.range H,
              ∑ k ∈ Finset.range H,
                (if j = k then (N : ℝ)
                 else ‖∑ n ∈ Finset.Ico a (b - (if k ≤ j then j - k else k - j)),
                   e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) =
              (N : ℝ) +
              ∑ k ∈ (Finset.range H).filter (fun k => k < j),
                ‖∑ n ∈ Finset.Ico a (b - (j - k)), e (f (n + (j - k)) - f n)‖ +
              ∑ k ∈ (Finset.range H).filter (fun k => j < k),
                ‖∑ n ∈ Finset.Ico a (b - (k - j)), e (f (n + (k - j)) - f n)‖ := by
            intro j hj
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range H) (fun k => k = j)]
            have h1 : ∑ k ∈ (Finset.range H).filter (fun k => k = j),
                (if j = k then (N : ℝ)
                 else ‖∑ n ∈ Finset.Ico a (b - (if k ≤ j then j - k else k - j)),
                   e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) = (N : ℝ) := by
              rw [show (Finset.range H).filter (fun k => k = j) = {j} by
                ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩]
              simp
            rw [h1]
            rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range H).filter (fun k => ¬ k = j))
              (fun k => k < j)]
            have ha1 : ((Finset.range H).filter (fun k => ¬ k = j)).filter (fun k => k < j) =
                (Finset.range H).filter (fun k => k < j) := by
              ext k; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
            have ha2 : ((Finset.range H).filter (fun k => ¬ k = j)).filter (fun k => ¬ k < j) =
                (Finset.range H).filter (fun k => j < k) := by
              ext k; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
            rw [ha1, ha2]
            have hs1 : ∑ k ∈ (Finset.range H).filter (fun k => k < j),
                (if j = k then (N : ℝ)
                 else ‖∑ n ∈ Finset.Ico a (b - (if k ≤ j then j - k else k - j)),
                   e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) =
                ∑ k ∈ (Finset.range H).filter (fun k => k < j),
                  ‖∑ n ∈ Finset.Ico a (b - (j - k)), e (f (n + (j - k)) - f n)‖ :=
              Finset.sum_congr rfl fun k hk => by
                have := (Finset.mem_filter.mp hk).2
                rw [if_neg (by omega), if_pos (by omega)]
            have hs2 : ∑ k ∈ (Finset.range H).filter (fun k => j < k),
                (if j = k then (N : ℝ)
                 else ‖∑ n ∈ Finset.Ico a (b - (if k ≤ j then j - k else k - j)),
                   e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) =
                ∑ k ∈ (Finset.range H).filter (fun k => j < k),
                  ‖∑ n ∈ Finset.Ico a (b - (k - j)), e (f (n + (k - j)) - f n)‖ :=
              Finset.sum_congr rfl fun k hk => by
                have := (Finset.mem_filter.mp hk).2
                rw [if_neg (by omega), if_neg (by omega)]
            rw [hs1, hs2]; ring
          rw [Finset.sum_congr rfl hsplit_k, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp
      _ ≤ (H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by
          have htri1 : ∑ j ∈ Finset.range H, ∑ k ∈ (Finset.range H).filter (fun k => k < j),
              ‖∑ n ∈ Finset.Ico a (b - (j - k)), e (f (n + (j - k)) - f n)‖ ≤
              (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by
            calc ∑ j ∈ Finset.range H, ∑ k ∈ (Finset.range H).filter (fun k => k < j),
                  ‖∑ n ∈ Finset.Ico a (b - (j - k)), e (f (n + (j - k)) - f n)‖
                ≤ ∑ _j ∈ Finset.range H,
                    ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [Finset.mem_range] at hj
                  have hinj : Set.InjOn (fun k => j - k) ((Finset.range H).filter (fun k => k < j) : Set ℕ) := by
                    intro k1 hk1 k2 hk2 heq
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk1 hk2
                    dsimp only at heq; omega
                  have himg : ((Finset.range H).filter (fun k => k < j)).image (fun k => j - k) ⊆ Finset.Ico 1 H := by
                    intro h hh
                    rcases Finset.mem_image.mp hh with ⟨k, hk, rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_range] at hk
                    rw [Finset.mem_Ico]; omega
                  rw [← Finset.sum_image (f := fun h => ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖)
                    (fun k1 hk1 k2 hk2 heq => hinj hk1 hk2 heq)]
                  exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => norm_nonneg _)
              _ = (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by simp
          have htri2 : ∑ j ∈ Finset.range H, ∑ k ∈ (Finset.range H).filter (fun k => j < k),
              ‖∑ n ∈ Finset.Ico a (b - (k - j)), e (f (n + (k - j)) - f n)‖ ≤
              (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by
            calc ∑ j ∈ Finset.range H, ∑ k ∈ (Finset.range H).filter (fun k => j < k),
                  ‖∑ n ∈ Finset.Ico a (b - (k - j)), e (f (n + (k - j)) - f n)‖
                ≤ ∑ _j ∈ Finset.range H,
                    ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [Finset.mem_range] at hj
                  have hinj : Set.InjOn (fun k => k - j) ((Finset.range H).filter (fun k => j < k) : Set ℕ) := by
                    intro k1 hk1 k2 hk2 heq
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk1 hk2
                    dsimp only at heq; omega
                  have himg : ((Finset.range H).filter (fun k => j < k)).image (fun k => k - j) ⊆ Finset.Ico 1 H := by
                    intro h hh
                    rcases Finset.mem_image.mp hh with ⟨k, hk, rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_range] at hk
                    rw [Finset.mem_Ico]; omega
                  rw [← Finset.sum_image (f := fun h => ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖)
                    (fun k1 hk1 k2 hk2 heq => hinj hk1 hk2 heq)]
                  exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => norm_nonneg _)
              _ = (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by simp
          linarith
  have hNH_le : ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show N + H ≤ 2 * N by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hsum_nn : 0 ≤ (H : ℝ) * (N : ℝ) +
      2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ := by
    have : 0 ≤ ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hmain : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      (2 * (N : ℝ)) * ((H : ℝ) * ((N : ℝ) +
        2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖)) := by
    have h1 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ ((N + H : ℕ) : ℝ) *
        ((H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖) := by
      rw [hexpand] at hCS
      exact le_trans hCS (mul_le_mul_of_nonneg_left hinner_le (Nat.cast_nonneg _))
    have h2 : ((N + H : ℕ) : ℝ) * ((H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖) ≤
        (2 * (N : ℝ)) * ((H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖) :=
      mul_le_mul_of_nonneg_right hNH_le hsum_nn
    linarith
  have hdiv := div_le_div_of_nonneg_right hmain (sq_nonneg (H : ℝ))
  have hlhs : (H : ℝ) ^ 2 * ‖S‖ ^ 2 / (H : ℝ) ^ 2 = ‖S‖ ^ 2 := by field_simp [hH_pos.ne']
  have hrhs : (2 * (N : ℝ)) * ((H : ℝ) * ((N : ℝ) +
      2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖)) / (H : ℝ) ^ 2 =
      (2 * (N : ℝ) / H) * ((N : ℝ) +
        2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - h), e (f (n + h) - f n)‖) := by
    field_simp [hH_pos.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv

private lemma sum_rpow_neg_le (H : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∑ h ∈ Finset.Ico 1 H, (h : ℝ) ^ (-α) ≤ 2 * (H : ℝ) ^ (1 - α) := by
  have hstep : ∀ h : ℕ, 1 ≤ h →
      (1 / 2 : ℝ) * (h : ℝ) ^ (-α) ≤ (h : ℝ) ^ (1 - α) - ((h - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro h hh
    by_cases hh1 : h = 1
    · subst hh1; rw [Nat.sub_self, Nat.cast_zero, Real.zero_rpow (by linarith : (1 - α) ≠ 0)]; norm_num
    have hgt : ((h - 1 : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast (show h - 1 < h by omega)
    have hpos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < h - 1 by omega)
    let g : ℝ → ℝ := fun x => x ^ (1 - α)
    have hcont : ContinuousOn g (Set.Icc ((h - 1 : ℕ) : ℝ) h) := fun x hx =>
      (Real.continuousAt_rpow_const x (1 - α) (Or.inl (lt_of_lt_of_le hpos hx.1).ne')).continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo ((h - 1 : ℕ) : ℝ) h) := fun x hx =>
      (Real.hasDerivAt_rpow_const (Or.inl (lt_trans hpos hx.1).ne')).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hgt hcont hdiff
    have hξ_pos : 0 < ξ := lt_trans hpos hξ.1
    have hdg : deriv g ξ = (1 - α) * ξ ^ (-α) := by
      have hd := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hξ_pos.ne')
      rw [hd.deriv]; congr 1; ring
    have hsub1 : (h : ℝ) - ((h - 1 : ℕ) : ℝ) = 1 := by
      have : h - 1 + 1 = h := by omega
      have : (((h - 1) + 1 : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have heq : (h : ℝ) ^ (1 - α) - ((h - 1 : ℕ) : ℝ) ^ (1 - α) = (1 - α) * ξ ^ (-α) := by
      dsimp [g] at hslope; rw [hsub1, div_one, hdg] at hslope; exact hslope.symm
    rw [heq]
    have hpow_le : (h : ℝ) ^ (-α) ≤ ξ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
    have hpow_nn : 0 ≤ (h : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg h) _
    nlinarith
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∑ h ∈ Finset.Ico 1 m, (1 / 2 : ℝ) * (h : ℝ) ^ (-α) ≤ ((m - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
    | succ k hk ih =>
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), Nat.add_sub_cancel]
      linarith [hstep k hk]
  by_cases hH0 : H = 0
  · subst hH0; simp [Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
  have h1 := htel H (by omega)
  rw [← Finset.mul_sum] at h1
  have hle : ((H - 1 : ℕ) : ℝ) ^ (1 - α) ≤ (H : ℝ) ^ (1 - α) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show H - 1 ≤ H by omega)) (by linarith)
  linarith

private lemma iteratedDeriv_shift_sub {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hdiff : ∀ m < k, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m f) x) :
    ∀ x : ℝ, 0 < x →
      iteratedDeriv k (fun t => f (t + h) - f t) x =
        iteratedDeriv k f (x + h) - iteratedDeriv k f x := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
    have hfeq : iteratedDeriv k (fun t => f (t + h) - f t) =ᶠ[nhds x]
        fun t => iteratedDeriv k f (t + h) - iteratedDeriv k f t :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, hnhds,
        fun t ht => ih (fun m hm => hdiff m (by omega)) t ht⟩
    rw [hfeq.deriv_eq]
    have hd1 : HasDerivAt (fun t => iteratedDeriv k f (t + h)) (deriv (iteratedDeriv k f) (x + h)) x := by
      have h1 := (hdiff k (Nat.lt_succ_self k) (x + h) (by linarith)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t + h) 1 x := (hasDerivAt_id x).add_const h
      have hcomp := h1.comp x h2
      simpa only [Function.comp_def, mul_one] using hcomp
    have hd2 : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) x) x :=
      (hdiff k (Nat.lt_succ_self k) x hx).hasDerivAt
    exact (hd1.sub hd2).deriv

private lemma differentiableAt_iteratedDeriv_shift_sub {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hdiff : ∀ m ≤ k, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m f) x) :
    ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv k (fun t => f (t + h) - f t)) x := by
  intro x hx
  have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
  have hfeq : iteratedDeriv k (fun t => f (t + h) - f t) =ᶠ[nhds x]
      fun t => iteratedDeriv k f (t + h) - iteratedDeriv k f t :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, hnhds,
      fun t ht => iteratedDeriv_shift_sub hh k (fun m hm => hdiff m (by omega)) t ht⟩
  refine hfeq.differentiableAt_iff.mpr ?_
  have hd1 : DifferentiableAt ℝ (fun t => iteratedDeriv k f (t + h)) x :=
    (hdiff k (le_refl k) (x + h) (by linarith)).comp x ((differentiableAt_id).add_const h)
  exact hd1.sub (hdiff k (le_refl k) x hx)

private noncomputable def vdcD (j : ℕ) : ℝ := (2 : ℝ) ^ j - 2
private noncomputable def vdcK (j : ℕ) : ℝ := (2 : ℝ) ^ (j - 2)

private lemma vdc_kth_deriv : ∀ j : ℕ, 2 ≤ j →
    ∀ {a b : ℕ} {f : ℝ → ℝ} {lam A : ℝ},
      1 ≤ a → a < b → 0 < lam → 1 ≤ A →
      (∀ m < j, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m f) x) →
      (∀ x ∈ Set.Icc (a : ℝ) b, lam ≤ iteratedDeriv j f x ∧ iteratedDeriv j f x ≤ A * lam) →
      ‖∑ n ∈ Finset.Ico a b, e (f n)‖ ≤
        16 * A * ((b - a : ℕ) : ℝ) *
          (lam ^ (1 / vdcD j) + ((b - a : ℕ) : ℝ) ^ (-(1 / vdcK j)) +
            ((b - a : ℕ) : ℝ) ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro a b f lam A ha1 hab hlam hA hdiff hbd
    have hD2 : vdcD 2 = 2 := by unfold vdcD; norm_num
    have hK2 : vdcK 2 = 1 := by unfold vdcK; norm_num
    rw [hD2, hK2]
    set N : ℝ := ((b - a : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < b - a by omega)
    have hsq1 : lam ^ (1 / 2 : ℝ) = Real.sqrt lam := (Real.sqrt_eq_rpow lam).symm
    have hsq2 : lam ^ (-(1 / 2 : ℝ)) = (Real.sqrt lam)⁻¹ := by
      rw [Real.rpow_neg hlam.le, Real.sqrt_eq_rpow]
    have hNinv : N ^ (-(1 / 1 : ℝ)) = N⁻¹ := by
      rw [show -(1 / 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hsq1, hsq2, hNinv]
    have h2eq : ∀ x, iteratedDeriv 2 f x = deriv (deriv f) x := fun x => by
      simp [iteratedDeriv_succ]
    apply vdc_second_deriv hab hlam hA
    · intro x hx; exact hdiff 0 (by norm_num) x (lt_of_lt_of_le (by exact_mod_cast ha1) hx.1)
    · intro x hx
      have h1 := hdiff 1 (by norm_num) x (lt_of_lt_of_le (by exact_mod_cast ha1) hx.1)
      simpa [iteratedDeriv_one] using h1
    · intro x hx; rw [← h2eq]; exact (hbd x hx).1
    · intro x hx; rw [← h2eq]; exact (hbd x hx).2
  | succ j hj ih =>
    intro a b f lam A ha1 hab hlam hA hdiff hbd
    set N : ℝ := ((b - a : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < b - a by omega)
    have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ b - a by omega)
    have hD_ge2 : 2 ≤ vdcD j := by
      unfold vdcD
      have h2j : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
        have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
        linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      linarith
    have hK_ge1 : 1 ≤ vdcK j := by
      unfold vdcK
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hD_succ : vdcD (j + 1) = 2 * (vdcD j + 1) := by unfold vdcD; rw [pow_succ]; ring
    have hK_succ : vdcK (j + 1) = 2 * vdcK j := by
      unfold vdcK
      rw [show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ]; ring
    have hD_pos : 0 < vdcD j := by linarith
    have hD1_pos : 0 < vdcD (j + 1) := by linarith
    have hK_pos : 0 < vdcK j := by linarith
    have hK1_pos : 0 < vdcK (j + 1) := by linarith
    have htriv : ‖∑ n ∈ Finset.Ico a b, e (f n)‖ ≤ N := by
      calc ‖∑ n ∈ Finset.Ico a b, e (f n)‖
          ≤ ∑ n ∈ Finset.Ico a b, ‖e (f n)‖ := norm_sum_le _ _
        _ = N := by simp [norm_e, N]
    have ht1_nn : 0 ≤ lam ^ (1 / vdcD (j + 1)) := Real.rpow_nonneg hlam.le _
    have ht2_nn : 0 ≤ N ^ (-(1 / vdcK (j + 1))) := Real.rpow_nonneg hN_pos.le _
    have ht3_nn : 0 ≤ N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) :=
      mul_nonneg ht2_nn (Real.rpow_nonneg hlam.le _)
    -- Case 1: 1 <= lam
    by_cases hlam1 : 1 ≤ lam
    · have hge1 : 1 ≤ lam ^ (1 / vdcD (j + 1)) := Real.one_le_rpow hlam1 (by positivity)
      have hAN : N ≤ 16 * A * N := by nlinarith only [hA, hN_pos]
      have hsum_ge : 1 ≤ lam ^ (1 / vdcD (j + 1)) + N ^ (-(1 / vdcK (j + 1))) +
          N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) := by
        linarith only [hge1, ht2_nn, ht3_nn]
      nlinarith only [htriv, hAN, hsum_ge, hN_pos]
    have hlam_lt1 : lam < 1 := lt_of_not_ge hlam1
    set X : ℝ := lam ^ (-(1 / (vdcD j + 1)))
    have hX_gt1 : 1 < X := by
      dsimp [X]
      rw [Real.rpow_neg hlam.le, one_lt_inv_iff₀]
      exact ⟨Real.rpow_pos_of_pos hlam _, Real.rpow_lt_one hlam.le hlam_lt1 (by positivity)⟩
    -- Case 2: N / 2 < X
    by_cases hsmall : N / 2 < X
    · have hN_lt : N < 2 * X := by linarith
      have hNpow_ge : (2 * X) ^ (-(1 / vdcK (j + 1))) ≤ N ^ (-(1 / vdcK (j + 1))) :=
        Real.rpow_le_rpow_of_nonpos hN_pos hN_lt.le (neg_nonpos.mpr (by positivity))
      have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / vdcK (j + 1))) := by
        have h1 : -(1 : ℝ) ≤ -(1 / vdcK (j + 1)) := by
          have : 1 / vdcK (j + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hK1_pos.le
          linarith
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
          _ ≤ (2 : ℝ) ^ (-(1 / vdcK (j + 1))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      have hXpow : X ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) ≥ 1 := by
        have heq1 : X ^ (-(1 / vdcK (j + 1))) = lam ^ (1 / (vdcK (j + 1) * (vdcD j + 1))) := by
          dsimp [X]
          rw [← Real.rpow_mul hlam.le]
          congr 1; field_simp [hK1_pos.ne', (show vdcD j + 1 ≠ 0 by linarith)]
        rw [heq1, ← Real.rpow_add hlam]
        have hexp_le : 1 / (vdcK (j + 1) * (vdcD j + 1)) + -(1 / vdcD (j + 1)) ≤ 0 := by
          rw [hD_succ]
          have hK2 : 2 ≤ vdcK (j + 1) := by linarith
          have hle : 2 * (vdcD j + 1) ≤ vdcK (j + 1) * (vdcD j + 1) := by nlinarith
          have hdiv := one_div_le_one_div_of_le (show 0 < 2 * (vdcD j + 1) by linarith) hle
          linarith
        calc (1 : ℝ) = lam ^ (0 : ℝ) := (Real.rpow_zero lam).symm
          _ ≤ lam ^ (1 / (vdcK (j + 1) * (vdcD j + 1)) + -(1 / vdcD (j + 1))) :=
              Real.rpow_le_rpow_of_exponent_ge hlam hlam_lt1.le hexp_le
      have hprod_ge : 1 / 2 ≤ N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) := by
        have hmul : (2 * X) ^ (-(1 / vdcK (j + 1))) =
            (2 : ℝ) ^ (-(1 / vdcK (j + 1))) * X ^ (-(1 / vdcK (j + 1))) :=
          Real.mul_rpow (by norm_num) (by linarith)
        have h1 : (2 : ℝ) ^ (-(1 / vdcK (j + 1))) *
            (X ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1)))) ≤
            N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) := by
          rw [← mul_assoc, ← hmul]
          exact mul_le_mul_of_nonneg_right hNpow_ge (Real.rpow_nonneg hlam.le _)
        have h2 : (1 / 2 : ℝ) * 1 ≤ (2 : ℝ) ^ (-(1 / vdcK (j + 1))) *
            (X ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1)))) :=
          mul_le_mul h2pow hXpow (by norm_num) (Real.rpow_nonneg (by norm_num) _)
        linarith
      have hAN : 2 * N ≤ 16 * A * N := by nlinarith only [hA, hN_pos]
      have hsum_ge : 1 / 2 ≤ lam ^ (1 / vdcD (j + 1)) + N ^ (-(1 / vdcK (j + 1))) +
          N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) := by
        linarith only [ht1_nn, ht2_nn, hprod_ge]
      nlinarith only [htriv, hAN, hsum_ge, hN_pos]
    -- Case 3: X <= N / 2
    have hX_le : X ≤ N / 2 := le_of_not_gt hsmall
    have hN_ge3 : 3 ≤ b - a := by
      have : (2 : ℝ) < ((b - a : ℕ) : ℝ) := by dsimp [N] at hX_le; linarith
      have : 2 < b - a := by exact_mod_cast this
      omega
    set H : ℕ := Nat.ceil X
    have hH_ge2 : 2 ≤ H := by
      have : 1 < (H : ℝ) := lt_of_lt_of_le hX_gt1 (Nat.le_ceil X)
      have : 1 < H := by exact_mod_cast this
      omega
    have hH_geX : X ≤ (H : ℝ) := Nat.le_ceil X
    have hH_le2X : (H : ℝ) ≤ 2 * X := by
      have h1 : (H : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hH_leN : H ≤ b - a := by
      have : (H : ℝ) ≤ ((b - a : ℕ) : ℝ) := by dsimp [N] at hX_le; linarith
      exact_mod_cast this
    have hweyl := weyl_vdc_ineq (f := fun n => f (n : ℝ)) hab (by omega) hH_leN
    -- Bound each inner sum S_h using IH
    have hSh_bound : ∀ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ico a (b - h), e (f ((n + h : ℕ) : ℝ) - f (n : ℝ))‖ ≤
          16 * A * N *
            (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
              N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := by
      intro h hh
      rw [Finset.mem_Ico] at hh
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh.1
      have habh : a < b - h := by omega
      let g : ℝ → ℝ := fun t => f (t + (h : ℝ)) - f t
      have hgeq : ∀ n : ℕ, f ((n + h : ℕ) : ℝ) - f (n : ℝ) = g (n : ℝ) := fun n => by
        dsimp [g]; push_cast; rfl
      rw [Finset.sum_congr rfl fun n _ => by rw [hgeq n]]
      have hg_diff : ∀ m < j, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m g) x := by
        intro m hm x hx
        exact differentiableAt_iteratedDeriv_shift_sub hh_pos.le m
          (fun r hr => hdiff r (by omega)) x hx
      have hg_bd : ∀ x ∈ Set.Icc (a : ℝ) ((b - h : ℕ) : ℝ),
          (h : ℝ) * lam ≤ iteratedDeriv j g x ∧ iteratedDeriv j g x ≤ A * ((h : ℝ) * lam) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast ha1) hx.1
        rw [iteratedDeriv_shift_sub hh_pos.le j (fun r hr => hdiff r (by omega)) x hx_pos]
        have hsub : Set.Icc x (x + (h : ℝ)) ⊆ Set.Icc (a : ℝ) b := by
          intro t ht
          refine ⟨le_trans hx.1 ht.1, le_trans ht.2 ?_⟩
          have hbh : ((b - h : ℕ) : ℝ) + (h : ℝ) = (b : ℝ) := by
            exact_mod_cast (show b - h + h = b by omega)
          linarith [hx.2]
        have hmvt := deriv_bounds_of_second_deriv (f := iteratedDeriv j f)
          (u := x) (v := x + (h : ℝ)) (lo := lam) (hi := A * lam) (by linarith)
          (fun t ht => hdiff j (Nat.lt_succ_self j) t (lt_of_lt_of_le (by exact_mod_cast ha1) (hsub ht).1))
          (fun t ht => by rw [← iteratedDeriv_succ]; exact (hbd t (hsub ht)).1)
          (fun t ht => by rw [← iteratedDeriv_succ]; exact (hbd t (hsub ht)).2)
        have hdiff_eq : x + (h : ℝ) - x = (h : ℝ) := by ring
        rw [hdiff_eq] at hmvt
        exact ⟨by linarith [hmvt.1], by linarith [hmvt.2]⟩
      have hih := ih ha1 habh (mul_pos hh_pos hlam) hA hg_diff hg_bd
      set Nh : ℝ := ((b - h - a : ℕ) : ℝ)
      have hNh_pos : 0 < Nh := by dsimp [Nh]; exact_mod_cast (show 0 < b - h - a by omega)
      have hNh_le : Nh ≤ N := by dsimp [Nh, N]; exact_mod_cast (show b - h - a ≤ b - a by omega)
      have hNh_pow : Nh * Nh ^ (-(1 / vdcK j)) ≤ N * N ^ (-(1 / vdcK j)) := by
        have h1 : ∀ y : ℝ, 0 < y → y * y ^ (-(1 / vdcK j)) = y ^ (1 - 1 / vdcK j) := fun y hy => by
          calc y * y ^ (-(1 / vdcK j)) = y ^ (1 : ℝ) * y ^ (-(1 / vdcK j)) := by rw [Real.rpow_one]
            _ = y ^ (1 + -(1 / vdcK j)) := (Real.rpow_add hy _ _).symm
            _ = y ^ (1 - 1 / vdcK j) := by ring_nf
        rw [h1 Nh hNh_pos, h1 N hN_pos]
        have hexp_nn : 0 ≤ 1 - 1 / vdcK j := by
          have : 1 / vdcK j ≤ 1 := div_le_one_of_le₀ hK_ge1 hK_pos.le
          linarith
        exact Real.rpow_le_rpow hNh_pos.le hNh_le hexp_nn
      have hhl_nn1 : 0 ≤ ((h : ℝ) * lam) ^ (1 / vdcD j) := Real.rpow_nonneg (by positivity) _
      have hhl_nn2 : 0 ≤ ((h : ℝ) * lam) ^ (-(1 / vdcD j)) := Real.rpow_nonneg (by positivity) _
      have hstep1 : Nh * (((h : ℝ) * lam) ^ (1 / vdcD j) + Nh ^ (-(1 / vdcK j)) +
          Nh ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) ≤
          N * (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
          N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := by
        have ha' : Nh * ((h : ℝ) * lam) ^ (1 / vdcD j) ≤ N * ((h : ℝ) * lam) ^ (1 / vdcD j) :=
          mul_le_mul_of_nonneg_right hNh_le hhl_nn1
        have hc' : (Nh * Nh ^ (-(1 / vdcK j))) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)) ≤
            (N * N ^ (-(1 / vdcK j))) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)) :=
          mul_le_mul_of_nonneg_right hNh_pow hhl_nn2
        linarith
      have h16A_nn : 0 ≤ 16 * A := by positivity
      calc ‖∑ n ∈ Finset.Ico a (b - h), e (g (n : ℝ))‖
          ≤ 16 * A * Nh * (((h : ℝ) * lam) ^ (1 / vdcD j) + Nh ^ (-(1 / vdcK j)) +
              Nh ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := hih
        _ = (16 * A) * (Nh * (((h : ℝ) * lam) ^ (1 / vdcD j) + Nh ^ (-(1 / vdcK j)) +
              Nh ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)))) := by ring
        _ ≤ (16 * A) * (N * (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
              N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)))) :=
            mul_le_mul_of_nonneg_left hstep1 h16A_nn
        _ = 16 * A * N * (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
              N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := by ring
    -- Sum hSh_bound over h in Ico 1 H
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hsum_h : ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ico a (b - h), e (f ((n + h : ℕ) : ℝ) - f (n : ℝ))‖ ≤
        16 * A * N *
          ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) +
           (H : ℝ) * N ^ (-(1 / vdcK j)) +
           2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
      have hcard_Ico : ((Finset.Ico 1 H).card : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (show (Finset.Ico 1 H).card ≤ H by simp)
      have hs1 : ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) * lam) ^ (1 / vdcD j) ≤
          (H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) := by
        calc ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) * lam) ^ (1 / vdcD j)
            ≤ ∑ _h ∈ Finset.Ico 1 H, ((H : ℝ) * lam) ^ (1 / vdcD j) := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hle : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hh).2.le
              exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
          _ = ((Finset.Ico 1 H).card : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) := by simp
          _ ≤ (H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) :=
              mul_le_mul_of_nonneg_right hcard_Ico (Real.rpow_nonneg (by positivity) _)
      have hs2 : ∑ _h ∈ Finset.Ico 1 H, N ^ (-(1 / vdcK j)) ≤ (H : ℝ) * N ^ (-(1 / vdcK j)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_Ico (Real.rpow_nonneg hN_pos.le _)
      have hs3 : ∑ h ∈ Finset.Ico 1 H, N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)) ≤
          2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) := by
        have hfac : ∀ h ∈ Finset.Ico 1 H,
            N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)) =
              (N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) * (h : ℝ) ^ (-(1 / vdcD j)) := fun h _ => by
          rw [Real.mul_rpow (Nat.cast_nonneg h) hlam.le]; ring
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
        have hsr := sum_rpow_neg_le H (show 0 < 1 / vdcD j by positivity)
          (show 1 / vdcD j ≤ 1 / 2 by exact one_div_le_one_div_of_le (by norm_num) hD_ge2)
        have hnn : 0 ≤ N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) :=
          mul_nonneg (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hlam.le _)
        have hmul := mul_le_mul_of_nonneg_left hsr hnn
        linarith
      calc ∑ h ∈ Finset.Ico 1 H,
              ‖∑ n ∈ Finset.Ico a (b - h), e (f ((n + h : ℕ) : ℝ) - f (n : ℝ))‖
          ≤ ∑ h ∈ Finset.Ico 1 H, 16 * A * N *
              (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
                N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) :=
            Finset.sum_le_sum hSh_bound
        _ = 16 * A * N *
              (∑ h ∈ Finset.Ico 1 H, ((h : ℝ) * lam) ^ (1 / vdcD j) +
               ∑ _h ∈ Finset.Ico 1 H, N ^ (-(1 / vdcK j)) +
               ∑ h ∈ Finset.Ico 1 H, N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 16 * A * N *
              ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) +
               (H : ℝ) * N ^ (-(1 / vdcK j)) +
               2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    -- Relate the H-terms to the squares of the (j+1)-terms
    set t1 := lam ^ (1 / vdcD (j + 1))
    set t2 := N ^ (-(1 / vdcK (j + 1)))
    set t3 := N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1)))
    have ht1_sq : t1 ^ 2 = lam ^ (1 / (vdcD j + 1)) := by
      dsimp [t1]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le, hD_succ]
      congr 1; push_cast; field_simp [(show vdcD j + 1 ≠ 0 by linarith)]
    have ht2_sq : t2 ^ 2 = N ^ (-(1 / vdcK j)) := by
      dsimp [t2]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le, hK_succ]
      congr 1; push_cast; field_simp [hK_pos.ne']
    have ht3_sq : t3 ^ 2 = N ^ (-(1 / vdcK j)) * lam ^ (-(1 / (vdcD j + 1))) := by
      dsimp [t3]
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le, hK_succ, hD_succ]
      congr 1
      · congr 1; push_cast; field_simp [hK_pos.ne']
      · congr 1; push_cast; field_simp [(show vdcD j + 1 ≠ 0 by linarith)]
    have hHinv_le : (H : ℝ)⁻¹ ≤ t1 ^ 2 := by
      rw [ht1_sq]
      calc (H : ℝ)⁻¹ ≤ X⁻¹ := inv_anti₀ (by linarith) hH_geX
        _ = lam ^ (1 / (vdcD j + 1)) := by
            dsimp [X]; rw [← Real.rpow_neg hlam.le, neg_neg]
    have hHlam_le : ((H : ℝ) * lam) ^ (1 / vdcD j) ≤ 2 * t1 ^ 2 := by
      rw [ht1_sq]
      have h1 : (H : ℝ) * lam ≤ 2 * (X * lam) := by
        have := mul_le_mul_of_nonneg_right hH_le2X hlam.le
        linarith only [this]
      have hXlam : X * lam = lam ^ (vdcD j / (vdcD j + 1)) := by
        dsimp [X]
        calc lam ^ (-(1 / (vdcD j + 1))) * lam
            = lam ^ (-(1 / (vdcD j + 1))) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = lam ^ (-(1 / (vdcD j + 1)) + 1) := (Real.rpow_add hlam _ _).symm
          _ = lam ^ (vdcD j / (vdcD j + 1)) := by
              congr 1; field_simp [(show vdcD j + 1 ≠ 0 by linarith)]; ring
      have h2pow : (2 : ℝ) ^ (1 / vdcD j) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / vdcD j) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by linarith) hD_pos.le)
          _ = 2 := Real.rpow_one 2
      calc ((H : ℝ) * lam) ^ (1 / vdcD j)
          ≤ (2 * (X * lam)) ^ (1 / vdcD j) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = (2 : ℝ) ^ (1 / vdcD j) * (X * lam) ^ (1 / vdcD j) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (X * lam) ^ (1 / vdcD j) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by positivity) _)
        _ = 2 * lam ^ (1 / (vdcD j + 1)) := by
            rw [hXlam, ← Real.rpow_mul hlam.le]
            congr 2; field_simp [hD_pos.ne', (show vdcD j + 1 ≠ 0 by linarith)]
    have hHlam_neg_le : (H : ℝ) ^ (-(1 / vdcD j)) * lam ^ (-(1 / vdcD j)) ≤
        lam ^ (-(1 / (vdcD j + 1))) := by
      have h1 : (H : ℝ) ^ (-(1 / vdcD j)) ≤ X ^ (-(1 / vdcD j)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hH_geX (neg_nonpos.mpr (by positivity))
      have h2 : X ^ (-(1 / vdcD j)) * lam ^ (-(1 / vdcD j)) = lam ^ (-(1 / (vdcD j + 1))) := by
        dsimp [X]
        rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
        congr 1; field_simp [hD_pos.ne', (show vdcD j + 1 ≠ 0 by linarith)]; ring
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlam.le _)) h2.le
    have hHdiv : (H : ℝ) ^ (1 - 1 / vdcD j) / (H : ℝ) = (H : ℝ) ^ (-(1 / vdcD j)) := by
      calc (H : ℝ) ^ (1 - 1 / vdcD j) / (H : ℝ)
          = (H : ℝ) ^ (1 - 1 / vdcD j) * (H : ℝ) ^ (-(1 : ℝ)) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
        _ = (H : ℝ) ^ ((1 - 1 / vdcD j) + -(1 : ℝ)) := (Real.rpow_add hH_pos _ _).symm
        _ = (H : ℝ) ^ (-(1 / vdcD j)) := by congr 1; ring
    have hsq_bound : ‖∑ n ∈ Finset.Ico a b, e (f (n : ℝ))‖ ^ 2 ≤
        (16 * A * N * (t1 + t2 + t3)) ^ 2 := by
      have hstepA : ‖∑ n ∈ Finset.Ico a b, e (f (n : ℝ))‖ ^ 2 ≤
          2 * N ^ 2 * (H : ℝ)⁻¹ +
          64 * A * N ^ 2 *
            (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
             2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
        have h1 : (2 * N / (H : ℝ)) * (N + 2 * ∑ h ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ico a (b - h), e (f ((n + h : ℕ) : ℝ) - f (n : ℝ))‖) ≤
            (2 * N / (H : ℝ)) * (N + 2 * (16 * A * N *
              ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) +
               (H : ℝ) * N ^ (-(1 / vdcK j)) +
               2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hsum_h]
        have h2 : (2 * N / (H : ℝ)) * (N + 2 * (16 * A * N *
              ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) +
               (H : ℝ) * N ^ (-(1 / vdcK j)) +
               2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))))) =
            2 * N ^ 2 * (H : ℝ)⁻¹ +
            64 * A * N ^ 2 *
              (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
               2 * ((H : ℝ) ^ (1 - 1 / vdcD j) / (H : ℝ)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
          field_simp [hH_pos.ne']; ring
        rw [h2, hHdiv] at h1
        exact le_trans hweyl h1
      have hstepB : 2 * N ^ 2 * (H : ℝ)⁻¹ +
          64 * A * N ^ 2 *
            (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
             2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) ≤
          130 * A ^ 2 * N ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by
        have hA2 : A ≤ A ^ 2 := by nlinarith only [hA]
        have h1leA2 : 1 ≤ A ^ 2 := by nlinarith only [hA]
        have h3term : (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) ≤ t3 ^ 2 := by
          rw [ht3_sq]
          have : (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) =
              N ^ (-(1 / vdcK j)) * ((H : ℝ) ^ (-(1 / vdcD j)) * lam ^ (-(1 / vdcD j))) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hHlam_neg_le (Real.rpow_nonneg hN_pos.le _)
        have hpart1 : 2 * N ^ 2 * (H : ℝ)⁻¹ ≤ 2 * A ^ 2 * N ^ 2 * t1 ^ 2 := by
          have h1 : 2 * N ^ 2 * (H : ℝ)⁻¹ ≤ 2 * N ^ 2 * t1 ^ 2 :=
            mul_le_mul_of_nonneg_left hHinv_le (by positivity)
          have h2 : 2 * N ^ 2 * t1 ^ 2 ≤ 2 * A ^ 2 * N ^ 2 * t1 ^ 2 := by
            have : 0 ≤ 2 * N ^ 2 * t1 ^ 2 := by positivity
            nlinarith only [h1leA2, this]
          linarith only [h1, h2]
        have hpart2 : 64 * A * N ^ 2 *
            (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
             2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) ≤
            128 * A ^ 2 * N ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by
          have hinner : ((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
              2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) ≤
              2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by
            have ht2sq : 0 ≤ t2 ^ 2 := sq_nonneg t2
            linarith only [hHlam_le, h3term, ht2_sq, ht2sq]
          have hAN : 64 * A * N ^ 2 ≤ 64 * A ^ 2 * N ^ 2 := by
            have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
            nlinarith only [hA2, hN2]
          have hnn_sum : 0 ≤ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by positivity
          calc 64 * A * N ^ 2 * (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
                2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)))
              ≤ 64 * A * N ^ 2 * (2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2)) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ ≤ 64 * A ^ 2 * N ^ 2 * (2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2)) :=
                mul_le_mul_of_nonneg_right hAN hnn_sum
            _ = 128 * A ^ 2 * N ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by ring
        have hp2 : 0 ≤ A ^ 2 * N ^ 2 * t2 ^ 2 := by positivity
        have hp3 : 0 ≤ A ^ 2 * N ^ 2 * t3 ^ 2 := by positivity
        linarith only [hpart1, hpart2, hp2, hp3]
      have hstepC : 130 * A ^ 2 * N ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) ≤
          (16 * A * N * (t1 + t2 + t3)) ^ 2 := by
        have hcross : t1 ^ 2 + t2 ^ 2 + t3 ^ 2 ≤ (t1 + t2 + t3) ^ 2 := by
          nlinarith only [ht1_nn, ht2_nn, ht3_nn]
        have hAN2 : 0 ≤ A ^ 2 * N ^ 2 := by positivity
        have h1 : 130 * (A ^ 2 * N ^ 2) * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) ≤
            130 * (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
        have h2 : 130 * (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 ≤
            256 * (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 := by
          have : 0 ≤ (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 := by positivity
          linarith only [this]
        have heq : (16 * A * N * (t1 + t2 + t3)) ^ 2 =
            256 * (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 := by ring
        linarith only [h1, h2, heq]
      exact le_trans hstepA (le_trans hstepB hstepC)
    have hrhs_nn : 0 ≤ 16 * A * N * (t1 + t2 + t3) := by positivity
    nlinarith only [hsq_bound, hrhs_nn, norm_nonneg (∑ n ∈ Finset.Ico a b, e (f (n : ℝ)))]

/- Specialization to `f(x) = c / x` -/

private lemma iteratedDeriv_inv_div (c : ℝ) : ∀ k : ℕ, ∀ x : ℝ, x ≠ 0 →
    iteratedDeriv k (fun t : ℝ => c / t) x =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * c / x ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hnhds : {t : ℝ | t ≠ 0} ∈ nhds x := isOpen_ne.mem_nhds hx
    have hfeq : iteratedDeriv k (fun t : ℝ => c / t) =ᶠ[nhds x]
        fun t : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * c / t ^ (k + 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨{t : ℝ | t ≠ 0}, hnhds, fun t ht => ih t ht⟩
    rw [hfeq.deriv_eq]
    have hpow : HasDerivAt (fun t : ℝ => (t ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℝ) * x ^ k) / (x ^ (k + 1)) ^ 2) x :=
      (hasDerivAt_pow (k + 1) x).inv (pow_ne_zero _ hx)
    have hmul : HasDerivAt (fun t : ℝ => ((-1 : ℝ) ^ k * (k.factorial : ℝ) * c) * (t ^ (k + 1))⁻¹)
        (((-1 : ℝ) ^ k * (k.factorial : ℝ) * c) * (-(((k + 1 : ℕ) : ℝ) * x ^ k) / (x ^ (k + 1)) ^ 2)) x :=
      hpow.const_mul _
    have hdiv_eq : (fun t : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * c / t ^ (k + 1)) =
        (fun t : ℝ => ((-1 : ℝ) ^ k * (k.factorial : ℝ) * c) * (t ^ (k + 1))⁻¹) := by
      ext t; rw [div_eq_mul_inv]
    rw [hdiv_eq, hmul.deriv, Nat.factorial_succ]
    push_cast
    field_simp [hx]
    ring

private lemma iteratedDeriv_neg_const_mul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => c * f t) x = c * iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfeq : iteratedDeriv k (fun t : ℝ => c * f t) = fun t => c * iteratedDeriv k f t :=
      funext ih
    rw [hfeq, deriv_const_mul_field]

private lemma inv_exp_sum_j1 {L a b : ℕ} {c : ℝ} (hL : 1 ≤ L) (hLa : L ≤ a) (_hab : a ≤ b)
    (hbL : b ≤ 2 * L) (hc : 0 < c) (hc_le : c / (L : ℝ) ^ 2 ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Ico a b, e (c / (n : ℝ))‖ ≤ 1 + 4 * (L : ℝ) ^ 2 / c := by
  rw [← norm_sum_e_neg]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlam : 0 < c / (4 * (L : ℝ) ^ 2) := by positivity
  have hcore := kusmin_landau_core (a := a) (b := b) (f := fun n => -(c / (n : ℝ))) hlam
    (by
      right
      intro n hna hnb
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn3 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have h1 : -(c / ((n + 2 : ℕ) : ℝ)) - -(c / ((n + 1 : ℕ) : ℝ)) =
          c / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn2.ne', hn3.ne']; ring
      have h2 : -(c / ((n + 1 : ℕ) : ℝ)) - -(c / (n : ℝ)) =
          c / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1.ne', hn2.ne']; ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_left hc.le (mul_pos hn1 hn2)
        (by push_cast; nlinarith))
    (by
      intro n hna hnb
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h2 : -(c / ((n + 1 : ℕ) : ℝ)) - -(c / (n : ℝ)) =
          c / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1.ne', hn2.ne']; ring
      rw [h2]
      have hprod : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by
        have hna' : (n : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (show n ≤ 2 * L by omega)
        have hnb' : ((n + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * L by omega)
        nlinarith
      exact div_le_div_of_nonneg_left hc.le (mul_pos hn1 hn2) hprod)
    (by
      intro n hna hnb
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h2 : -(c / ((n + 1 : ℕ) : ℝ)) - -(c / (n : ℝ)) =
          c / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1.ne', hn2.ne']; ring
      rw [h2]
      have hprod : (L : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        have hna' : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show L ≤ n by omega)
        have hnb' : (L : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ n + 1 by omega)
        nlinarith
      exact le_trans (div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hLpos) hprod) hc_le)
  have heq : 1 / (c / (4 * (L : ℝ) ^ 2)) = 4 * (L : ℝ) ^ 2 / c := by field_simp [hc.ne']
  rwa [heq] at hcore

private lemma inv_exp_sum_L (j : ℕ) (hj : 2 ≤ j) {L a b : ℕ} {c : ℝ}
    (hL : 1 ≤ L) (hLa : L ≤ a) (hab : a ≤ b) (hbL : b ≤ 2 * L) (hc : 0 < c) :
    let X := c / (L : ℝ) ^ (j + 1)
    let Cj : ℝ := 16 * (2 : ℝ) ^ (j + 1) *
      ((j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j))
    ‖∑ n ∈ Finset.Ico a b, e (c / (n : ℝ))‖ ≤
      Cj * (L : ℝ) *
        (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
          (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
  dsimp only
  set X : ℝ := c / (L : ℝ) ^ (j + 1)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hX_pos : 0 < X := by positivity
  have hD_pos : 0 < vdcD j := by
    unfold vdcD
    have : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    linarith
  have hK_ge1 : 1 ≤ vdcK j := by unfold vdcK; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK_pos : 0 < vdcK j := by linarith
  by_cases heq : a = b
  · subst heq; simp; positivity
  have hlt : a < b := lt_of_le_of_ne hab heq
  set sgn : ℝ := (-1 : ℝ) ^ j
  let f : ℝ → ℝ := fun t => sgn * (c / t)
  have hnorm_eq : ‖∑ n ∈ Finset.Ico a b, e (c / (n : ℝ))‖ = ‖∑ n ∈ Finset.Ico a b, e (f (n : ℝ))‖ := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hs : sgn = 1 := by dsimp [sgn]; rw [show m + m = 2 * m by omega, pow_mul]; norm_num
      congr 1; refine Finset.sum_congr rfl fun n _ => by dsimp [f]; rw [hs, one_mul]
    · have hs : sgn = -1 := by dsimp [sgn]; rw [pow_succ, pow_mul]; norm_num
      rw [← norm_sum_e_neg]
      congr 1; refine Finset.sum_congr rfl fun n _ => by dsimp [f]; rw [hs]; ring_nf
  rw [hnorm_eq]
  set lam : ℝ := (j.factorial : ℝ) * c / (2 * (L : ℝ)) ^ (j + 1)
  set A : ℝ := (2 : ℝ) ^ (j + 1)
  have hlam_pos : 0 < lam := by positivity
  have hA_ge1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hf_diff : ∀ m < j, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m f) x := by
    intro m _ x hx
    have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
    have hfeq : iteratedDeriv m f =ᶠ[nhds x]
        fun t : ℝ => (sgn * (-1 : ℝ) ^ m * (m.factorial : ℝ) * c) * (t ^ (m + 1))⁻¹ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, hnhds, fun t ht => by
        dsimp [f]
        rw [iteratedDeriv_neg_const_mul, iteratedDeriv_inv_div c m t ht.ne']
        ring⟩
    refine hfeq.differentiableAt_iff.mpr ?_
    exact ((differentiableAt_id.pow (m + 1)).inv (pow_ne_zero _ hx.ne')).const_mul _
  have hf_bd : ∀ x ∈ Set.Icc (a : ℝ) b, lam ≤ iteratedDeriv j f x ∧ iteratedDeriv j f x ≤ A * lam := by
    intro x hx
    have hx_geL : (L : ℝ) ≤ x := le_trans (by exact_mod_cast hLa) hx.1
    have hx_le2L : x ≤ 2 * (L : ℝ) := le_trans hx.2 (by exact_mod_cast hbL)
    have hx_pos : 0 < x := lt_of_lt_of_le hL_pos hx_geL
    have hd_eq : iteratedDeriv j f x = (j.factorial : ℝ) * c / x ^ (j + 1) := by
      dsimp [f]
      rw [iteratedDeriv_neg_const_mul, iteratedDeriv_inv_div c j x hx_pos.ne']
      have hsq : sgn * (-1 : ℝ) ^ j = 1 := by
        dsimp [sgn]; rw [← mul_pow]; norm_num
      calc sgn * ((-1 : ℝ) ^ j * (j.factorial : ℝ) * c / x ^ (j + 1))
          = (sgn * (-1 : ℝ) ^ j) * ((j.factorial : ℝ) * c / x ^ (j + 1)) := by ring
        _ = (j.factorial : ℝ) * c / x ^ (j + 1) := by rw [hsq, one_mul]
    rw [hd_eq]
    have hAlam : A * lam = (j.factorial : ℝ) * c / (L : ℝ) ^ (j + 1) := by
      dsimp [A, lam]; rw [mul_pow]; field_simp [hL_pos.ne']
    rw [hAlam]
    constructor
    · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hx_pos _)
        (pow_le_pow_left₀ hx_pos.le hx_le2L _)
    · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hL_pos _)
        (pow_le_pow_left₀ hL_pos.le hx_geL _)
  have hvdc := vdc_kth_deriv j hj (by omega) hlt hlam_pos hA_ge1 hf_diff hf_bd
  set N : ℝ := ((b - a : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < b - a by omega)
  have hN_leL : N ≤ (L : ℝ) := by dsimp [N]; exact_mod_cast (show b - a ≤ L by omega)
  have hN_pow : N * N ^ (-(1 / vdcK j)) ≤ (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by
    have h1 : ∀ y : ℝ, 0 < y → y * y ^ (-(1 / vdcK j)) = y ^ (1 - 1 / vdcK j) := fun y hy => by
      calc y * y ^ (-(1 / vdcK j)) = y ^ (1 : ℝ) * y ^ (-(1 / vdcK j)) := by rw [Real.rpow_one]
        _ = y ^ (1 + -(1 / vdcK j)) := (Real.rpow_add hy _ _).symm
        _ = y ^ (1 - 1 / vdcK j) := by ring_nf
    rw [h1 N hN_pos, h1 (L : ℝ) hL_pos]
    have hexp_nn : 0 ≤ 1 - 1 / vdcK j := by
      have : 1 / vdcK j ≤ 1 := div_le_one_of_le₀ hK_ge1 hK_pos.le
      linarith
    exact Real.rpow_le_rpow hN_pos.le hN_leL hexp_nn
  have hlam_eq : lam = ((j.factorial : ℝ) / (2 : ℝ) ^ (j + 1)) * X := by
    dsimp [lam, X]; rw [mul_pow]; field_simp [hL_pos.ne']
  have hfac_ge1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  set M : ℝ := (j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j)
  have hM_ge1 : 1 ≤ M := by
    have h1 : 1 ≤ (j.factorial : ℝ) ^ (1 / vdcD j) := Real.one_le_rpow hfac_ge1 (by positivity)
    have h2 : 0 ≤ (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j) := Real.rpow_nonneg (by norm_num) _
    linarith
  have hlam_p1 : lam ^ (1 / vdcD j) ≤ M * X ^ (1 / vdcD j) := by
    have hle : lam ≤ (j.factorial : ℝ) * X := by
      rw [hlam_eq]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      have hdiv : (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) ≤ (j.factorial : ℝ) :=
        div_le_self (by positivity) h2ge1
      exact mul_le_mul_of_nonneg_right hdiv hX_pos.le
    calc lam ^ (1 / vdcD j) ≤ ((j.factorial : ℝ) * X) ^ (1 / vdcD j) :=
          Real.rpow_le_rpow hlam_pos.le hle (by positivity)
      _ = (j.factorial : ℝ) ^ (1 / vdcD j) * X ^ (1 / vdcD j) :=
          Real.mul_rpow (by positivity) hX_pos.le
      _ ≤ M * X ^ (1 / vdcD j) := by
          have : 0 ≤ (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j) := Real.rpow_nonneg (by norm_num) _
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX_pos.le _)
  have hlam_p2 : lam ^ (-(1 / vdcD j)) ≤ M * X ^ (-(1 / vdcD j)) := by
    have hge : ((2 : ℝ) ^ (j + 1))⁻¹ * X ≤ lam := by
      rw [hlam_eq]
      have h1 : ((2 : ℝ) ^ (j + 1))⁻¹ ≤ (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hfac_ge1 (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hX_pos.le
    calc lam ^ (-(1 / vdcD j))
        ≤ (((2 : ℝ) ^ (j + 1))⁻¹ * X) ^ (-(1 / vdcD j)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.mpr (by positivity))
      _ = (((2 : ℝ) ^ (j + 1))⁻¹) ^ (-(1 / vdcD j)) * X ^ (-(1 / vdcD j)) :=
          Real.mul_rpow (by positivity) hX_pos.le
      _ = (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j) * X ^ (-(1 / vdcD j)) := by
          congr 1
          rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
            ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
      _ ≤ M * X ^ (-(1 / vdcD j)) := by
          have : 0 ≤ (j.factorial : ℝ) ^ (1 / vdcD j) := Real.rpow_nonneg (by positivity) _
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX_pos.le _)
  have hstep1 : N * (lam ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
      N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) ≤
      M * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
    have ha1 : N * lam ^ (1 / vdcD j) ≤ M * (L : ℝ) * X ^ (1 / vdcD j) := by
      calc N * lam ^ (1 / vdcD j) ≤ (L : ℝ) * (M * X ^ (1 / vdcD j)) :=
            mul_le_mul hN_leL hlam_p1 (Real.rpow_nonneg hlam_pos.le _) hL_pos.le
        _ = M * (L : ℝ) * X ^ (1 / vdcD j) := by ring
    have ha2 : N * N ^ (-(1 / vdcK j)) ≤ M * (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by
      have : 0 ≤ (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by positivity
      calc N * N ^ (-(1 / vdcK j)) ≤ 1 * ((L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j))) := by linarith
        _ ≤ M * ((L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j))) := mul_le_mul_of_nonneg_right hM_ge1 this
        _ = M * (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by ring
    have ha3 : N * (N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) ≤
        M * (L : ℝ) * ((L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
      calc N * (N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)))
          = (N * N ^ (-(1 / vdcK j))) * lam ^ (-(1 / vdcD j)) := by ring
        _ ≤ ((L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j))) * (M * X ^ (-(1 / vdcD j))) :=
            mul_le_mul hN_pow hlam_p2 (Real.rpow_nonneg hlam_pos.le _) (by positivity)
        _ = M * (L : ℝ) * ((L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by ring
    linarith
  calc ‖∑ n ∈ Finset.Ico a b, e (f (n : ℝ))‖
      ≤ 16 * A * N * (lam ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
          N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := hvdc
    _ = (16 * A) * (N * (lam ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
          N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)))) := by ring
    _ ≤ (16 * A) * (M * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
          (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j)))) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = 16 * A * M * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
          (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by ring

/- ### Section 4: Universal Exponential Sum Bound, Vaughan's Identity, and Prime Sums -/

private lemma inv_exp_sum_Ioc_L (j : ℕ) (hj : 2 ≤ j) {L a b : ℕ} {c : ℝ}
    (hL : 1 ≤ L) (hLa : L ≤ a) (hab : a ≤ b) (hbL : b ≤ 2 * L + 4) (hc : 0 < c) :
    let X := c / (L : ℝ) ^ (j + 1)
    let Cj : ℝ := 16 * (2 : ℝ) ^ (j + 1) *
      ((j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j)) + 5
    ‖∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ))‖ ≤
      Cj * (L : ℝ) *
        (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
          (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
  dsimp only
  set X : ℝ := c / (L : ℝ) ^ (j + 1)
  set C0 : ℝ := 16 * (2 : ℝ) ^ (j + 1) *
      ((j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hK_ge1 : 1 ≤ vdcK j := by unfold vdcK; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK_pos : 0 < vdcK j := by linarith
  have hLterm_ge1 : (1 : ℝ) ≤ (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by
    have heq : (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) = (L : ℝ) ^ (1 - 1 / vdcK j) := by
      calc (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j))
          = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by rw [Real.rpow_one]
        _ = (L : ℝ) ^ (1 + -(1 / vdcK j)) := (Real.rpow_add hL_pos _ _).symm
        _ = (L : ℝ) ^ (1 - 1 / vdcK j) := by ring_nf
    rw [heq]
    exact Real.one_le_rpow hL_ge1 (by
      have : 1 / vdcK j ≤ 1 := div_le_one_of_le₀ hK_ge1 hK_pos.le
      linarith)
  have hX_nn : 0 ≤ X ^ (1 / vdcD j) := Real.rpow_nonneg (by positivity) _
  have hLX_nn : 0 ≤ (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j)) :=
    mul_nonneg (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg (by positivity) _)
  let s1 := (Finset.Ioc a b).filter (fun n => n < 2 * L)
  let s2 := (Finset.Ioc a b).filter (fun n => ¬ (n < 2 * L))
  have hsplit : ∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ)) =
      ∑ n ∈ s1, e (c / (n : ℝ)) + ∑ n ∈ s2, e (c / (n : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hs2_card : s2.card ≤ 5 := by
    have hsub : s2 ⊆ Finset.Icc (2 * L) (2 * L + 4) := fun n hn => by
      simp only [s2, Finset.mem_filter, Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]; omega
    have h1 := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at h1; omega
  have hs2_norm : ‖∑ n ∈ s2, e (c / (n : ℝ))‖ ≤ 5 := by
    calc ‖∑ n ∈ s2, e (c / (n : ℝ))‖
        ≤ ∑ n ∈ s2, ‖e (c / (n : ℝ))‖ := norm_sum_le _ _
      _ = (s2.card : ℝ) := by simp [norm_e]
      _ ≤ 5 := by exact_mod_cast hs2_card
  have hs1_norm : ‖∑ n ∈ s1, e (c / (n : ℝ))‖ ≤
      C0 * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
    by_cases hle : a + 1 ≤ min (b + 1) (2 * L)
    · have hs1_eq : s1 = Finset.Ico (a + 1) (min (b + 1) (2 * L)) := by
        ext n; simp only [s1, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]; omega
      rw [hs1_eq]
      exact inv_exp_sum_L j hj hL (by omega) hle (min_le_right _ _) hc
    · have hs1_empty : s1 = ∅ := by
        ext n; simp only [s1, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [hs1_empty, Finset.sum_empty, norm_zero]
      have hC0_nn : 0 ≤ C0 := by positivity
      have hL2_nn : 0 ≤ (L : ℝ) ^ (-(1 / vdcK j)) := Real.rpow_nonneg hL_pos.le _
      positivity
  have h5_le : (5 : ℝ) ≤ 5 * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
      (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
    have : 5 * (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) ≥ 5 := by nlinarith only [hLterm_ge1]
    nlinarith only [this, hL_pos, hX_nn, hLX_nn]
  have htri := norm_add_le (∑ n ∈ s1, e (c / (n : ℝ))) (∑ n ∈ s2, e (c / (n : ℝ)))
  rw [hsplit]
  have hrhs : (C0 + 5) * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
      (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) =
      C0 * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) +
      5 * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by ring
  linarith only [htri, hs1_norm, hs2_norm, h5_le, hrhs]

private lemma inv_exp_sum_universal :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by
  let Cj : ℕ → ℝ := fun j => 16 * (2 : ℝ) ^ (j + 1) *
    ((j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j)) + 5
  let C0 : ℝ := 3 * max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5))
  have hC0_pos : 0 < C0 := by
    have : 0 < Cj 2 := by dsimp [Cj]; positivity
    have : Cj 2 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    dsimp [C0]; linarith
  refine ⟨C0, hC0_pos, fun {L a b c} hL hLa hab hbL hclo hchi => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) hclo
  have hL39 : (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) = (L : ℝ) ^ (39 / 40 : ℝ) := by
    calc (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ))
        = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by rw [Real.rpow_one]
      _ = (L : ℝ) ^ (1 + -(1 / 40 : ℝ)) := (Real.rpow_add hL_pos _ _).symm
      _ = (L : ℝ) ^ (39 / 40 : ℝ) := by norm_num
  have hstep : ∀ j : ℕ, 2 ≤ j → Cj j ≤ C0 / 3 →
      ∀ r1 r2 : ℝ, (L : ℝ) ^ r1 ≤ c → c ≤ (L : ℝ) ^ r2 →
      (r2 - (j + 1 : ℝ)) / vdcD j ≤ -(1 / 40 : ℝ) →
      -(1 / vdcK j) ≤ -(1 / 40 : ℝ) →
      -(1 / vdcK j) - (r1 - (j + 1 : ℝ)) / vdcD j ≤ -(1 / 40 : ℝ) →
      ‖∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by
    intro j hj hCj r1 r2 hr1 hr2 he1 he2 he3
    have hD_pos : 0 < vdcD j := by
      unfold vdcD
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    have hv := inv_exp_sum_Ioc_L j hj hL hLa hab hbL hc_pos
    set X : ℝ := c / (L : ℝ) ^ (j + 1)
    have hX_pos : 0 < X := by positivity
    have hX_hi : X ≤ (L : ℝ) ^ (r2 - (j + 1 : ℝ)) := by
      dsimp [X]
      rw [Real.rpow_sub hL_pos, Real.rpow_add_one hL_pos.ne', Real.rpow_natCast]
      have : (L : ℝ) ^ (j + 1) = (L : ℝ) ^ j * (L : ℝ) := by rw [pow_succ]
      rw [this]
      exact div_le_div_of_nonneg_right hr2 (by positivity)
    have hX_lo : (L : ℝ) ^ (r1 - (j + 1 : ℝ)) ≤ X := by
      dsimp [X]
      rw [Real.rpow_sub hL_pos, Real.rpow_add_one hL_pos.ne', Real.rpow_natCast]
      have : (L : ℝ) ^ (j + 1) = (L : ℝ) ^ j * (L : ℝ) := by rw [pow_succ]
      rw [this]
      exact div_le_div_of_nonneg_right hr1 (by positivity)
    have ht1 : X ^ (1 / vdcD j) ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      calc X ^ (1 / vdcD j) ≤ ((L : ℝ) ^ (r2 - (j + 1 : ℝ))) ^ (1 / vdcD j) :=
            Real.rpow_le_rpow hX_pos.le hX_hi (by positivity)
        _ = (L : ℝ) ^ ((r2 - (j + 1 : ℝ)) / vdcD j) := by
            rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
        _ ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL_ge1 he1
    have ht2 : (L : ℝ) ^ (-(1 / vdcK j)) ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 he2
    have ht3 : (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j)) ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      have h1 : X ^ (-(1 / vdcD j)) ≤ ((L : ℝ) ^ (r1 - (j + 1 : ℝ))) ^ (-(1 / vdcD j)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL_pos _) hX_lo (neg_nonpos.mpr (by positivity))
      calc (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))
          ≤ (L : ℝ) ^ (-(1 / vdcK j)) * ((L : ℝ) ^ (r1 - (j + 1 : ℝ))) ^ (-(1 / vdcD j)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL_pos.le _)
        _ = (L : ℝ) ^ (-(1 / vdcK j) - (r1 - (j + 1 : ℝ)) / vdcD j) := by
            rw [← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; congr 1; ring
        _ ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL_ge1 he3
    have hsum3 : X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j)) ≤ 3 * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      linarith only [ht1, ht2, ht3]
    have hCj_nn : 0 ≤ Cj j := by dsimp [Cj]; positivity
    calc ‖∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ))‖
        ≤ Cj j * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
            (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := hv
      _ ≤ (C0 / 3) * (L : ℝ) * (3 * (L : ℝ) ^ (-(1 / 40 : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left hsum3 (mul_nonneg hCj_nn hL_pos.le)
          have h2 : Cj j * (L : ℝ) * (3 * (L : ℝ) ^ (-(1 / 40 : ℝ))) ≤
              (C0 / 3) * (L : ℝ) * (3 * (L : ℝ) ^ (-(1 / 40 : ℝ))) := by
            have : 0 ≤ (L : ℝ) * (3 * (L : ℝ) ^ (-(1 / 40 : ℝ))) := by positivity
            nlinarith only [hCj, this]
          linarith only [h1, h2]
      _ = C0 * ((L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ))) := by ring
      _ = C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by rw [hL39]
  by_cases hc1 : c ≤ (L : ℝ) ^ (5 / 2 : ℝ)
  · apply hstep 2 (by norm_num) (by
      have : Cj 2 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      dsimp [C0]; linarith) (7 / 5) (5 / 2) hclo hc1
    · unfold vdcD; norm_num
    · unfold vdcK; norm_num
    · unfold vdcD vdcK; norm_num
  have hc1' : (L : ℝ) ^ (5 / 2 : ℝ) ≤ c := le_of_not_ge hc1
  by_cases hc2 : c ≤ (L : ℝ) ^ (13 / 4 : ℝ)
  · apply hstep 3 (by norm_num) (by
      have : Cj 3 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      dsimp [C0]; linarith) (5 / 2) (13 / 4) hc1' hc2
    · unfold vdcD; norm_num
    · unfold vdcK; norm_num
    · unfold vdcD vdcK; norm_num
  have hc2' : (L : ℝ) ^ (13 / 4 : ℝ) ≤ c := le_of_not_ge hc2
  by_cases hc3 : c ≤ (L : ℝ) ^ (17 / 4 : ℝ)
  · apply hstep 4 (by norm_num) (by
      have : Cj 4 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      dsimp [C0]; linarith) (13 / 4) (17 / 4) hc2' hc3
    · unfold vdcD; norm_num
    · unfold vdcK; norm_num
    · unfold vdcD vdcK; norm_num
  have hc3' : (L : ℝ) ^ (17 / 4 : ℝ) ≤ c := le_of_not_ge hc3
  apply hstep 5 (by norm_num) (by
    have : Cj 5 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp [C0]; linarith) (17 / 4) (21 / 4) hc3' hchi
  · unfold vdcD; norm_num
  · unfold vdcK; norm_num
  · unfold vdcD vdcK; norm_num

/- Vaughan's Identity -/

private noncomputable def vaughanF (U n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ)

private noncomputable def vaughanC (U V t : ℕ) : ℝ :=
  ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V),
    (ArithmeticFunction.moebius d : ℝ) * Λ (t / d)

private lemma vaughanF_one (U : ℕ) (hU : 1 ≤ U) : vaughanF U 1 = 1 := by
  unfold vaughanF
  have : (1 : ℕ).divisors.filter (· ≤ U) = {1} := by
    ext d; simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hU⟩⟩
  rw [this, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]; simp

private lemma vaughanF_eq_zero {U n : ℕ} (hn1 : 1 < n) (hnU : n ≤ U) : vaughanF U n = 0 := by
  unfold vaughanF
  have hfilt : n.divisors.filter (· ≤ U) = n.divisors :=
    Finset.filter_true_of_mem fun d hd => le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hnU
  rw [hfilt]
  have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.one_apply_ne (by omega), ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d k => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) k)] at h1
  have h2 : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = 0 := by
    convert h1 using 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hnd : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
    simp [ArithmeticFunction.zeta_apply, hnd]
  exact_mod_cast h2

private lemma abs_vaughanF_le (U n : ℕ) : |vaughanF U n| ≤ (n.divisors.card : ℝ) := by
  unfold vaughanF
  calc |∑ d ∈ n.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ n.divisors.filter (· ≤ U), |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors.filter (· ≤ U), (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = ((n.divisors.filter (· ≤ U)).card : ℝ) := by simp
    _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

private lemma abs_vaughanC_le (U V t : ℕ) : |vaughanC U V t| ≤ Real.log t := by
  unfold vaughanC
  calc |∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V),
          (ArithmeticFunction.moebius d : ℝ) * Λ (t / d)|
      ≤ ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V),
          |(ArithmeticFunction.moebius d : ℝ) * Λ (t / d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), Λ (t / d) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        nlinarith only [h, ArithmeticFunction.vonMangoldt_nonneg (n := t / d)]
    _ ≤ ∑ d ∈ t.divisors, Λ (t / d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ d ∈ t.divisors, Λ d := Nat.sum_div_divisors t (fun d => Λ d)
    _ = Real.log t := ArithmeticFunction.vonMangoldt_sum

private lemma vaughan_identity {U V n : ℕ} (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ (Finset.Icc 1 U).filter (· ∣ n), (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ t ∈ (Finset.Icc 1 (U * V)).filter (· ∣ n), vaughanC U V t) -
      (∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ V < n / a), vaughanF U a * Λ (n / a)) := by
  have hn0 : n ≠ 0 := by omega
  have hconv1 : ∑ a ∈ n.divisors, vaughanF U a * Λ (n / a) =
      ∑ d ∈ (Finset.Icc 1 U).filter (· ∣ n), (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    have hexp : ∑ a ∈ n.divisors, vaughanF U a * Λ (n / a) =
        ∑ a ∈ n.divisors, ∑ d ∈ (Finset.Icc 1 U).filter (· ∣ n),
          if d ∣ a then (ArithmeticFunction.moebius d : ℝ) * Λ (n / a) else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      unfold vaughanF
      rw [Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
      constructor
      · rintro ⟨⟨hda, ha0⟩, hdU⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hda (Nat.pos_of_ne_zero ha0), hdU⟩, dvd_trans hda ha.1⟩, hda⟩
      · rintro ⟨⟨⟨_, hdU⟩, _⟩, hda⟩
        exact ⟨⟨hda, Nat.ne_of_gt (Nat.pos_of_dvd_of_pos ha.1 (by omega))⟩, hdU⟩
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    congr 1
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n / d)]
    refine Finset.sum_nbij (fun a => n / a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      rw [Nat.mem_divisors]
      rcases ha.2 with ⟨k, rfl⟩
      rcases ha.1.1 with ⟨m, hm⟩
      refine ⟨⟨k, ?_⟩, Nat.div_ne_zero_iff.mpr ⟨by omega, Nat.le_of_dvd (by omega) hd.2⟩⟩
      have hdk0 : 0 < d * k := by
        by_contra h0
        have : d * k = 0 := by omega
        rw [this, zero_mul] at hm; omega
      have h1 : n / (d * k) = m := by
        rw [hm, Nat.mul_div_cancel_left _ hdk0]
      have h2 : n / d = k * m := by
        rw [hm, mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
      rw [h1, h2, mul_comm]
    · intro a1 ha1 a2 ha2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at ha1 ha2
      dsimp only at heq
      have h1 : a1 * (n / a1) = n := Nat.mul_div_cancel' ha1.1.1
      have h2 : a2 * (n / a2) = n := Nat.mul_div_cancel' ha2.1.1
      rw [heq] at h1
      have hpos : 0 < n / a2 := Nat.div_pos (Nat.le_of_dvd (by omega) ha2.1.1)
        (Nat.pos_of_dvd_of_pos ha2.1.1 (by omega))
      exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
    · intro m hm
      simp only [Finset.mem_coe, Nat.mem_divisors] at hm
      rcases hm.1 with ⟨k, hk⟩
      have hd_dvd : d ∣ n := hd.2
      have hmk : d * k * m = n := by
        calc d * k * m = d * (m * k) := by ring
          _ = d * (n / d) := by rw [← hk]
          _ = n := Nat.mul_div_cancel' hd_dvd
      refine ⟨d * k, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨⟨m, hmk.symm⟩, hn0⟩, ⟨k, rfl⟩⟩
      · dsimp only
        have hk0 : 0 < d * k := by
          by_contra h0
          have : d * k = 0 := by omega
          rw [this, zero_mul] at hmk; omega
        rw [← hmk, Nat.mul_div_cancel_left _ hk0]
    · intro a _; rfl
  have hconv2 : ∑ a ∈ n.divisors, vaughanF U a * Λ (n / a) =
      Λ n +
      (∑ a ∈ n.divisors.filter (fun a => a ≠ 1 ∧ n / a ≤ V), vaughanF U a * Λ (n / a)) +
      (∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ V < n / a), vaughanF U a * Λ (n / a)) := by
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun a => a = 1)]
    have h1 : ∑ a ∈ n.divisors.filter (fun a => a = 1), vaughanF U a * Λ (n / a) = Λ n := by
      have : n.divisors.filter (fun a => a = 1) = {1} := by
        ext a; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ one_dvd n, hn0⟩, h⟩⟩
      rw [this, Finset.sum_singleton, vaughanF_one U hU, Nat.div_one, one_mul]
    rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not (n.divisors.filter (fun a => ¬ a = 1)) (fun a => n / a ≤ V)]
    have hf1 : (n.divisors.filter (fun a => ¬ a = 1)).filter (fun a => n / a ≤ V) =
        n.divisors.filter (fun a => a ≠ 1 ∧ n / a ≤ V) := by
      ext a; simp only [Finset.mem_filter]; tauto
    have hf2 : ∑ a ∈ (n.divisors.filter (fun a => ¬ a = 1)).filter (fun a => ¬ (n / a ≤ V)),
        vaughanF U a * Λ (n / a) =
        ∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ V < n / a), vaughanF U a * Λ (n / a) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at ha ⊢
        exact ⟨⟨⟨ha.2.1, hn0⟩, by omega⟩, by omega⟩
      · intro a ha hnot
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha hnot
        have ha1 : 1 < a := by
          have : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1.1 (by omega)
          omega
        have haU : a ≤ U := by
          by_contra hgt
          exact hnot ⟨⟨by omega, Nat.le_of_dvd (by omega) ha.1.1.1⟩, ha.1.1.1, by omega⟩
        rw [vaughanF_eq_zero ha1 haU, zero_mul]
    rw [hf1, hf2]; ring
  have hmid : ∑ a ∈ n.divisors.filter (fun a => a ≠ 1 ∧ n / a ≤ V), vaughanF U a * Λ (n / a) =
      ∑ t ∈ (Finset.Icc 1 (U * V)).filter (· ∣ n), vaughanC U V t := by
    have h1 : ∑ a ∈ n.divisors.filter (fun a => a ≠ 1 ∧ n / a ≤ V), vaughanF U a * Λ (n / a) =
        ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V), vaughanF U a * Λ (n / a) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨h1, ?_, h3⟩
        intro heq; subst heq; rw [Nat.div_one] at h3; omega
    rw [h1]
    -- Both sides equal ∑_{d ≤ U, b ≤ V, d*b ∣ n} μ(d) Λ(b)
    have hlhs : ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V), vaughanF U a * Λ (n / a) =
        ∑ d ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
          if d * b ∣ n then (ArithmeticFunction.moebius d : ℝ) * Λ b else 0 := by
      have ha_eq : ∀ a ∈ n.divisors.filter (fun a => n / a ≤ V),
          vaughanF U a * Λ (n / a) =
          ∑ d ∈ Finset.Icc 1 U, if d ∣ a then (ArithmeticFunction.moebius d : ℝ) * Λ (n / a) else 0 := by
        intro a ha
        simp only [Finset.mem_filter, Nat.mem_divisors] at ha
        unfold vaughanF
        rw [Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hda, ha0⟩, hdU⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hda (Nat.pos_of_ne_zero ha0), hdU⟩, hda⟩
        · rintro ⟨⟨hd1, hdU⟩, hda⟩
          exact ⟨⟨hda, Nat.ne_of_gt (Nat.pos_of_dvd_of_pos ha.1.1 (by omega))⟩, hdU⟩
      rw [Finset.sum_congr rfl ha_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_Icc] at hd
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_nbij (fun a => n / a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
        have hpos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha.1.1.1)
          (Nat.pos_of_dvd_of_pos ha.1.1.1 (by omega))
        refine ⟨⟨hpos, ha.1.2⟩, ?_⟩
        rcases ha.2 with ⟨k, rfl⟩
        exact ⟨k, by
          calc n = d * k * (n / (d * k)) := (Nat.mul_div_cancel' ha.1.1.1).symm
            _ = d * (n / (d * k)) * k := by ring⟩
      · intro a1 ha1 a2 ha2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at ha1 ha2
        dsimp only at heq
        have h1' : a1 * (n / a1) = n := Nat.mul_div_cancel' ha1.1.1.1
        have h2' : a2 * (n / a2) = n := Nat.mul_div_cancel' ha2.1.1.1
        rw [heq] at h1'
        have hpos : 0 < n / a2 := Nat.div_pos (Nat.le_of_dvd (by omega) ha2.1.1.1)
          (Nat.pos_of_dvd_of_pos ha2.1.1.1 (by omega))
        exact Nat.eq_of_mul_eq_mul_right hpos (h1'.trans h2'.symm)
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb
        rcases hb.2 with ⟨k, hk⟩
        refine ⟨d * k, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
          have hdk_dvd : d * k ∣ n := ⟨b, by linarith⟩
          have hdiv : n / (d * k) = b := by
            have hdk0 : 0 < d * k := by
              by_contra h0; have : d * k = 0 := by omega
              have : n = 0 := by rw [hk]; calc d * b * k = d * k * b := by ring
                _ = 0 := by rw [this, zero_mul]
              omega
            rw [show n = (d * k) * b by linarith, Nat.mul_div_cancel_left _ hdk0]
          exact ⟨⟨⟨hdk_dvd, hn0⟩, hdiv ▸ hb.1.2⟩, ⟨k, rfl⟩⟩
        · dsimp only
          have hdk0 : 0 < d * k := by
            by_contra h0; have : d * k = 0 := by omega
            have : n = 0 := by rw [hk]; calc d * b * k = d * k * b := by ring
              _ = 0 := by rw [this, zero_mul]
            omega
          rw [show n = (d * k) * b by linarith, Nat.mul_div_cancel_left _ hdk0]
      · intro a _; rfl
    have hrhs : ∑ t ∈ (Finset.Icc 1 (U * V)).filter (· ∣ n), vaughanC U V t =
        ∑ d ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
          if d * b ∣ n then (ArithmeticFunction.moebius d : ℝ) * Λ b else 0 := by
      have ht_eq : ∀ t ∈ (Finset.Icc 1 (U * V)).filter (· ∣ n),
          vaughanC U V t = ∑ d ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
            if d * b = t then (ArithmeticFunction.moebius d : ℝ) * Λ b else 0 := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_Icc] at ht
        unfold vaughanC
        have hstep : ∑ d ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 V,
            (if d * b = t then (ArithmeticFunction.moebius d : ℝ) * Λ b else 0) =
            ∑ d ∈ Finset.Icc 1 U,
              if d ∣ t ∧ t / d ≤ V then (ArithmeticFunction.moebius d : ℝ) * Λ (t / d) else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          simp only [Finset.mem_Icc] at hd
          by_cases hcond : d ∣ t ∧ t / d ≤ V
          · rw [if_pos hcond]
            have htd1 : 1 ≤ t / d := Nat.div_pos (Nat.le_of_dvd (by omega) hcond.1) (by omega)
            rw [Finset.sum_eq_single (t / d)]
            · rw [if_pos (Nat.mul_div_cancel' hcond.1)]
            · intro b _ hne
              rw [if_neg]; intro heq
              exact hne (by rw [← heq, Nat.mul_div_cancel_left _ (by omega)])
            · intro hnot
              exact absurd (Finset.mem_Icc.mpr ⟨htd1, hcond.2⟩) hnot
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun b hb => ?_
            simp only [Finset.mem_Icc] at hb
            rw [if_neg]; intro heq
            apply hcond
            exact ⟨⟨b, heq.symm⟩, by rw [← heq, Nat.mul_div_cancel_left _ (by omega)]; exact hb.2⟩
        rw [hstep, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hdt, ht0⟩, hdU, htdV⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdt (by omega), hdU⟩, hdt, htdV⟩
        · rintro ⟨⟨hd1, hdU⟩, hdt, htdV⟩
          exact ⟨⟨hdt, by omega⟩, hdU, htdV⟩
      rw [Finset.sum_congr rfl ht_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_Icc] at hd hb
      by_cases hdvd : d * b ∣ n
      · rw [if_pos hdvd]
        rw [Finset.sum_eq_single (d * b)]
        · rw [if_pos rfl]
        · intro t _ hne; rw [if_neg (Ne.symm hne)]
        · intro hnot
          exfalso; apply hnot
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by nlinarith, Nat.mul_le_mul hd.2 hb.2⟩, hdvd⟩
      · rw [if_neg hdvd]
        refine Finset.sum_eq_zero fun t ht => ?_
        simp only [Finset.mem_filter] at ht
        rw [if_neg]; intro heq; exact hdvd (heq ▸ ht.2)
    rw [hlhs, hrhs]
  linarith only [hconv1, hconv2, hmid]

private lemma norm_sum_log_mul_le {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) {g : ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hbd : ∀ w ∈ Finset.Icc u v, ‖∑ m ∈ Finset.Ioc u w, g m‖ ≤ M) :
    ‖∑ m ∈ Finset.Ioc u v, (Real.log (m : ℝ) : ℂ) * g m‖ ≤ 2 * Real.log (v : ℝ) * M := by
  let S : ℕ → ℂ := fun w => ∑ m ∈ Finset.Ioc u w, g m
  have habel : ∀ w, u ≤ w →
      ∑ m ∈ Finset.Ioc u w, (Real.log (m : ℝ) : ℂ) * g m =
        (Real.log (w : ℝ) : ℂ) * S w -
        ∑ m ∈ Finset.Ioc u (w - 1), ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base =>
      simp [S]
    | succ k hk ih =>
      have hIoc1 : Finset.Ioc u (k + 1) = insert (k + 1) (Finset.Ioc u k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      have hSk1 : S (k + 1) = S k + g (k + 1) := by
        dsimp [S]; rw [hIoc1, Finset.sum_insert (by simp)]; ring
      by_cases hku : k = u
      · have hSk : S k = 0 := by rw [hku]; simp [S]
        have hI1 : Finset.Ioc u (k - 1) = ∅ := Finset.Ioc_eq_empty (by omega)
        have hI2 : Finset.Ioc u k = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hI1, hI2, Finset.sum_empty, hSk1, hSk]; ring
      · have hIoc2 : Finset.Ioc u k = insert k (Finset.Ioc u (k - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc2, Finset.sum_insert (by simp; omega), hSk1]
        push_cast; ring
  rw [habel v huv]
  have hlogv_nn : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ v by omega))
  have hlogu_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu)
  have h1 : ‖(Real.log (v : ℝ) : ℂ) * S v‖ ≤ Real.log (v : ℝ) * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogv_nn]
    exact mul_le_mul_of_nonneg_left (hbd v (Finset.mem_Icc.mpr ⟨huv, le_refl v⟩)) hlogv_nn
  have h2 : ‖∑ m ∈ Finset.Ioc u (v - 1),
      ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m‖ ≤ Real.log (v : ℝ) * M := by
    calc ‖∑ m ∈ Finset.Ioc u (v - 1),
            ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m‖
        ≤ ∑ m ∈ Finset.Ioc u (v - 1),
            ‖((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ioc u (v - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) * M := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Ioc] at hm
          have hdiff_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ m + 1 by omega)
            linarith [Real.log_le_log hm_pos hm_le]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hbd m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hdiff_nn
      _ = (∑ m ∈ Finset.Ioc u (v - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) * M := by
          rw [← Finset.sum_mul]
      _ ≤ Real.log (v : ℝ) * M := by
          apply mul_le_mul_of_nonneg_right _ hM
          by_cases hvu : v = u
          · subst hvu; rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; exact hlogv_nn
          · have htel : ∀ w, u + 1 ≤ w →
                ∑ m ∈ Finset.Ioc u (w - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
                  Real.log (w : ℝ) - Real.log ((u + 1 : ℕ) : ℝ) := by
              intro w hw
              induction w, hw using Nat.le_induction with
              | base => simp
              | succ k hk ih =>
                have hIoc2 : Finset.Ioc u k = insert k (Finset.Ioc u (k - 1)) := by
                  ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                rw [Nat.add_sub_cancel, hIoc2, Finset.sum_insert (by simp; omega), ih]; ring
            rw [htel v (by omega)]
            have : 0 ≤ Real.log ((u + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ u + 1 by omega))
            linarith
  have htri := norm_sub_le ((Real.log (v : ℝ) : ℂ) * S v)
    (∑ m ∈ Finset.Ioc u (v - 1), ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m)
  linarith only [htri, h1, h2]

private lemma bilinear_offdiag_term_bound {C0 : ℝ}
    (hC0 : 0 < C0)
    (hU_exp : ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ))
    {P A B M L R1 R2 m1 m2 : ℕ} {Y : ℝ}
    (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hP_20 : (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ))
    (hP_50 : (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 50 : ℝ))
    (hM1 : 1 ≤ M)
    (hMhi : (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ))
    (hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y)
    (hYhi : Y ≤ (P : ℝ) ^ (305 / 100 : ℝ))
    (hL1 : 1 ≤ L) (hLR1 : L ≤ R1) (hR2L : R2 ≤ 2 * L + 4)
    (hL_lo : (P : ℝ) / (3 * (M : ℝ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ 2 * (P : ℝ) / (M : ℝ))
    (hm1 : m1 ∈ Finset.Ioc M (2 * M))
    (hm2 : m2 ∈ Finset.Ioc M (2 * M))
    (hgt : (M : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) < |(m1 : ℝ) - (m2 : ℝ)|) :
    ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
      e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_ge1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hP_pos _) hYlo
  set Δ : ℝ := (M : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos hM_pos (Real.rpow_pos_of_pos hP_pos _)
  set u := max R1 (max (A / m1) (A / m2))
  set v := min R2 (min (B / m1) (B / m2))
  by_cases huv : v ≤ u
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  have huv' : u ≤ v := by omega
  have hm1_mem := Finset.mem_Ioc.mp hm1
  have hm2_mem := Finset.mem_Ioc.mp hm2
  have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by exact_mod_cast (show 0 < m1 by omega)
  have hm2_pos : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast (show 0 < m2 by omega)
  set c : ℝ := Y * |(m2 : ℝ) - (m1 : ℝ)| / ((m1 : ℝ) * (m2 : ℝ))
  have hnorm_c : ‖∑ r ∈ Finset.Ioc u v, e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ =
      ‖∑ r ∈ Finset.Ioc u v, e (c / (r : ℝ))‖ := by
    have hdiff_eq : Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) =
        Y * ((m2 : ℝ) - (m1 : ℝ)) / ((m1 : ℝ) * (m2 : ℝ)) := by
      field_simp [hm1_pos.ne', hm2_pos.ne']
    by_cases h12 : (m1 : ℝ) ≤ (m2 : ℝ)
    · congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdiff_eq]; dsimp [c]; rw [abs_of_nonneg (by linarith only [h12])]
    · rw [← norm_sum_e_neg]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdiff_eq]; dsimp [c]; rw [abs_of_neg (by linarith only [h12])]; congr 1; ring
  rw [hnorm_c]
  have hc_lo : (L : ℝ) ^ (7 / 5 : ℝ) ≤ c := by
    have h1 : (P : ℝ) ^ (152 / 100 : ℝ) / (4 * (M : ℝ)) ≤ c := by
      have hY : (P : ℝ) ^ (152 / 100 : ℝ) = (P : ℝ) ^ (154 / 100 : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have hnum : (P : ℝ) ^ (154 / 100 : ℝ) * Δ ≤ Y * |(m2 : ℝ) - (m1 : ℝ)| := by
        have hgt' : Δ < |(m2 : ℝ) - (m1 : ℝ)| := by rwa [abs_sub_comm]
        exact mul_le_mul hYlo hgt'.le hΔ_pos.le hY_pos.le
      have hden : (m1 : ℝ) * (m2 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by
        have h1' : (m1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm1_mem.2
        have h2' : (m2 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm2_mem.2
        nlinarith only [h1', h2', hm1_pos, hm2_pos, hM_pos]
      calc (P : ℝ) ^ (152 / 100 : ℝ) / (4 * (M : ℝ))
          = (P : ℝ) ^ (154 / 100 : ℝ) * Δ / (4 * (M : ℝ) ^ 2) := by
            rw [hY]; dsimp [Δ]; field_simp [hM_pos.ne']
        _ ≤ Y * |(m2 : ℝ) - (m1 : ℝ)| / (4 * (M : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ c := div_le_div_of_nonneg_left (mul_nonneg hY_pos.le (abs_nonneg _)) (mul_pos hm1_pos hm2_pos) hden
    have hL75 : (L : ℝ) ^ (7 / 5 : ℝ) ≤ 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (M : ℝ) ^ (7 / 5 : ℝ) := by
      have h2p : (2 : ℝ) ^ (7 / 5 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (7 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      calc (L : ℝ) ^ (7 / 5 : ℝ) ≤ (2 * (P : ℝ) / (M : ℝ)) ^ (7 / 5 : ℝ) :=
            Real.rpow_le_rpow hL_pos.le hL_hi (by norm_num)
        _ = (2 : ℝ) ^ (7 / 5 : ℝ) * ((P : ℝ) / (M : ℝ)) ^ (7 / 5 : ℝ) := by
            rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ 4 * ((P : ℝ) / (M : ℝ)) ^ (7 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (by positivity) _)
        _ = 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (M : ℝ) ^ (7 / 5 : ℝ) := by
            rw [Real.div_rpow hP_pos.le hM_pos.le]; ring
    have hcmp : 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (M : ℝ) ^ (7 / 5 : ℝ) ≤
        (P : ℝ) ^ (152 / 100 : ℝ) / (4 * (M : ℝ)) := by
      have hMge1 : (1 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hM1) (by norm_num)
      have hMpow : (M : ℝ) ^ (7 / 5 : ℝ) = (M : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := by
        calc (M : ℝ) ^ (7 / 5 : ℝ) = (M : ℝ) ^ (1 + 2 / 5 : ℝ) := by norm_num
          _ = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_add hM_pos _ _
          _ = (M : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := by rw [Real.rpow_one]
      have hPpow : (P : ℝ) ^ (152 / 100 : ℝ) = (P : ℝ) ^ (7 / 5 : ℝ) * (P : ℝ) ^ (12 / 100 : ℝ) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have h16 : (16 : ℝ) ≤ (P : ℝ) ^ (12 / 100 : ℝ) := by
        have h12 := Real.rpow_le_rpow_of_exponent_le hP_ge1 (show (1 / 20 : ℝ) ≤ 12 / 100 by norm_num)
        linarith only [h12, hP_20]
      rw [hMpow, hPpow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hP75_pos : 0 < (P : ℝ) ^ (7 / 5 : ℝ) := Real.rpow_pos_of_pos hP_pos _
      have ha : 16 * (P : ℝ) ^ (7 / 5 : ℝ) ≤ (P : ℝ) ^ (7 / 5 : ℝ) * (P : ℝ) ^ (12 / 100 : ℝ) := by
        nlinarith only [h16, hP75_pos]
      have hb : (M : ℝ) ≤ (M : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := by nlinarith only [hMge1, hM_pos]
      have hc := mul_le_mul ha hb hM_pos.le (by positivity)
      linarith only [hc]
    linarith only [h1, hL75, hcmp]
  have hc_hi : c ≤ (L : ℝ) ^ (21 / 4 : ℝ) := by
    have h1 : c ≤ (P : ℝ) ^ (305 / 100 : ℝ) / (M : ℝ) := by
      have hdiff_le : |(m2 : ℝ) - (m1 : ℝ)| ≤ (M : ℝ) := by
        have h1' : (M : ℝ) < (m1 : ℝ) := by exact_mod_cast hm1_mem.1
        have h2' : (m1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm1_mem.2
        have h3' : (M : ℝ) < (m2 : ℝ) := by exact_mod_cast hm2_mem.1
        have h4' : (m2 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm2_mem.2
        rw [abs_le]; constructor <;> linarith only [h1', h2', h3', h4']
      have hden_ge : (M : ℝ) ^ 2 ≤ (m1 : ℝ) * (m2 : ℝ) := by
        have h1' : (M : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm1_mem.1.le
        have h2' : (M : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm2_mem.1.le
        nlinarith only [h1', h2', hM_pos]
      calc c = Y * |(m2 : ℝ) - (m1 : ℝ)| / ((m1 : ℝ) * (m2 : ℝ)) := rfl
        _ ≤ (P : ℝ) ^ (305 / 100 : ℝ) * (M : ℝ) / ((m1 : ℝ) * (m2 : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul hYhi hdiff_le (abs_nonneg _) (by positivity)) (by positivity)
        _ ≤ (P : ℝ) ^ (305 / 100 : ℝ) * (M : ℝ) / (M : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_pos) hden_ge
        _ = (P : ℝ) ^ (305 / 100 : ℝ) / (M : ℝ) := by field_simp [hM_pos.ne']
    have hL21 : (P : ℝ) ^ (21 / 4 : ℝ) / (729 * (M : ℝ) ^ (21 / 4 : ℝ)) ≤ (L : ℝ) ^ (21 / 4 : ℝ) := by
      have h3p : (3 : ℝ) ^ (21 / 4 : ℝ) ≤ 729 := by
        calc (3 : ℝ) ^ (21 / 4 : ℝ) ≤ (3 : ℝ) ^ (6 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 729 := by norm_num
      calc (P : ℝ) ^ (21 / 4 : ℝ) / (729 * (M : ℝ) ^ (21 / 4 : ℝ))
          ≤ (P : ℝ) ^ (21 / 4 : ℝ) / ((3 : ℝ) ^ (21 / 4 : ℝ) * (M : ℝ) ^ (21 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right h3p (Real.rpow_nonneg hM_pos.le _))
        _ = ((P : ℝ) / (3 * (M : ℝ))) ^ (21 / 4 : ℝ) := by
            rw [Real.div_rpow hP_pos.le (by positivity), Real.mul_rpow (by norm_num) hM_pos.le]
        _ ≤ (L : ℝ) ^ (21 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hL_lo (by norm_num)
    have hcmp : (P : ℝ) ^ (305 / 100 : ℝ) / (M : ℝ) ≤
        (P : ℝ) ^ (21 / 4 : ℝ) / (729 * (M : ℝ) ^ (21 / 4 : ℝ)) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      have hM4 : (M : ℝ) ^ (17 / 4 : ℝ) ≤ 32 * (P : ℝ) ^ (17 / 8 : ℝ) := by
        have h2p : (2 : ℝ) ^ (17 / 4 : ℝ) ≤ 32 := by
          calc (2 : ℝ) ^ (17 / 4 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 32 := by norm_num
        calc (M : ℝ) ^ (17 / 4 : ℝ) ≤ (2 * (P : ℝ) ^ (1 / 2 : ℝ)) ^ (17 / 4 : ℝ) :=
              Real.rpow_le_rpow hM_pos.le hMhi (by norm_num)
          _ = (2 : ℝ) ^ (17 / 4 : ℝ) * ((P : ℝ) ^ (1 / 2 : ℝ)) ^ (17 / 4 : ℝ) :=
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP_pos.le _)
          _ ≤ 32 * (P : ℝ) ^ (17 / 8 : ℝ) := by
              rw [← Real.rpow_mul hP_pos.le, show (1 / 2 : ℝ) * (17 / 4 : ℝ) = 17 / 8 by norm_num]
              exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hP_pos.le _)
      have hMsplit : (M : ℝ) ^ (21 / 4 : ℝ) = (M : ℝ) * (M : ℝ) ^ (17 / 4 : ℝ) := by
        calc (M : ℝ) ^ (21 / 4 : ℝ) = (M : ℝ) ^ (1 + 17 / 4 : ℝ) := by norm_num
          _ = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (17 / 4 : ℝ) := Real.rpow_add hM_pos _ _
          _ = (M : ℝ) * (M : ℝ) ^ (17 / 4 : ℝ) := by rw [Real.rpow_one]
      have hPsplit : (P : ℝ) ^ (21 / 4 : ℝ) =
          (P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (P : ℝ) ^ (3 / 40 : ℝ) := by
        rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; norm_num
      have hP340 : (729 * 32 : ℝ) ≤ (P : ℝ) ^ (3 / 40 : ℝ) := by
        have h1' : (P : ℝ) ^ (3 / 40 : ℝ) = (P : ℝ) ^ (1 / 20 : ℝ) * (P : ℝ) ^ (1 / 40 : ℝ) := by
          rw [← Real.rpow_add hP_pos]; norm_num
        have h2' : (P : ℝ) ^ (1 / 50 : ℝ) ≤ (P : ℝ) ^ (1 / 40 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
        rw [h1']; nlinarith only [hP_20, hP_50, h2']
      rw [hMsplit, hPsplit]
      have h1' : (P : ℝ) ^ (305 / 100 : ℝ) * (729 * ((M : ℝ) * (M : ℝ) ^ (17 / 4 : ℝ))) ≤
          (P : ℝ) ^ (305 / 100 : ℝ) * (729 * ((M : ℝ) * (32 * (P : ℝ) ^ (17 / 8 : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hM4 hM_pos.le
      have h2' : (P : ℝ) ^ (305 / 100 : ℝ) * (729 * ((M : ℝ) * (32 * (P : ℝ) ^ (17 / 8 : ℝ)))) =
          (729 * 32 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (M : ℝ)) := by ring
      have h3' : (729 * 32 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (M : ℝ)) ≤
          (P : ℝ) ^ (3 / 40 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hP340 (by positivity)
      have h4' : (P : ℝ) ^ (3 / 40 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (M : ℝ)) =
          (P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (P : ℝ) ^ (3 / 40 : ℝ) * (M : ℝ) := by ring
      linarith only [h1', h2', h3', h4']
    linarith only [h1, hL21, hcmp]
  exact hU_exp hL1 (le_trans hLR1 (le_max_left _ _)) huv' (le_trans (min_le_left _ _) hR2L) hc_lo hc_hi

private lemma bilinear_slice_bound {C0 : ℝ}
    (hC0 : 0 < C0)
    (hU_exp : ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ))
    {P A B M L R1 R2 : ℕ} {Y : ℝ} {α β : ℕ → ℝ} {Bα Bβ : ℝ}
    (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hP_20 : (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ))
    (hP_50 : (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 50 : ℝ))
    (hM1 : 1 ≤ M)
    (hMlo : (P : ℝ) ^ (11 / 100 : ℝ) ≤ (M : ℝ))
    (hMhi : (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ))
    (hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y)
    (hYhi : Y ≤ (P : ℝ) ^ (305 / 100 : ℝ))
    (hBα : 0 ≤ Bα) (hBβ : 0 ≤ Bβ)
    (hα : ∀ m ∈ Finset.Ioc M (2 * M), |α m| ≤ Bα)
    (hβ : ∀ r ∈ Finset.Ioc (A / (2 * M)) (B / M), |β r| ≤ Bβ)
    (hL_ge_L0 : A / (2 * M) ≤ L) (hLR1 : L ≤ R1) (hR12 : R1 ≤ R2) (hR2L : R2 ≤ 2 * L + 4)
    (hR2BM : R2 ≤ B / M)
    (hL_lo : (P : ℝ) / (3 * (M : ℝ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ 2 * (P : ℝ) / (M : ℝ))
    (hP_over_M_ge : (P : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (P : ℝ) / (M : ℝ)) :
    ‖∑ r ∈ Finset.Ioc R1 R2, ∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
      ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
      4 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_ge1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hL4 : 4 ≤ L := by
    have : (4 : ℝ) ≤ (L : ℝ) := by
      have h1' : (P : ℝ) ^ (1 / 20 : ℝ) ≤ (P : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      have h2' : (1000 : ℝ) ≤ (P : ℝ) / (M : ℝ) := by linarith only [h1', hP_20, hP_over_M_ge]
      have h3' : (P : ℝ) / (3 * (M : ℝ)) = ((P : ℝ) / (M : ℝ)) / 3 := by ring
      linarith only [h2', h3', hL_lo]
    exact_mod_cast this
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  let Inner : ℕ → ℂ := fun r =>
    ∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
      (α m : ℂ) * e (Y / ((m * r : ℕ) : ℝ))
  have hfactor : ∑ r ∈ Finset.Ioc R1 R2, ∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
      ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
      ∑ r ∈ Finset.Ioc R1 R2, (β r : ℂ) * Inner r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [Inner]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by push_cast; ring
  rw [hfactor]
  have hCS : ‖∑ r ∈ Finset.Ioc R1 R2, (β r : ℂ) * Inner r‖ ^ 2 ≤
      (∑ r ∈ Finset.Ioc R1 R2, (β r) ^ 2) * (∑ r ∈ Finset.Ioc R1 R2, ‖Inner r‖ ^ 2) := by
    have h1 : ‖∑ r ∈ Finset.Ioc R1 R2, (β r : ℂ) * Inner r‖ ≤
        ∑ r ∈ Finset.Ioc R1 R2, |β r| * ‖Inner r‖ := by
      calc ‖∑ r ∈ Finset.Ioc R1 R2, (β r : ℂ) * Inner r‖
          ≤ ∑ r ∈ Finset.Ioc R1 R2, ‖(β r : ℂ) * Inner r‖ := norm_sum_le _ _
        _ = ∑ r ∈ Finset.Ioc R1 R2, |β r| * ‖Inner r‖ :=
            Finset.sum_congr rfl fun r _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc R1 R2) (fun r => |β r|) (fun r => ‖Inner r‖)
    simp only [sq_abs] at h2
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  have hβ_sum : ∑ r ∈ Finset.Ioc R1 R2, (β r) ^ 2 ≤ (2 * (L : ℝ)) * Bβ ^ 2 := by
    have hcard : ((Finset.Ioc R1 R2).card : ℝ) ≤ 2 * (L : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast (show R2 - R1 ≤ 2 * L by omega)
    calc ∑ r ∈ Finset.Ioc R1 R2, (β r) ^ 2
        ≤ ∑ _r ∈ Finset.Ioc R1 R2, Bβ ^ 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : r ∈ Finset.Ioc (A / (2 * M)) (B / M) := by
            rw [Finset.mem_Ioc] at hr ⊢; omega
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hβ r hr') 2
      _ = ((Finset.Ioc R1 R2).card : ℝ) * Bβ ^ 2 := by simp
      _ ≤ (2 * (L : ℝ)) * Bβ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg Bβ)
  have hInner_expand : ∑ r ∈ Finset.Ioc R1 R2, ‖Inner r‖ ^ 2 ≤
      Bα ^ 2 * ∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
        ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
          e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ := by
    let u : ℕ → ℕ → ℂ := fun r m =>
      if A / m < r ∧ r ≤ B / m then (α m : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) else 0
    have hInner_eq : ∀ r, Inner r = ∑ m ∈ Finset.Ioc M (2 * M), u r m := fun r => by
      dsimp [Inner, u]; rw [Finset.sum_filter]
    have hre : ∀ r, ‖Inner r‖ ^ 2 =
        (∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
          u r m1 * starRingEnd ℂ (u r m2)).re := by
      intro r
      rw [hInner_eq r]
      have hmul := Complex.mul_conj' (∑ m ∈ Finset.Ioc M (2 * M), u r m)
      have hre_eq : (‖∑ m ∈ Finset.Ioc M (2 * M), u r m‖ ^ 2 : ℝ) =
          ((∑ m ∈ Finset.Ioc M (2 * M), u r m) * starRingEnd ℂ (∑ m ∈ Finset.Ioc M (2 * M), u r m)).re := by
        have := congr_arg Complex.re hmul
        simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using this.symm
      rw [hre_eq, map_sum, Finset.sum_mul]; simp only [Finset.mul_sum]
    have hswap : ∑ r ∈ Finset.Ioc R1 R2, ‖Inner r‖ ^ 2 =
        ∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
          (∑ r ∈ Finset.Ioc R1 R2, u r m1 * starRingEnd ℂ (u r m2)).re := by
      calc ∑ r ∈ Finset.Ioc R1 R2, ‖Inner r‖ ^ 2
          = ∑ r ∈ Finset.Ioc R1 R2, (∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
              u r m1 * starRingEnd ℂ (u r m2)).re := Finset.sum_congr rfl fun r _ => hre r
        _ = (∑ r ∈ Finset.Ioc R1 R2, ∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
              u r m1 * starRingEnd ℂ (u r m2)).re := by rw [Complex.re_sum]
        _ = (∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
              ∑ r ∈ Finset.Ioc R1 R2, u r m1 * starRingEnd ℂ (u r m2)).re := by
            congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
              (∑ r ∈ Finset.Ioc R1 R2, u r m1 * starRingEnd ℂ (u r m2)).re := by
            simp only [Complex.re_sum]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun m1 hm1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m2 hm2 => ?_
    have hpair : ∑ r ∈ Finset.Ioc R1 R2, u r m1 * starRingEnd ℂ (u r m2) =
        ((α m1 * α m2 : ℝ) : ℂ) *
          ∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ)) := by
      rw [Finset.mul_sum]
      have hfilt : ∑ r ∈ Finset.Ioc R1 R2, u r m1 * starRingEnd ℂ (u r m2) =
          ∑ r ∈ (Finset.Ioc R1 R2).filter (fun r => (A / m1 < r ∧ r ≤ B / m1) ∧ (A / m2 < r ∧ r ≤ B / m2)),
            ((α m1 * α m2 : ℝ) : ℂ) * e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [u]
        by_cases hc1 : A / m1 < r ∧ r ≤ B / m1
        · by_cases hc2 : A / m2 < r ∧ r ≤ B / m2
          · rw [if_pos hc1, if_pos hc2, if_pos ⟨hc1, hc2⟩, map_mul, Complex.conj_ofReal]
            have hexp : Y / ((m1 * r : ℕ) : ℝ) - Y / ((m2 * r : ℕ) : ℝ) =
                Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ) := by
              push_cast; ring
            calc (α m1 : ℂ) * e (Y / ((m1 * r : ℕ) : ℝ)) * ((α m2 : ℂ) * starRingEnd ℂ (e (Y / ((m2 * r : ℕ) : ℝ))))
                = ((α m1 * α m2 : ℝ) : ℂ) * (e (Y / ((m1 * r : ℕ) : ℝ)) * starRingEnd ℂ (e (Y / ((m2 * r : ℕ) : ℝ)))) := by
                  push_cast; ring
              _ = ((α m1 * α m2 : ℝ) : ℂ) * e (Y / ((m1 * r : ℕ) : ℝ) - Y / ((m2 * r : ℕ) : ℝ)) := by
                  rw [← e_sub]
              _ = ((α m1 * α m2 : ℝ) : ℂ) * e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ)) := by
                  rw [hexp]
          · rw [if_pos hc1, if_neg hc2, if_neg (by tauto)]; simp
        · simp [hc1]
      rw [hfilt]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    calc (∑ r ∈ Finset.Ioc R1 R2, u r m1 * starRingEnd ℂ (u r m2)).re
        ≤ ‖∑ r ∈ Finset.Ioc R1 R2, u r m1 * starRingEnd ℂ (u r m2)‖ := Complex.re_le_norm _
      _ = |α m1 * α m2| * ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ := by
          rw [hpair, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Bα ^ 2 * ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [abs_mul, sq]
          exact mul_le_mul (hα m1 hm1) (hα m2 hm2) (abs_nonneg _) hBα
  set Δ : ℝ := (M : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos hM_pos (Real.rpow_pos_of_pos hP_pos _)
  have hΔ_ge1 : 1 ≤ Δ := by
    have h1 : (P : ℝ) ^ (1 / 50 : ℝ) ≤ (P : ℝ) ^ (11 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have h2 : (P : ℝ) ^ (1 / 50 : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) = 1 := by
      rw [← Real.rpow_add hP_pos]; norm_num
    have h3 : (P : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) := le_trans h1 hMlo
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hP_pos.le (-(1 / 50 : ℝ)))
    dsimp [Δ]; linarith only [h2, h4]
  have hpair_sum : ∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
      ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
        e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤
      (M : ℝ) ^ 2 * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
    have hrow : ∀ m1 ∈ Finset.Ioc M (2 * M),
        ∑ m2 ∈ Finset.Ioc M (2 * M),
          ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤
          (M : ℝ) * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
      intro m1 hm1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc M (2 * M)) (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)]
      have hnear : ∑ m2 ∈ (Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ),
          ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤
          (M : ℝ) * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ))) := by
        have hcard_near : (((Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)).card : ℝ) ≤
            3 * Δ := by
          let d := Nat.floor Δ
          have hsub : (Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ) ⊆
              Finset.Icc (m1 - d) (m1 + d) := by
            intro m2 hm2
            rw [Finset.mem_filter] at hm2
            rw [Finset.mem_Icc]
            have habs := abs_le.mp hm2.2
            have h1 : m1 - m2 ≤ d := Nat.le_floor (by
              by_cases hle : m2 ≤ m1
              · rw [Nat.cast_sub hle]; linarith only [habs.2]
              · simp [Nat.sub_eq_zero_of_le (by omega : m1 ≤ m2)]; exact hΔ_pos.le)
            have h2 : m2 - m1 ≤ d := Nat.le_floor (by
              by_cases hle : m1 ≤ m2
              · rw [Nat.cast_sub hle]; linarith only [habs.1]
              · simp [Nat.sub_eq_zero_of_le (by omega : m2 ≤ m1)]; exact hΔ_pos.le)
            omega
          have hc1 := Finset.card_le_card hsub
          simp only [Nat.card_Icc] at hc1
          have hc2 : (m1 + d) + 1 - (m1 - d) ≤ 2 * d + 1 := by omega
          have hd_le : (d : ℝ) ≤ Δ := Nat.floor_le hΔ_pos.le
          have hc3 : (((Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)).card : ℝ) ≤
              2 * (d : ℝ) + 1 := by exact_mod_cast le_trans hc1 hc2
          linarith only [hc3, hd_le, hΔ_ge1]
        have htriv_r : ∀ m2, ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤ 2 * (L : ℝ) := by
          intro m2
          calc ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
                  e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖
              ≤ ∑ _r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))), (1 : ℝ) := by
                calc _ ≤ ∑ r ∈ _, ‖e _‖ := norm_sum_le _ _
                  _ = _ := Finset.sum_congr rfl fun _ _ => norm_e _
            _ ≤ ((Finset.Ioc R1 R2).card : ℝ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast Finset.card_le_card (Finset.Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _))
            _ ≤ 2 * (L : ℝ) := by
                rw [Nat.card_Ioc]; exact_mod_cast (show R2 - R1 ≤ 2 * L by omega)
        calc ∑ m2 ∈ (Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ),
              ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
                e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖
            ≤ ∑ _m2 ∈ (Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ), (2 * (L : ℝ)) :=
              Finset.sum_le_sum fun m2 _ => htriv_r m2
          _ = (((Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)).card : ℝ) * (2 * (L : ℝ)) := by simp
          _ ≤ (3 * Δ) * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_right hcard_near (by positivity)
          _ = (M : ℝ) * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ))) := by dsimp [Δ]; ring
      have hoff : ∑ m2 ∈ (Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)),
          ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤
          (M : ℝ) * (C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
        have hterm : ∀ m2 ∈ (Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)),
            ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
              e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by
          intro m2 hm2
          rw [Finset.mem_filter] at hm2
          exact bilinear_offdiag_term_bound hC0 hU_exp hP_ge1 hP_20 hP_50 hM1 hMhi hYlo hYhi
            hL1 hLR1 hR2L hL_lo hL_hi hm1 hm2.1 (lt_of_not_ge hm2.2)
        calc ∑ m2 ∈ (Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)),
              ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
                e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖
            ≤ ∑ _m2 ∈ (Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)),
                (C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := Finset.sum_le_sum hterm
          _ = (((Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ))).card : ℝ) *
                (C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by simp
          _ ≤ (M : ℝ) * (C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hcard_le : ((Finset.Ioc M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ))).card ≤ M := by
                have h1 := Finset.card_le_card (Finset.filter_subset (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)) (Finset.Ioc M (2 * M)))
                simp only [Nat.card_Ioc] at h1; omega
              exact_mod_cast hcard_le
      linarith only [hnear, hoff]
    calc ∑ m1 ∈ Finset.Ioc M (2 * M), ∑ m2 ∈ Finset.Ioc M (2 * M),
            ‖∑ r ∈ Finset.Ioc (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
              e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖
        ≤ ∑ _m1 ∈ Finset.Ioc M (2 * M),
            (M : ℝ) * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ)) :=
          Finset.sum_le_sum hrow
      _ = (M : ℝ) ^ 2 * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
          have hcard : (Finset.Ioc M (2 * M)).card = M := by simp; omega
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have hL_ge_P48 : (P : ℝ) ^ (48 / 100 : ℝ) ≤ (L : ℝ) := by
    have h1 : (P : ℝ) ^ (1 / 2 : ℝ) / 6 ≤ (L : ℝ) := by
      have heq : (P : ℝ) / (3 * (M : ℝ)) = ((P : ℝ) / (M : ℝ)) / 3 := by ring
      linarith only [hL_lo, hP_over_M_ge, heq]
    have h2 : (P : ℝ) ^ (1 / 2 : ℝ) = (P : ℝ) ^ (48 / 100 : ℝ) * (P : ℝ) ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    rw [h2] at h1
    have h3 : (P : ℝ) ^ (48 / 100 : ℝ) * 6 ≤ (P : ℝ) ^ (48 / 100 : ℝ) * (P : ℝ) ^ (1 / 50 : ℝ) := by
      nlinarith only [Real.rpow_pos_of_pos hP_pos (48 / 100 : ℝ), hP_50]
    linarith only [h1, h3]
  have hL39_le : (L : ℝ) ^ (39 / 40 : ℝ) ≤ (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
    have h1 : (L : ℝ) ^ (39 / 40 : ℝ) = (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      calc (L : ℝ) ^ (39 / 40 : ℝ) = (L : ℝ) ^ (1 + -(1 / 40 : ℝ)) := by norm_num
        _ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := Real.rpow_add hL_pos _ _
        _ = (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by rw [Real.rpow_one]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hL_pos.le
    calc (L : ℝ) ^ (-(1 / 40 : ℝ)) ≤ ((P : ℝ) ^ (48 / 100 : ℝ)) ^ (-(1 / 40 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hP_pos _) hL_ge_P48 (by norm_num)
      _ = (P : ℝ) ^ (-(48 / 4000 : ℝ)) := by rw [← Real.rpow_mul hP_pos.le]; congr 1; norm_num
      _ ≤ (P : ℝ) ^ (-(1 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
  have hP50_le : (P : ℝ) ^ (-(1 / 50 : ℝ)) ≤ (P : ℝ) ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
  have hML_le : (M : ℝ) * (L : ℝ) ≤ 2 * (P : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hL_hi hM_pos.le
    have heq : (M : ℝ) * (2 * (P : ℝ) / (M : ℝ)) = 2 * (P : ℝ) := by field_simp [hM_pos.ne']
    linarith only [hmul, heq]
  have hsq_all : ‖∑ r ∈ Finset.Ioc R1 R2, (β r : ℂ) * Inner r‖ ^ 2 ≤
      (4 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) ^ 2 := by
    have h1 : 6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ) ≤
        (6 + C0) * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
      have ha : 6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) ≤ 6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hP50_le (by positivity)
      have hb : C0 * (L : ℝ) ^ (39 / 40 : ℝ) ≤ C0 * ((L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hL39_le hC0.le
      linarith only [ha, hb]
    have h2 : ∑ r ∈ Finset.Ioc R1 R2, ‖Inner r‖ ^ 2 ≤
        Bα ^ 2 * ((M : ℝ) ^ 2 * ((6 + C0) * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ)))) := by
      have h2a := le_trans hInner_expand (mul_le_mul_of_nonneg_left hpair_sum (sq_nonneg Bα))
      have h2b := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg Bα) (sq_nonneg (M : ℝ)))
      linarith only [h2a, h2b]
    have h3 : (∑ r ∈ Finset.Ioc R1 R2, (β r) ^ 2) * (∑ r ∈ Finset.Ioc R1 R2, ‖Inner r‖ ^ 2) ≤
        (2 * (L : ℝ) * Bβ ^ 2) * (Bα ^ 2 * ((M : ℝ) ^ 2 * ((6 + C0) * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ))))) :=
      mul_le_mul hβ_sum h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h4 : (2 * (L : ℝ) * Bβ ^ 2) * (Bα ^ 2 * ((M : ℝ) ^ 2 * ((6 + C0) * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ))))) =
        2 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * ((M : ℝ) * (L : ℝ)) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by ring
    have hML2 : ((M : ℝ) * (L : ℝ)) ^ 2 ≤ 4 * (P : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hML_le 2
      linarith only [hsq, show (2 * (P : ℝ)) ^ 2 = 4 * (P : ℝ) ^ 2 by ring]
    have hP199 : ((P : ℝ) ^ (199 / 200 : ℝ)) ^ 2 = (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le,
        ← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_add hP_pos]
      congr 1; norm_num
    have hsq6 : (Real.sqrt (6 + C0)) ^ 2 = 6 + C0 := Real.sq_sqrt (by linarith only [hC0])
    have h5 : (4 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) ^ 2 =
        16 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
      calc (4 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) ^ 2
          = 16 * (Real.sqrt (6 + C0)) ^ 2 * Bα ^ 2 * Bβ ^ 2 * ((P : ℝ) ^ (199 / 200 : ℝ)) ^ 2 := by ring
        _ = 16 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * ((P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ))) := by
            rw [hsq6, hP199]
        _ = 16 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by ring
    have h6 : 2 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * ((M : ℝ) * (L : ℝ)) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) ≤
        8 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
      have hcoef : 0 ≤ 2 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hML2 hcoef
      linarith only [hmul]
    have h7 : 0 ≤ 8 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by positivity
    linarith only [hCS, h3, h4, h5, h6, h7]
  have hrhs_nn : 0 ≤ 4 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by positivity
  nlinarith only [hsq_all, hrhs_nn, norm_nonneg (∑ r ∈ Finset.Ioc R1 R2, (β r : ℂ) * Inner r)]

private lemma bilinear_block_bound {C0 : ℝ}
    (hC0 : 0 < C0)
    (hU_exp : ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ)) :
    ∀ᶠ P : ℕ in atTop, ∀ A B M : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
      (P : ℝ) ^ (11 / 100 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) →
      ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
      ∀ α β : ℕ → ℝ, ∀ Bα Bβ : ℝ, 0 ≤ Bα → 0 ≤ Bβ →
      (∀ m ∈ Finset.Ioc M (2 * M), |α m| ≤ Bα) →
      (∀ r ∈ Finset.Ioc (A / (2 * M)) (B / M), |β r| ≤ Bβ) →
      ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc (A / m) (B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
        8 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by
  have hP1 : ∀ᶠ P : ℕ in atTop, (1000000 : ℝ) ≤ (P : ℝ) := by
    filter_upwards [eventually_ge_atTop (1000000 : ℕ)] with P hP; exact_mod_cast hP
  have hP2 : ∀ᶠ P : ℕ in atTop, (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (10000 : ℝ))
  have hP3 : ∀ᶠ P : ℕ in atTop, (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 50 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 50 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (10000 : ℝ))
  filter_upwards [hP1, hP2, hP3] with P hP_big hP_20 hP_50 A B M hPA hAB hBP hMlo hMhi Y hYlo hYhi α β Bα Bβ hBα hBβ hα hβ
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_big]
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by linarith only [hP_big]
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hP_pos _) hMlo
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := le_trans (Real.one_le_rpow hP_ge1 (by norm_num)) hMlo
    exact_mod_cast this
  set L0 : ℕ := A / (2 * M)
  have hL0_ge : (P : ℝ) / (2 * (M : ℝ)) - 1 ≤ (L0 : ℝ) := by
    have h1 : A < (L0 + 1) * (2 * M) := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ A (show 0 < 2 * M by omega)
    have h2 : (P : ℝ) ≤ (A : ℝ) := by exact_mod_cast hPA
    have h3 : (A : ℝ) < ((L0 : ℝ) + 1) * (2 * (M : ℝ)) := by exact_mod_cast h1
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith only [h2, h3]
  have hL0_le : (L0 : ℝ) ≤ (P : ℝ) / (M : ℝ) := by
    have h1 : (L0 : ℝ) ≤ (A : ℝ) / (2 * (M : ℝ)) := by
      have : L0 * (2 * M) ≤ A := Nat.div_mul_le_self A (2 * M)
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast this
    have h2 : (A : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (show A ≤ 2 * P by omega)
    have h3 : (A : ℝ) / (2 * (M : ℝ)) ≤ (2 * (P : ℝ)) / (2 * (M : ℝ)) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (2 * (P : ℝ)) / (2 * (M : ℝ)) = (P : ℝ) / (M : ℝ) := by field_simp [hM_pos.ne']
    linarith only [h1, h3, h4]
  have hP_over_M_ge : (P : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (P : ℝ) / (M : ℝ) := by
    have h1 : (P : ℝ) / (2 * (P : ℝ) ^ (1 / 2 : ℝ)) ≤ (P : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_left hP_pos.le hM_pos hMhi
    have h2 : (P : ℝ) / (2 * (P : ℝ) ^ (1 / 2 : ℝ)) = (P : ℝ) ^ (1 / 2 : ℝ) / 2 := by
      have hsq : (P : ℝ) = (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have hsp : 0 < (P : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hP_pos _
      conv_lhs => arg 1; rw [hsq]
      field_simp [hsp.ne']
    linarith only [h1, h2]
  have hL0_ge_quarter : (P : ℝ) / (3 * (M : ℝ)) ≤ (L0 : ℝ) := by
    have hPm : (1000 : ℝ) ≤ (P : ℝ) / (M : ℝ) := by
      have h1 : (P : ℝ) ^ (1 / 20 : ℝ) ≤ (P : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      linarith only [h1, hP_20, hP_over_M_ge]
    have hsub : (P : ℝ) / (3 * (M : ℝ)) ≤ (P : ℝ) / (2 * (M : ℝ)) - 1 := by
      have heq : (P : ℝ) / (2 * (M : ℝ)) - (P : ℝ) / (3 * (M : ℝ)) = (P : ℝ) / (M : ℝ) / 6 := by ring
      linarith only [heq, hPm]
    linarith only [hsub, hL0_ge]
  have hBM_le : B / M ≤ 4 * L0 + 4 := by
    have h2 : B ≤ 2 * A := by omega
    have h3 : A < (L0 + 1) * (2 * M) := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ A (show 0 < 2 * M by omega)
    have h4 : B < (4 * L0 + 4) * M := by nlinarith only [h2, h3]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h4 |>.le
  have hswap_all : ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc (A / m) (B / m),
      ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
      ∑ r ∈ Finset.Ioc L0 (B / M),
        ∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
          ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) := by
    have h1 : ∀ m ∈ Finset.Ioc M (2 * M),
        ∑ r ∈ Finset.Ioc (A / m) (B / m), ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
        ∑ r ∈ Finset.Ioc L0 (B / M),
          if A / m < r ∧ r ≤ B / m then ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) else 0 := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_Ioc, Finset.mem_filter]
      have hlo : L0 ≤ A / m := Nat.div_le_div_left hm.2 (by omega)
      have hhi : B / m ≤ B / M := Nat.div_le_div_left hm.1.le (by omega)
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hswap_all]
  have hL0_hi2 : (L0 : ℝ) ≤ 2 * (P : ℝ) / (M : ℝ) := by
    have h2eq : 2 * ((P : ℝ) / (M : ℝ)) = 2 * (P : ℝ) / (M : ℝ) := by ring
    have hpos : 0 ≤ (P : ℝ) / (M : ℝ) := by positivity
    linarith only [hL0_le, h2eq, hpos]
  have h2L0_lo : (P : ℝ) / (3 * (M : ℝ)) ≤ ((2 * L0 : ℕ) : ℝ) := by
    push_cast; linarith only [hL0_ge_quarter, Nat.cast_nonneg (α := ℝ) L0]
  have h2L0_hi : ((2 * L0 : ℕ) : ℝ) ≤ 2 * (P : ℝ) / (M : ℝ) := by
    push_cast
    have h2eq : 2 * ((P : ℝ) / (M : ℝ)) = 2 * (P : ℝ) / (M : ℝ) := by ring
    linarith only [hL0_le, h2eq]
  by_cases hBM_small : B / M ≤ 2 * L0
  · by_cases hBM_lo : B / M < L0
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
    have h1 := bilinear_slice_bound hC0 hU_exp hP_ge1 hP_20 hP_50 hM1 hMlo hMhi hYlo hYhi
      hBα hBβ hα hβ (le_refl L0) (le_refl L0) (by omega) (by omega) (le_refl _)
      hL0_ge_quarter hL0_hi2 hP_over_M_ge
    have hnn : 0 ≤ 4 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by positivity
    linarith only [h1, hnn]
  · have hsplit : Finset.Ioc L0 (B / M) = Finset.Ioc L0 (2 * L0) ∪ Finset.Ioc (2 * L0) (B / M) := by
      ext r; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc L0 (2 * L0)) (Finset.Ioc (2 * L0) (B / M)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; simp only [Finset.mem_Ioc] at hr1 hr2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 := bilinear_slice_bound hC0 hU_exp hP_ge1 hP_20 hP_50 hM1 hMlo hMhi hYlo hYhi
      hBα hBβ hα hβ (R2 := 2 * L0) (le_refl L0) (le_refl L0) (by omega) (by omega) (by omega)
      hL0_ge_quarter hL0_hi2 hP_over_M_ge
    have h2 := bilinear_slice_bound hC0 hU_exp hP_ge1 hP_20 hP_50 hM1 hMlo hMhi hYlo hYhi
      hBα hBβ hα hβ (by omega) (le_refl _) (by omega) (by omega) (le_refl _)
      h2L0_lo h2L0_hi hP_over_M_ge
    have htri := norm_add_le
      (∑ r ∈ Finset.Ioc L0 (2 * L0), ∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)))
      (∑ r ∈ Finset.Ioc (2 * L0) (B / M), ∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)))
    linarith only [htri, h1, h2]

private lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ -(1 / ((n + 1 : ℕ) : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      have heq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      linarith
    rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog_le
    linarith

private lemma vaughan_decomp_sum {A B U : ℕ} {Y : ℝ} (hU1 : 1 ≤ U) (hUA : U ≤ A) :
    ∑ n ∈ Finset.Ioc A B, (Λ n : ℂ) * e (Y / (n : ℝ)) =
      (∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ Finset.Ioc (A / d) (B / d), (Real.log (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))) -
      (∑ t ∈ Finset.Icc 1 (U * U), (vaughanC U U t : ℂ) *
        ∑ m ∈ Finset.Ioc (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))) -
      (∑ n ∈ Finset.Ioc A B, ∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ))) := by
  have hterm : ∀ n ∈ Finset.Ioc A B, (Λ n : ℂ) * e (Y / (n : ℝ)) =
      (∑ d ∈ (Finset.Icc 1 U).filter (· ∣ n),
        (ArithmeticFunction.moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ))) -
      (∑ t ∈ (Finset.Icc 1 (U * U)).filter (· ∣ n), (vaughanC U U t : ℂ) * e (Y / (n : ℝ))) -
      (∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ))) := by
    intro n hn
    have hnU : U < n := lt_of_le_of_lt hUA (Finset.mem_Ioc.mp hn).1
    have hv := vaughan_identity (V := U) hU1 hnU
    rw [hv]
    push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1; congr 1
  · have h1 : ∑ n ∈ Finset.Ioc A B, ∑ d ∈ (Finset.Icc 1 U).filter (· ∣ n),
        (ArithmeticFunction.moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ)) =
        ∑ d ∈ Finset.Icc 1 U, ∑ n ∈ (Finset.Ioc A B).filter (fun n => d ∣ n),
          (ArithmeticFunction.moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ)) := by
      have ha : ∀ n ∈ Finset.Ioc A B,
          ∑ d ∈ (Finset.Icc 1 U).filter (· ∣ n),
            (ArithmeticFunction.moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ)) =
          ∑ d ∈ Finset.Icc 1 U, if d ∣ n then
            (ArithmeticFunction.moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ)) else 0 :=
        fun n _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
    rw [h1]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun n => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      have hmul := Nat.mul_div_cancel' hn.2
      have hdiv := Nat.div_mul_le_self A d
      exact ⟨by nlinarith only [hmul, hdiv, hn.1.1], Nat.div_le_div_right hn.1.2⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn1 hn2
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hn1.2, ← Nat.mul_div_cancel' hn2.2, heq]
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Ioc] at hm
      refine ⟨d * m, ?_, Nat.mul_div_cancel_left m (by omega)⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
      have hlo : A < d * m := by
        have hlt := Nat.lt_mul_div_succ A (show 0 < d by omega)
        have hle : A / d + 1 ≤ m := hm.1
        nlinarith only [hlt, hle]
      have hhi : d * m ≤ B := by
        have hle := Nat.div_mul_le_self B d
        nlinarith only [hle, hm.2]
      exact ⟨⟨hlo, hhi⟩, ⟨m, rfl⟩⟩
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2]; ring
  · have h2 : ∑ n ∈ Finset.Ioc A B, ∑ t ∈ (Finset.Icc 1 (U * U)).filter (· ∣ n),
        (vaughanC U U t : ℂ) * e (Y / (n : ℝ)) =
        ∑ t ∈ Finset.Icc 1 (U * U), ∑ n ∈ (Finset.Ioc A B).filter (fun n => t ∣ n),
          (vaughanC U U t : ℂ) * e (Y / (n : ℝ)) := by
      have ha : ∀ n ∈ Finset.Ioc A B,
          ∑ t ∈ (Finset.Icc 1 (U * U)).filter (· ∣ n), (vaughanC U U t : ℂ) * e (Y / (n : ℝ)) =
          ∑ t ∈ Finset.Icc 1 (U * U), if t ∣ n then (vaughanC U U t : ℂ) * e (Y / (n : ℝ)) else 0 :=
        fun n _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => (Finset.sum_filter _ _).symm
    rw [h2]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun n => n / t) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      have hmul := Nat.mul_div_cancel' hn.2
      have hdiv := Nat.div_mul_le_self A t
      exact ⟨by nlinarith only [hmul, hdiv, hn.1.1], Nat.div_le_div_right hn.1.2⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn1 hn2
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hn1.2, ← Nat.mul_div_cancel' hn2.2, heq]
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Ioc] at hm
      refine ⟨t * m, ?_, Nat.mul_div_cancel_left m (by omega)⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
      have hlo : A < t * m := by
        have hlt := Nat.lt_mul_div_succ A (show 0 < t by omega)
        have hle : A / t + 1 ≤ m := hm.1
        nlinarith only [hlt, hle]
      have hhi : t * m ≤ B := by
        have hle := Nat.div_mul_le_self B t
        nlinarith only [hle, hm.2]
      exact ⟨⟨hlo, hhi⟩, ⟨m, rfl⟩⟩
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2]

private lemma vaughan_typeI_inner_bound {C0 : ℝ}
    (hC0 : 0 < C0)
    (hU_exp : ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ Finset.Ioc a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ))
    {P A B t w : ℕ} {Y : ℝ}
    (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hP100 : (1000000 : ℝ) ≤ (P : ℝ) ^ (1 / 100 : ℝ))
    (hPA : P ≤ A) (hAB : A ≤ B) (hBP : B ≤ 2 * P)
    (hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y)
    (hYhi : Y ≤ (P : ℝ) ^ (305 / 100 : ℝ))
    (ht1 : 1 ≤ t) (ht_le : (t : ℝ) ≤ (P : ℝ) ^ (24 / 100 : ℝ))
    (hw : w ∈ Finset.Icc (A / t) (B / t)) :
    ‖∑ m ∈ Finset.Ioc (A / t) w, e (Y / ((t * m : ℕ) : ℝ))‖ ≤
      2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_ge1]
  rw [Finset.mem_Icc] at hw
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  set L : ℕ := A / t
  have hP_over_t : (P : ℝ) ^ (76 / 100 : ℝ) ≤ (P : ℝ) / (t : ℝ) := by
    have h1 : (P : ℝ) / (P : ℝ) ^ (24 / 100 : ℝ) ≤ (P : ℝ) / (t : ℝ) :=
      div_le_div_of_nonneg_left hP_pos.le ht_pos ht_le
    have h2 : (P : ℝ) / (P : ℝ) ^ (24 / 100 : ℝ) = (P : ℝ) ^ (76 / 100 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hP_pos.le]
      calc (P : ℝ) * (P : ℝ) ^ (-(24 / 100 : ℝ))
          = (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (-(24 / 100 : ℝ)) := by rw [Real.rpow_one]
        _ = (P : ℝ) ^ (1 + -(24 / 100 : ℝ)) := (Real.rpow_add hP_pos _ _).symm
        _ = (P : ℝ) ^ (76 / 100 : ℝ) := by norm_num
    linarith only [h1, h2]
  have hL_ge : (P : ℝ) / (2 * (t : ℝ)) ≤ (L : ℝ) := by
    have h1 : A < (L + 1) * t := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ A (show 0 < t by omega)
    have h2 : (P : ℝ) ≤ (A : ℝ) := by exact_mod_cast hPA
    have h3 : (A : ℝ) < ((L : ℝ) + 1) * (t : ℝ) := by exact_mod_cast h1
    have h4 : (P : ℝ) / (t : ℝ) - 1 ≤ (L : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ ht_pos]; linarith only [h2, h3]
    have hbig : (10 : ℝ) ≤ (P : ℝ) / (t : ℝ) := by
      have h5 := Real.rpow_le_rpow_of_exponent_le hP_ge1 (show (1 / 100 : ℝ) ≤ 76 / 100 by norm_num)
      linarith only [h5, hP100, hP_over_t]
    have hhalf : (P : ℝ) / (2 * (t : ℝ)) = ((P : ℝ) / (t : ℝ)) / 2 := by ring
    linarith only [h4, hbig, hhalf]
  have hL_le : (L : ℝ) ≤ 2 * (P : ℝ) / (t : ℝ) := by
    have h1 : L * t ≤ A := Nat.div_mul_le_self A t
    have h2 : (L : ℝ) * (t : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (show L * t ≤ 2 * P by omega)
    exact (le_div_iff₀ ht_pos).mpr h2
  have hL1 : 1 ≤ L := by
    have hbig : (10 : ℝ) ≤ (P : ℝ) / (t : ℝ) := by
      have h5 := Real.rpow_le_rpow_of_exponent_le hP_ge1 (show (1 / 100 : ℝ) ≤ 76 / 100 by norm_num)
      linarith only [h5, hP100, hP_over_t]
    have hhalf : (P : ℝ) / (2 * (t : ℝ)) = ((P : ℝ) / (t : ℝ)) / 2 := by ring
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith only [hbig, hhalf, hL_ge]
    exact_mod_cast this
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hw_le : w ≤ 2 * L + 4 := by
    have hB2A : B ≤ 2 * A := by omega
    have h1 : A < (L + 1) * t := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ A (show 0 < t by omega)
    have h2 : B < (2 * L + 2) * t := by nlinarith only [hB2A, h1]
    have h3 : B / t ≤ 2 * L + 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2 |>.le
    omega
  have heq_sum : ∑ m ∈ Finset.Ioc L w, e (Y / ((t * m : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Ioc L w, e ((Y / (t : ℝ)) / (m : ℝ)) :=
    Finset.sum_congr rfl fun m _ => by push_cast; rw [div_div]
  rw [heq_sum]
  have hc_lo : (L : ℝ) ^ (7 / 5 : ℝ) ≤ Y / (t : ℝ) := by
    have h2p : (2 : ℝ) ^ (7 / 5 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (7 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hL75 : (L : ℝ) ^ (7 / 5 : ℝ) ≤ 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (t : ℝ) ^ (7 / 5 : ℝ) := by
      calc (L : ℝ) ^ (7 / 5 : ℝ) ≤ (2 * (P : ℝ) / (t : ℝ)) ^ (7 / 5 : ℝ) :=
            Real.rpow_le_rpow hL_pos.le hL_le (by norm_num)
        _ = (2 : ℝ) ^ (7 / 5 : ℝ) * ((P : ℝ) / (t : ℝ)) ^ (7 / 5 : ℝ) := by
            rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ 4 * ((P : ℝ) / (t : ℝ)) ^ (7 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (by positivity) _)
        _ = 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (t : ℝ) ^ (7 / 5 : ℝ) := by
            rw [Real.div_rpow hP_pos.le ht_pos.le]; ring
    have ht75 : (t : ℝ) ≤ (t : ℝ) ^ (7 / 5 : ℝ) := by
      calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (t : ℝ) ^ (7 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
    have hP14 : 4 * (P : ℝ) ^ (7 / 5 : ℝ) ≤ (P : ℝ) ^ (154 / 100 : ℝ) := by
      have hsplit : (P : ℝ) ^ (154 / 100 : ℝ) = (P : ℝ) ^ (7 / 5 : ℝ) * (P : ℝ) ^ (14 / 100 : ℝ) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have h14 : (4 : ℝ) ≤ (P : ℝ) ^ (14 / 100 : ℝ) := by
        have h5 := Real.rpow_le_rpow_of_exponent_le hP_ge1 (show (1 / 100 : ℝ) ≤ 14 / 100 by norm_num)
        linarith only [h5, hP100]
      rw [hsplit]; nlinarith only [h14, Real.rpow_pos_of_pos hP_pos (7 / 5 : ℝ)]
    calc (L : ℝ) ^ (7 / 5 : ℝ) ≤ 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (t : ℝ) ^ (7 / 5 : ℝ) := hL75
      _ ≤ (P : ℝ) ^ (154 / 100 : ℝ) / (t : ℝ) ^ (7 / 5 : ℝ) :=
          div_le_div_of_nonneg_right hP14 (by positivity)
      _ ≤ (P : ℝ) ^ (154 / 100 : ℝ) / (t : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) ht_pos ht75
      _ ≤ Y / (t : ℝ) := div_le_div_of_nonneg_right hYlo ht_pos.le
  have hc_hi : Y / (t : ℝ) ≤ (L : ℝ) ^ (21 / 4 : ℝ) := by
    have h2p : (2 : ℝ) ^ (21 / 4 : ℝ) ≤ 64 := by
      calc (2 : ℝ) ^ (21 / 4 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 64 := by norm_num
    have hL21 : (P : ℝ) ^ (21 / 4 : ℝ) / (64 * (t : ℝ) ^ (21 / 4 : ℝ)) ≤ (L : ℝ) ^ (21 / 4 : ℝ) := by
      calc (P : ℝ) ^ (21 / 4 : ℝ) / (64 * (t : ℝ) ^ (21 / 4 : ℝ))
          ≤ (P : ℝ) ^ (21 / 4 : ℝ) / ((2 : ℝ) ^ (21 / 4 : ℝ) * (t : ℝ) ^ (21 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg ht_pos.le _))
        _ = ((P : ℝ) / (2 * (t : ℝ))) ^ (21 / 4 : ℝ) := by
            rw [Real.div_rpow hP_pos.le (by positivity), Real.mul_rpow (by norm_num) ht_pos.le]
        _ ≤ (L : ℝ) ^ (21 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hL_ge (by norm_num)
    have hcmp : (P : ℝ) ^ (305 / 100 : ℝ) / (t : ℝ) ≤
        (P : ℝ) ^ (21 / 4 : ℝ) / (64 * (t : ℝ) ^ (21 / 4 : ℝ)) := by
      rw [div_le_div_iff₀ ht_pos (by positivity)]
      have ht4 : (t : ℝ) ^ (17 / 4 : ℝ) ≤ (P : ℝ) ^ (102 / 100 : ℝ) := by
        calc (t : ℝ) ^ (17 / 4 : ℝ) ≤ ((P : ℝ) ^ (24 / 100 : ℝ)) ^ (17 / 4 : ℝ) :=
              Real.rpow_le_rpow ht_pos.le ht_le (by norm_num)
          _ = (P : ℝ) ^ (102 / 100 : ℝ) := by rw [← Real.rpow_mul hP_pos.le]; norm_num
      have htsplit : (t : ℝ) ^ (21 / 4 : ℝ) = (t : ℝ) * (t : ℝ) ^ (17 / 4 : ℝ) := by
        calc (t : ℝ) ^ (21 / 4 : ℝ) = (t : ℝ) ^ (1 + 17 / 4 : ℝ) := by norm_num
          _ = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (17 / 4 : ℝ) := Real.rpow_add ht_pos _ _
          _ = (t : ℝ) * (t : ℝ) ^ (17 / 4 : ℝ) := by rw [Real.rpow_one]
      have hPsplit : (P : ℝ) ^ (21 / 4 : ℝ) =
          (P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (P : ℝ) ^ (118 / 100 : ℝ) := by
        rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; norm_num
      have h64 : (64 : ℝ) ≤ (P : ℝ) ^ (118 / 100 : ℝ) := by
        have h5 := Real.rpow_le_rpow_of_exponent_le hP_ge1 (show (1 / 100 : ℝ) ≤ 118 / 100 by norm_num)
        linarith only [h5, hP100]
      rw [htsplit, hPsplit]
      have h1 : (P : ℝ) ^ (305 / 100 : ℝ) * (64 * ((t : ℝ) * (t : ℝ) ^ (17 / 4 : ℝ))) ≤
          (P : ℝ) ^ (305 / 100 : ℝ) * (64 * ((t : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left ht4 ht_pos.le
      have h2 : (P : ℝ) ^ (305 / 100 : ℝ) * (64 * ((t : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ))) =
          64 * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (t : ℝ)) := by ring
      have h3 : 64 * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (t : ℝ)) ≤
          (P : ℝ) ^ (118 / 100 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right h64 (by positivity)
      have h4 : (P : ℝ) ^ (118 / 100 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (t : ℝ)) =
          (P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (P : ℝ) ^ (118 / 100 : ℝ) * (t : ℝ) := by ring
      linarith only [h1, h2, h3, h4]
    calc Y / (t : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) / (t : ℝ) := div_le_div_of_nonneg_right hYhi ht_pos.le
      _ ≤ (P : ℝ) ^ (21 / 4 : ℝ) / (64 * (t : ℝ) ^ (21 / 4 : ℝ)) := hcmp
      _ ≤ (L : ℝ) ^ (21 / 4 : ℝ) := hL21
  have huv := hU_exp hL1 (le_refl L) hw.1 hw_le hc_lo hc_hi
  have hL_ge_P75 : (P : ℝ) ^ (75 / 100 : ℝ) ≤ (L : ℝ) := by
    have h1 : (P : ℝ) ^ (76 / 100 : ℝ) / 2 ≤ (L : ℝ) := by
      have hhalf : (P : ℝ) / (2 * (t : ℝ)) = ((P : ℝ) / (t : ℝ)) / 2 := by ring
      linarith only [hL_ge, hP_over_t, hhalf]
    have h2 : (P : ℝ) ^ (76 / 100 : ℝ) = (P : ℝ) ^ (75 / 100 : ℝ) * (P : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    rw [h2] at h1
    have h3 : (P : ℝ) ^ (75 / 100 : ℝ) * 2 ≤ (P : ℝ) ^ (75 / 100 : ℝ) * (P : ℝ) ^ (1 / 100 : ℝ) := by
      nlinarith only [Real.rpow_pos_of_pos hP_pos (75 / 100 : ℝ), hP100]
    linarith only [h1, h3]
  have hL39 : (L : ℝ) ^ (39 / 40 : ℝ) ≤ 2 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ) := by
    have h1 : (L : ℝ) ^ (39 / 40 : ℝ) = (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      calc (L : ℝ) ^ (39 / 40 : ℝ) = (L : ℝ) ^ (1 + -(1 / 40 : ℝ)) := by norm_num
        _ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := Real.rpow_add hL_pos _ _
        _ = (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by rw [Real.rpow_one]
    have h2 : (L : ℝ) ^ (-(1 / 40 : ℝ)) ≤ (P : ℝ) ^ (-(15 / 1000 : ℝ)) := by
      calc (L : ℝ) ^ (-(1 / 40 : ℝ)) ≤ ((P : ℝ) ^ (75 / 100 : ℝ)) ^ (-(1 / 40 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hP_pos _) hL_ge_P75 (by norm_num)
        _ = (P : ℝ) ^ (-(75 / 4000 : ℝ)) := by rw [← Real.rpow_mul hP_pos.le]; congr 1; norm_num
        _ ≤ (P : ℝ) ^ (-(15 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    have hPeq : (P : ℝ) * (P : ℝ) ^ (-(15 / 1000 : ℝ)) = (P : ℝ) ^ (985 / 1000 : ℝ) := by
      calc (P : ℝ) * (P : ℝ) ^ (-(15 / 1000 : ℝ))
          = (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (-(15 / 1000 : ℝ)) := by rw [Real.rpow_one]
        _ = (P : ℝ) ^ (1 + -(15 / 1000 : ℝ)) := (Real.rpow_add hP_pos _ _).symm
        _ = (P : ℝ) ^ (985 / 1000 : ℝ) := by norm_num
    rw [h1]
    calc (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ))
        ≤ (2 * (P : ℝ) / (t : ℝ)) * (P : ℝ) ^ (-(15 / 1000 : ℝ)) :=
          mul_le_mul hL_le h2 (Real.rpow_nonneg hL_pos.le _) (by positivity)
      _ = 2 * ((P : ℝ) * (P : ℝ) ^ (-(15 / 1000 : ℝ))) / (t : ℝ) := by ring
      _ = 2 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ) := by rw [hPeq]
  calc ‖∑ m ∈ Finset.Ioc L w, e ((Y / (t : ℝ)) / (m : ℝ))‖
      ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := huv
    _ ≤ C0 * (2 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ)) := mul_le_mul_of_nonneg_left hL39 hC0.le
    _ = 2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ) := by ring

private lemma vaughan_dyadic_bilinear {C0 : ℝ} {P A B U Q : ℕ} {Y : ℝ}
    (hC0 : 0 < C0) (hPnat : 1000000 ≤ P) (hPA : P ≤ A) (hAB : A ≤ B) (hBP : B ≤ 2 * P)
    (hU1 : 1 ≤ U) (hU_ge : (P : ℝ) ^ (11 / 100 : ℝ) ≤ (U : ℝ))
    (hQ_le_2P : Q ≤ 2 * P) (hQ_le_r : (Q : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ))
    (hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y) (hYhi : Y ≤ (P : ℝ) ^ (305 / 100 : ℝ))
    (hbilP : ∀ A B M : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
      (P : ℝ) ^ (11 / 100 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) →
      ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
      ∀ α β : ℕ → ℝ, ∀ Bα Bβ : ℝ, 0 ≤ Bα → 0 ≤ Bβ →
      (∀ m ∈ Finset.Ioc M (2 * M), |α m| ≤ Bα) →
      (∀ r ∈ Finset.Ioc (A / (2 * M)) (B / M), |β r| ≤ Bβ) →
      ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc (A / m) (B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
        8 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ))
    (α β : ℕ → ℝ) (Bα Bβ : ℝ) (hBα : 0 ≤ Bα) (hBβ : 0 ≤ Bβ)
    (hα : ∀ m, U < m → m ≤ Q → |α m| ≤ Bα)
    (hβ : ∀ r, 1 ≤ r → r ≤ 2 * P → |β r| ≤ Bβ) :
    ‖∑ m ∈ Finset.Ioc U Q, ∑ r ∈ Finset.Ioc (A / m) (B / m),
      ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
      16 * Real.sqrt (6 + C0) * Bα * Bβ * (Real.log (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) := by
  let α' : ℕ → ℝ := fun m => if m ≤ Q then α m else 0
  set J : ℕ := Nat.log 2 (2 * P) + 1
  have hQ_lt : Q < U * 2 ^ J := by
    have h1 : 2 * P < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) (2 * P)
    have h3 : 2 ^ J ≤ U * 2 ^ J := Nat.le_mul_of_pos_left _ (by omega)
    omega
  let Jset := (Finset.range J).filter (fun j => U * 2 ^ j ≤ Q)
  have hcover : Finset.Ioc U Q ⊆ Jset.biUnion (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_biUnion]
    let S_j := (Finset.range (J + 1)).filter (fun j => U * 2 ^ j < m)
    have hSne : S_j.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hm.1⟩⟩
    let j := S_j.max' hSne
    have hj_mem : j ∈ S_j := Finset.max'_mem _ hSne
    simp only [S_j, Finset.mem_filter, Finset.mem_range] at hj_mem
    have hj_ltJ : j < J := by
      by_contra hge
      have hjeq : j = J := by omega
      rw [hjeq] at hj_mem; omega
    have hm_le : m ≤ 2 * (U * 2 ^ j) := by
      by_contra hgt
      have hmem1 : j + 1 ∈ S_j := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [pow_succ]; linarith⟩
      have := Finset.le_max' S_j (j + 1) hmem1
      omega
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_ltJ, by omega⟩,
      Finset.mem_Ioc.mpr ⟨hj_mem.2, hm_le⟩⟩
  have hdisj : Set.PairwiseDisjoint (Jset : Set ℕ) (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
    intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Ioc] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2le : 2 * (U * 2 ^ j1) ≤ U * 2 ^ j2 := by
        have hpw : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) hlt
        rw [pow_succ] at hpw; nlinarith only [hpw]
      omega
    · have h2le : 2 * (U * 2 ^ j2) ≤ U * 2 ^ j1 := by
        have hpw : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) hgt
        rw [pow_succ] at hpw; nlinarith only [hpw]
      omega
  have hsum_eq : ∑ m ∈ Finset.Ioc U Q, ∑ r ∈ Finset.Ioc (A / m) (B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
      ∑ j ∈ Jset, ∑ m ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
        ∑ r ∈ Finset.Ioc (A / m) (B / m),
          ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) := by
    rw [← Finset.sum_biUnion hdisj]
    have hsub_eq : ∑ m ∈ Finset.Ioc U Q, ∑ r ∈ Finset.Ioc (A / m) (B / m),
          ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Ioc U Q, ∑ r ∈ Finset.Ioc (A / m) (B / m),
          ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun m hm => by
        have hle : m ≤ Q := (Finset.mem_Ioc.mp hm).2
        refine Finset.sum_congr rfl fun r _ => by dsimp [α']; rw [if_pos hle]
    rw [hsub_eq]
    refine Finset.sum_subset hcover ?_
    intro m hm hmnot
    rw [Finset.mem_biUnion] at hm
    rcases hm with ⟨j, _, hmj⟩
    rw [Finset.mem_Ioc] at hmj
    have hgtU : U < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right U (by positivity)) hmj.1
    have hgtQ : ¬ m ≤ Q := fun hle => hmnot (Finset.mem_Ioc.mpr ⟨hgtU, hle⟩)
    refine Finset.sum_eq_zero fun r _ => by dsimp [α']; rw [if_neg hgtQ]; simp
  rw [hsum_eq]
  have hJcard : (Jset.card : ℝ) ≤ 2 * (Real.log (2 * (P : ℝ)) + 1) := by
    have hc1 : Jset.card ≤ J := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
    have hlog2 : (Nat.log 2 (2 * P) : ℝ) ≤ 2 * Real.log (2 * (P : ℝ)) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 (2 * P)) ≤ (2 * (P : ℝ)) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * P ≠ 0)
      have hlg := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow] at hlg
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith only [hlg, hl2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2 * P))]
    have hc2 : (Jset.card : ℝ) ≤ (Nat.log 2 (2 * P) : ℝ) + 1 := by exact_mod_cast hc1
    linarith only [hc2, hlog2]
  have hblk : ∀ j ∈ Jset,
      ‖∑ m ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
        ∑ r ∈ Finset.Ioc (A / m) (B / m),
          ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
        8 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by
    intro j hj
    simp only [Jset, Finset.mem_filter, Finset.mem_range] at hj
    set M := U * 2 ^ j
    have hMlo : (P : ℝ) ^ (11 / 100 : ℝ) ≤ (M : ℝ) :=
      le_trans hU_ge (by exact_mod_cast Nat.le_mul_of_pos_right U (by positivity))
    have hMhi : (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) := le_trans (by exact_mod_cast hj.2) hQ_le_r
    refine hbilP A B M hPA hAB hBP hMlo hMhi Y hYlo hYhi α' β Bα Bβ hBα hBβ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      dsimp [α']
      split_ifs with hle
      · exact hα m (lt_of_le_of_lt (Nat.le_mul_of_pos_right U (by positivity)) hm.1) hle
      · simp [hBα]
    · intro r hr
      rw [Finset.mem_Ioc] at hr
      exact hβ r (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hr.1))
        (le_trans hr.2 (le_trans (Nat.div_le_self B M) hBP))
  calc ‖∑ j ∈ Jset, ∑ m ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
          ∑ r ∈ Finset.Ioc (A / m) (B / m),
            ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖
      ≤ ∑ j ∈ Jset, ‖∑ m ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
          ∑ r ∈ Finset.Ioc (A / m) (B / m),
            ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Jset, (8 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) :=
        Finset.sum_le_sum hblk
    _ = (Jset.card : ℝ) * (8 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) := by simp
    _ ≤ (2 * (Real.log (2 * (P : ℝ)) + 1)) * (8 * Real.sqrt (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_right hJcard (by positivity)
    _ = 16 * Real.sqrt (6 + C0) * Bα * Bβ * (Real.log (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) := by ring

private lemma vaughan_typeII_split {P A B U Q : ℕ} {Y : ℝ}
    (hBP : B ≤ 2 * P) (hQ : Q = Nat.sqrt (2 * P)) (hU1 : 1 ≤ U) (_hUQ : U < Q) :
    ∑ n ∈ Finset.Ioc A B,
      ∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ)) =
    (∑ a ∈ Finset.Ioc U Q, ∑ b ∈ Finset.Ioc (A / a) (B / a),
      ((vaughanF U a * (if U < b then Λ b else 0) : ℝ) : ℂ) * e (Y / ((a * b : ℕ) : ℝ))) +
    (∑ b ∈ Finset.Ioc U Q, ∑ a ∈ Finset.Ioc (A / b) (B / b),
      ((Λ b * (if Q < a then vaughanF U a else 0) : ℝ) : ℂ) * e (Y / ((b * a : ℕ) : ℝ))) := by
  have h1 : ∀ n ∈ Finset.Ioc A B,
      ∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ)) =
      (∑ a ∈ Finset.Ioc U Q, if a ∣ n ∧ U < n / a then
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ)) else 0) +
      (∑ b ∈ Finset.Ioc U Q, if b ∣ n ∧ Q < n / b then
        ((Λ b * vaughanF U (n / b) : ℝ) : ℂ) * e (Y / (n : ℝ)) else 0) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun a => a ≤ Q)]
    congr 1
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨ha1, _⟩, hdvd, hU'⟩, haQ⟩; exact ⟨⟨by omega, haQ⟩, hdvd, hU'⟩
      · rintro ⟨⟨ha1, haQ⟩, hdvd, hU'⟩
        exact ⟨⟨⟨by omega, Nat.le_of_dvd (by omega) hdvd⟩, hdvd, hU'⟩, haQ⟩
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_nbij (fun a => n / a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at ha ⊢
        have haQ : Q < a := by omega
        have hleQ : n / a ≤ Q := by
          by_contra hgt
          have h1' : Q + 1 ≤ a := haQ
          have h2' : Q + 1 ≤ n / a := by omega
          have h3' : (Q + 1) * (Q + 1) ≤ a * (n / a) := Nat.mul_le_mul h1' h2'
          rw [Nat.mul_div_cancel' ha.1.2.1] at h3'
          have h4' : 2 * P < (Q + 1) * (Q + 1) := hQ ▸ Nat.lt_succ_sqrt (2 * P)
          omega
        have hdvd_b : n / a ∣ n := Nat.div_dvd_of_dvd ha.1.2.1
        have hdiv_b : n / (n / a) = a := Nat.div_div_self ha.1.2.1 (by omega)
        exact ⟨⟨ha.1.2.2, hleQ⟩, hdvd_b, by rw [hdiv_b]; exact haQ⟩
      · intro a1 ha1 a2 ha2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
        dsimp only at heq
        have h1' := Nat.mul_div_cancel' ha1.1.2.1
        have h2' := Nat.mul_div_cancel' ha2.1.2.1
        rw [heq] at h1'
        have hpos : 0 < n / a2 := by omega
        exact Nat.eq_of_mul_eq_mul_right hpos (h1'.trans h2'.symm)
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hb
        refine ⟨n / b, ?_, Nat.div_div_self hb.2.1 (by omega)⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have ha_dvd : n / b ∣ n := Nat.div_dvd_of_dvd hb.2.1
        have hdiv_a : n / (n / b) = b := Nat.div_div_self hb.2.1 (by omega)
        exact ⟨⟨⟨by omega, Nat.div_le_self n b⟩, ha_dvd, by rw [hdiv_a]; exact hb.1.1⟩, by omega⟩
      · intro a ha
        simp only [Finset.mem_filter] at ha
        rw [Nat.div_div_self ha.1.2.1 (by omega), mul_comm (vaughanF U a)]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ioc] at ha
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt_b : ∑ b ∈ Finset.Ioc (A / a) (B / a),
          ((vaughanF U a * (if U < b then Λ b else 0) : ℝ) : ℂ) * e (Y / ((a * b : ℕ) : ℝ)) =
        ∑ b ∈ (Finset.Ioc (A / a) (B / a)).filter (fun b => U < b),
          ((vaughanF U a * Λ b : ℝ) : ℂ) * e (Y / ((a * b : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [hfilt_b]
    refine Finset.sum_nbij (fun n => n / a) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      have hmul := Nat.mul_div_cancel' hn.2.1
      have hdiv := Nat.div_mul_le_self A a
      exact ⟨⟨by nlinarith only [hmul, hdiv, hn.1.1], Nat.div_le_div_right hn.1.2⟩, hn.2.2⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn1 hn2
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hn1.2.1, ← Nat.mul_div_cancel' hn2.2.1, heq]
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hb
      refine ⟨a * b, ?_, Nat.mul_div_cancel_left b (by omega)⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
      have hlo : A < a * b := by
        have hlt := Nat.lt_mul_div_succ A (show 0 < a by omega)
        have hle : A / a + 1 ≤ b := hb.1.1
        nlinarith only [hlt, hle]
      have hhi : a * b ≤ B := by
        have hle := Nat.div_mul_le_self B a
        nlinarith only [hle, hb.1.2]
      exact ⟨⟨hlo, hhi⟩, ⟨b, rfl⟩, by rw [Nat.mul_div_cancel_left b (by omega)]; exact hb.2⟩
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2.1]
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_Ioc] at hb
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt_a : ∑ a ∈ Finset.Ioc (A / b) (B / b),
          ((Λ b * (if Q < a then vaughanF U a else 0) : ℝ) : ℂ) * e (Y / ((b * a : ℕ) : ℝ)) =
        ∑ a ∈ (Finset.Ioc (A / b) (B / b)).filter (fun a => Q < a),
          ((Λ b * vaughanF U a : ℝ) : ℂ) * e (Y / ((b * a : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [hfilt_a]
    refine Finset.sum_nbij (fun n => n / b) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      have hmul := Nat.mul_div_cancel' hn.2.1
      have hdiv := Nat.div_mul_le_self A b
      exact ⟨⟨by nlinarith only [hmul, hdiv, hn.1.1], Nat.div_le_div_right hn.1.2⟩, hn.2.2⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn1 hn2
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hn1.2.1, ← Nat.mul_div_cancel' hn2.2.1, heq]
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at ha
      refine ⟨b * a, ?_, Nat.mul_div_cancel_left a (by omega)⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
      have hlo : A < b * a := by
        have hlt := Nat.lt_mul_div_succ A (show 0 < b by omega)
        have hle : A / b + 1 ≤ a := ha.1.1
        nlinarith only [hlt, hle]
      have hhi : b * a ≤ B := by
        have hle := Nat.div_mul_le_self B b
        nlinarith only [hle, ha.1.2]
      exact ⟨⟨hlo, hhi⟩, ⟨a, rfl⟩, by rw [Nat.mul_div_cancel_left a (by omega)]; exact ha.2⟩
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2.1]

private lemma prime_exp_sum_bound :
    ∀ᶠ P : ℕ in atTop, ∀ A B : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
      ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
        ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * e (Y / p)‖ ≤
          2 * (P : ℝ) ^ (499 / 500 : ℝ) := by
  obtain ⟨C0, hC0, hU_exp⟩ := inv_exp_sum_universal
  obtain ⟨Cdiv, hCdiv, hdiv_bd⟩ := divisors_card_bound
  have hbil := bilinear_block_bound hC0 hU_exp
  have hlog_small : ∀ᶠ P : ℕ in atTop, Real.log (2 * (P : ℝ)) + 1 ≤ (P : ℝ) ^ (1 / 2000 : ℝ) := by
    have hlo := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2000 by norm_num)).comp_tendsto
      ((tendsto_natCast_atTop_atTop).const_mul_atTop (show (0 : ℝ) < 2 by norm_num))).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have hpow : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 2000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlo, hpow.eventually (eventually_ge_atTop (4 : ℝ)), eventually_ge_atTop (10 : ℕ)] with P hlg hp4 hP10
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
    simp only [Function.comp, Real.norm_eq_abs] at hlg
    rw [abs_of_nonneg (Real.log_nonneg (by linarith only [hP1])), abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)] at hlg
    have h2p : (2 * (P : ℝ)) ^ (1 / 2000 : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2000 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hPpos.le]
      have h2 : (2 : ℝ) ^ (1 / 2000 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hPpos.le _)
    linarith only [hlg, hp4, h2p]
  let Kconst : ℝ := 1000 * (C0 + 1) * (Cdiv + 1) * (Real.sqrt (6 + C0) + 1)
  have hP_const : ∀ᶠ P : ℕ in atTop, Kconst ≤ (P : ℝ) ^ (1 / 1000 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 1000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop Kconst)
  have hP_big : ∀ᶠ P : ℕ in atTop, (1000000 : ℝ) ≤ (P : ℝ) ^ (1 / 100 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (1000000 : ℝ))
  filter_upwards [hbil, hlog_small, hP_const, hP_big, eventually_ge_atTop (1000000 : ℕ)] with
    P hbilP hlogP hPK hP100 hPnat A B hPA hAB hBP Y hYlo hYhi
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hlog2P_nn : 0 ≤ Real.log (2 * (P : ℝ)) := Real.log_nonneg (by linarith only [hP_ge1])
  have hLambda_bound : ‖∑ n ∈ Finset.Ioc A B, (Λ n : ℂ) * e (Y / (n : ℝ))‖ ≤ (P : ℝ) ^ (499 / 500 : ℝ) := by
    set U : ℕ := Nat.floor ((P : ℝ) ^ (12 / 100 : ℝ))
    have hU_le : (U : ℝ) ≤ (P : ℝ) ^ (12 / 100 : ℝ) := Nat.floor_le (Real.rpow_nonneg hP_pos.le _)
    have hU_ge : (P : ℝ) ^ (11 / 100 : ℝ) ≤ (U : ℝ) := by
      have h1 : (P : ℝ) ^ (12 / 100 : ℝ) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (P : ℝ) ^ (12 / 100 : ℝ) = (P : ℝ) ^ (11 / 100 : ℝ) * (P : ℝ) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have h3 : (1 : ℝ) ≤ (P : ℝ) ^ (11 / 100 : ℝ) := Real.one_le_rpow hP_ge1 (by norm_num)
      rw [h2] at h1; nlinarith only [h1, h3, hP100]
    have hU1 : 1 ≤ U := by
      have : (1 : ℝ) ≤ (U : ℝ) := le_trans (Real.one_le_rpow hP_ge1 (by norm_num)) hU_ge
      exact_mod_cast this
    have hU_lt_P : U < P := by
      have hPgt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
      have h1 : (P : ℝ) ^ (12 / 100 : ℝ) < (P : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hPgt1 (by norm_num)
      rw [Real.rpow_one] at h1
      have : (U : ℝ) < (P : ℝ) := lt_of_le_of_lt hU_le h1
      exact_mod_cast this
    have hU2_le : ((U * U : ℕ) : ℝ) ≤ (P : ℝ) ^ (24 / 100 : ℝ) := by
      push_cast
      have hsq : ((P : ℝ) ^ (12 / 100 : ℝ)) ^ 2 = (P : ℝ) ^ (24 / 100 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
      nlinarith only [hU_le, hsq, Real.rpow_nonneg hP_pos.le (12 / 100 : ℝ), Nat.cast_nonneg (α := ℝ) U]
    have hv_sum := vaughan_decomp_sum (A := A) (B := B) (Y := Y) hU1 (by omega)
    have hT1 : ‖∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ Finset.Ioc (A / d) (B / d), (Real.log (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖ ≤
        (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
      have hterm1 : ∀ d ∈ Finset.Icc 1 U,
          ‖(ArithmeticFunction.moebius d : ℂ) *
            ∑ m ∈ Finset.Ioc (A / d) (B / d), (Real.log (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖ ≤
            4 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ)) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        have hAd1 : 1 ≤ A / d := Nat.div_pos (by omega) (by omega)
        have hAdBd : A / d ≤ B / d := Nat.div_le_div_right hAB
        have hd_le : (d : ℝ) ≤ (P : ℝ) ^ (24 / 100 : ℝ) :=
          le_trans (by exact_mod_cast le_trans hd.2 (Nat.le_mul_of_pos_right U (by omega))) hU2_le
        have habel := norm_sum_log_mul_le hAd1 hAdBd (by positivity)
          (fun w hw => vaughan_typeI_inner_bound hC0 hU_exp hP_ge1 hP100 hPA hAB hBP hYlo hYhi hd.1 hd_le hw)
        have hlogBd : Real.log ((B / d : ℕ) : ℝ) ≤ Real.log (2 * (P : ℝ)) := by
          apply Real.log_le_log (by exact_mod_cast (show 0 < B / d by omega))
          have : B / d ≤ 2 * P := le_trans (Nat.div_le_self B d) hBP
          exact_mod_cast this
        rw [norm_mul]
        have h1 : ‖(ArithmeticFunction.moebius d : ℂ)‖ *
            ‖∑ m ∈ Finset.Ioc (A / d) (B / d), (Real.log (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖ ≤
            1 * (2 * Real.log ((B / d : ℕ) : ℝ) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (d : ℝ))) :=
          mul_le_mul hmu habel (norm_nonneg _) (by norm_num)
        have h2 : 2 * Real.log ((B / d : ℕ) : ℝ) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (d : ℝ)) ≤
            2 * Real.log (2 * (P : ℝ)) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hlogBd]) (by positivity)
        have h3 : 2 * Real.log (2 * (P : ℝ)) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (d : ℝ)) =
            4 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ)) := by ring
        linarith only [h1, h2, h3]
      have hharm : ∑ d ∈ Finset.Icc 1 U, (1 / (d : ℝ)) ≤ Real.log (2 * (P : ℝ)) + 1 := by
        have h1 := harmonic_le_log_add_one U hU1
        have h2 : Real.log (U : ℝ) ≤ Real.log (2 * (P : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hU1) (by exact_mod_cast (show U ≤ 2 * P by omega))
        linarith only [h1, h2]
      calc ‖∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
              ∑ m ∈ Finset.Ioc (A / d) (B / d), (Real.log (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖
          ≤ ∑ d ∈ Finset.Icc 1 U, ‖(ArithmeticFunction.moebius d : ℂ) *
              ∑ m ∈ Finset.Ioc (A / d) (B / d), (Real.log (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ))) :=
            Finset.sum_le_sum hterm1
        _ = (4 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ)) * ∑ d ∈ Finset.Icc 1 U, (1 / (d : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 2000 : ℝ) := by
            have ha : Real.log (2 * (P : ℝ)) ≤ (P : ℝ) ^ (1 / 2000 : ℝ) := by linarith only [hlogP]
            have h1 : 4 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) ≤
                4 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) := by
              have hnn : 0 ≤ 4 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) := by positivity
              nlinarith only [ha, hnn]
            exact mul_le_mul h1 (le_trans hharm hlogP) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 4 * C0 * (P : ℝ) ^ (986 / 1000 : ℝ) := by
            have heq : (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ) =
                (P : ℝ) ^ (986 / 1000 : ℝ) := by
              rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; norm_num
            calc (4 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 2000 : ℝ)
                = 4 * C0 * ((P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ)) := by ring
              _ = 4 * C0 * (P : ℝ) ^ (986 / 1000 : ℝ) := by rw [heq]
        _ ≤ (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
            have h4C : 12 * C0 ≤ (P : ℝ) ^ (12 / 1000 : ℝ) := by
              have hK1 : 12 * C0 ≤ Kconst := by
                dsimp [Kconst]
                have h1 : 1 ≤ Cdiv + 1 := by linarith only [hCdiv]
                have h2 : 1 ≤ Real.sqrt (6 + C0) + 1 := by linarith only [Real.sqrt_nonneg (6 + C0)]
                have h3 : 1 ≤ (Cdiv + 1) * (Real.sqrt (6 + C0) + 1) := by nlinarith only [h1, h2]
                nlinarith only [h3, hC0]
              have hP12 : (P : ℝ) ^ (1 / 1000 : ℝ) ≤ (P : ℝ) ^ (12 / 1000 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
              linarith only [hK1, hPK, hP12]
            have hsplit : (P : ℝ) ^ (499 / 500 : ℝ) = (P : ℝ) ^ (986 / 1000 : ℝ) * (P : ℝ) ^ (12 / 1000 : ℝ) := by
              rw [← Real.rpow_add hP_pos]; norm_num
            rw [hsplit]
            nlinarith only [h4C, Real.rpow_nonneg hP_pos.le (986 / 1000 : ℝ)]
    have hT2 : ‖∑ t ∈ Finset.Icc 1 (U * U), (vaughanC U U t : ℂ) *
        ∑ m ∈ Finset.Ioc (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))‖ ≤
        (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
      have hterm2 : ∀ t ∈ Finset.Icc 1 (U * U),
          ‖(vaughanC U U t : ℂ) * ∑ m ∈ Finset.Ioc (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))‖ ≤
            2 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (t : ℝ)) := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        have ht_le : (t : ℝ) ≤ (P : ℝ) ^ (24 / 100 : ℝ) := le_trans (by exact_mod_cast ht.2) hU2_le
        have hct : ‖(vaughanC U U t : ℂ)‖ ≤ Real.log (2 * (P : ℝ)) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h1 := abs_vaughanC_le U U t
          have ht_le2P : (t : ℝ) ≤ 2 * (P : ℝ) := by
            have h24 : (P : ℝ) ^ (24 / 100 : ℝ) ≤ (P : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
            rw [Real.rpow_one] at h24
            linarith only [ht_le, h24, hP_pos]
          have h2 : Real.log (t : ℝ) ≤ Real.log (2 * (P : ℝ)) :=
            Real.log_le_log (by exact_mod_cast ht.1) ht_le2P
          linarith only [h1, h2]
        have hinner := vaughan_typeI_inner_bound hC0 hU_exp hP_ge1 hP100 hPA hAB hBP hYlo hYhi ht.1 ht_le
          (Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hAB, le_refl _⟩)
        rw [norm_mul]
        have h1 := mul_le_mul hct hinner (norm_nonneg _) hlog2P_nn
        have h2 : Real.log (2 * (P : ℝ)) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ)) =
            2 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (t : ℝ)) := by ring
        linarith only [h1, h2]
      have hharm : ∑ t ∈ Finset.Icc 1 (U * U), (1 / (t : ℝ)) ≤ Real.log (2 * (P : ℝ)) + 1 := by
        have hU2_pos : 1 ≤ U * U := Nat.mul_pos hU1 hU1
        have h1 := harmonic_le_log_add_one (U * U) hU2_pos
        have hU2_le2P : ((U * U : ℕ) : ℝ) ≤ 2 * (P : ℝ) := by
          have h24 : (P : ℝ) ^ (24 / 100 : ℝ) ≤ (P : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
          rw [Real.rpow_one] at h24; linarith only [hU2_le, h24, hP_pos]
        have h2 : Real.log ((U * U : ℕ) : ℝ) ≤ Real.log (2 * (P : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hU2_pos) hU2_le2P
        linarith only [h1, h2]
      calc ‖∑ t ∈ Finset.Icc 1 (U * U), (vaughanC U U t : ℂ) *
              ∑ m ∈ Finset.Ioc (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))‖
          ≤ ∑ t ∈ Finset.Icc 1 (U * U), ‖(vaughanC U U t : ℂ) *
              ∑ m ∈ Finset.Ioc (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.Icc 1 (U * U), (2 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (t : ℝ))) :=
            Finset.sum_le_sum hterm2
        _ = (2 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ)) * ∑ t ∈ Finset.Icc 1 (U * U), (1 / (t : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 2000 : ℝ) := by
            have ha : Real.log (2 * (P : ℝ)) ≤ (P : ℝ) ^ (1 / 2000 : ℝ) := by linarith only [hlogP]
            have h1 : 2 * C0 * Real.log (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) ≤
                2 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) := by
              have hnn : 0 ≤ 2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) := by positivity
              nlinarith only [ha, hnn]
            exact mul_le_mul h1 (le_trans hharm hlogP) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * C0 * (P : ℝ) ^ (986 / 1000 : ℝ) := by
            have heq : (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ) =
                (P : ℝ) ^ (986 / 1000 : ℝ) := by
              rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; norm_num
            calc (2 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 2000 : ℝ)
                = 2 * C0 * ((P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ)) := by ring
              _ = 2 * C0 * (P : ℝ) ^ (986 / 1000 : ℝ) := by rw [heq]
        _ ≤ (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
            have h6C : 6 * C0 ≤ (P : ℝ) ^ (12 / 1000 : ℝ) := by
              have hK1 : 6 * C0 ≤ Kconst := by
                dsimp [Kconst]
                have h1 : 1 ≤ Cdiv + 1 := by linarith only [hCdiv]
                have h2 : 1 ≤ Real.sqrt (6 + C0) + 1 := by linarith only [Real.sqrt_nonneg (6 + C0)]
                have h3 : 1 ≤ (Cdiv + 1) * (Real.sqrt (6 + C0) + 1) := by nlinarith only [h1, h2]
                nlinarith only [h3, hC0]
              have hP12 : (P : ℝ) ^ (1 / 1000 : ℝ) ≤ (P : ℝ) ^ (12 / 1000 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
              linarith only [hK1, hPK, hP12]
            have hsplit : (P : ℝ) ^ (499 / 500 : ℝ) = (P : ℝ) ^ (986 / 1000 : ℝ) * (P : ℝ) ^ (12 / 1000 : ℝ) := by
              rw [← Real.rpow_add hP_pos]; norm_num
            rw [hsplit]
            nlinarith only [h6C, Real.rpow_nonneg hP_pos.le (986 / 1000 : ℝ)]
    have hT3 : ‖∑ n ∈ Finset.Ioc A B, ∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ))‖ ≤
        (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
      set Q : ℕ := Nat.sqrt (2 * P)
      have hQ_sq_le : Q * Q ≤ 2 * P := Nat.sqrt_le (2 * P)
      have hQ_le_r : (Q : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (Q : ℝ) ^ 2 ≤ 2 * (P : ℝ) := by rw [sq]; exact_mod_cast hQ_sq_le
        have h2 : (2 * (P : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 * (P : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
        nlinarith only [h1, h2, hP_pos, Nat.cast_nonneg (α := ℝ) Q, Real.rpow_nonneg hP_pos.le (1 / 2 : ℝ)]
      have hU_lt_Q : U < Q := by
        have hPgt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
        have h2 : (P : ℝ) ^ (24 / 100 : ℝ) < (P : ℝ) := by
          have hlt := Real.rpow_lt_rpow_of_exponent_lt hPgt1 (show (24 / 100 : ℝ) < 1 by norm_num)
          rwa [Real.rpow_one] at hlt
        have h3 : (U + 1) * (U + 1) ≤ 2 * P := by
          have hU2 : U * U < P := by exact_mod_cast lt_of_le_of_lt hU2_le h2
          nlinarith only [hU2, hU_lt_P]
        have h4 : U + 1 ≤ Q := Nat.le_sqrt.mpr h3
        omega
      rw [vaughan_typeII_split hBP rfl hU1 hU_lt_Q]
      set Bf : ℝ := 2 * Cdiv * (P : ℝ) ^ (1 / 1000 : ℝ)
      set Bl : ℝ := Real.log (2 * (P : ℝ))
      have hBf_nn : 0 ≤ Bf := by positivity
      have hvf_le : ∀ n, 1 ≤ n → n ≤ 2 * P → |vaughanF U n| ≤ Bf := by
        intro n hn1 hn2P
        have h1 := abs_vaughanF_le U n
        have h2 := hdiv_bd n hn1
        have h3 : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 1000 : ℝ) := by
          calc (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (2 * (P : ℝ)) ^ (1 / 1000 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn2P) (by norm_num)
            _ = (2 : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) := Real.mul_rpow (by norm_num) hP_pos.le
            _ ≤ 2 * (P : ℝ) ^ (1 / 1000 : ℝ) := by
                have h2le : (2 : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 := by
                  calc (2 : ℝ) ^ (1 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := Real.rpow_one 2
                exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hP_pos.le _)
        have h4 : Cdiv * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ Bf := by
          dsimp [Bf]; nlinarith only [hCdiv, h3]
        linarith only [h1, h2, h4]
      have hLam_le : ∀ n, 1 ≤ n → n ≤ 2 * P → |Λ n| ≤ Bl := by
        intro n hn1 hn2P
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact le_trans ArithmeticFunction.vonMangoldt_le_log
          (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn2P))
      have hQ_le_2P : Q ≤ 2 * P := Nat.sqrt_le_self (2 * P)
      have hpart1 := vaughan_dyadic_bilinear hC0 hPnat hPA hAB hBP hU1 hU_ge hQ_le_2P hQ_le_r hYlo hYhi hbilP
        (vaughanF U) (fun b => if U < b then Λ b else 0) Bf Bl hBf_nn hlog2P_nn
        (fun m hm1 hm2 => hvf_le m (by omega) (le_trans hm2 hQ_le_2P))
        (fun r hr1 hr2 => by
          split_ifs
          · exact hLam_le r hr1 hr2
          · simp [hlog2P_nn])
      have hpart2 := vaughan_dyadic_bilinear hC0 hPnat hPA hAB hBP hU1 hU_ge hQ_le_2P hQ_le_r hYlo hYhi hbilP
        (fun b => Λ b) (fun a => if Q < a then vaughanF U a else 0) Bl Bf hlog2P_nn hBf_nn
        (fun m hm1 hm2 => hLam_le m (by omega) (le_trans hm2 hQ_le_2P))
        (fun r hr1 hr2 => by
          split_ifs
          · exact hvf_le r hr1 hr2
          · simp [hBf_nn])
      have htri := norm_add_le
        (∑ a ∈ Finset.Ioc U Q, ∑ b ∈ Finset.Ioc (A / a) (B / a),
          ((vaughanF U a * (if U < b then Λ b else 0) : ℝ) : ℂ) * e (Y / ((a * b : ℕ) : ℝ)))
        (∑ b ∈ Finset.Ioc U Q, ∑ a ∈ Finset.Ioc (A / b) (B / b),
          ((Λ b * (if Q < a then vaughanF U a else 0) : ℝ) : ℂ) * e (Y / ((b * a : ℕ) : ℝ)))
      have hsum_bd : 32 * Real.sqrt (6 + C0) * Bf * Bl * (Real.log (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) ≤
          (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
        have h1 : Bl * (Real.log (2 * (P : ℝ)) + 1) ≤ (P : ℝ) ^ (1 / 1000 : ℝ) := by
          have ha : Bl ≤ (P : ℝ) ^ (1 / 2000 : ℝ) := by dsimp [Bl]; linarith only [hlogP]
          have hb : (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ) = (P : ℝ) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_add hP_pos]; norm_num
          have hc := mul_le_mul ha hlogP (by linarith only [hlog2P_nn]) (Real.rpow_nonneg hP_pos.le _)
          linarith only [hc, hb]
        have hconst : 3 * (64 * Real.sqrt (6 + C0) * Cdiv) ≤ Kconst := by
          dsimp [Kconst]
          have h1' : 1 ≤ C0 + 1 := by linarith only [hC0]
          have h2' : Cdiv ≤ Cdiv + 1 := by linarith
          have h3' : Real.sqrt (6 + C0) ≤ Real.sqrt (6 + C0) + 1 := by linarith
          have h4' : Real.sqrt (6 + C0) * Cdiv ≤ (Cdiv + 1) * (Real.sqrt (6 + C0) + 1) := by
            nlinarith only [h2', h3', Real.sqrt_nonneg (6 + C0), hCdiv]
          have h5' : (Cdiv + 1) * (Real.sqrt (6 + C0) + 1) ≤
              (C0 + 1) * ((Cdiv + 1) * (Real.sqrt (6 + C0) + 1)) := by
            have hnn : 0 ≤ (Cdiv + 1) * (Real.sqrt (6 + C0) + 1) := by positivity
            nlinarith only [h1', hnn]
          have h6' : 1000 * (C0 + 1) * (Cdiv + 1) * (Real.sqrt (6 + C0) + 1) =
              1000 * ((C0 + 1) * ((Cdiv + 1) * (Real.sqrt (6 + C0) + 1))) := by ring
          nlinarith only [h4', h5', h6', Real.sqrt_nonneg (6 + C0), hCdiv]
        have hPpow : (P : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) *
            (P : ℝ) ^ (199 / 200 : ℝ) = (P : ℝ) ^ (499 / 500 : ℝ) := by
          rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; norm_num
        have hstep1 : 32 * Real.sqrt (6 + C0) * Bf * Bl * (Real.log (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) =
            (64 * Real.sqrt (6 + C0) * Cdiv) * (Bl * (Real.log (2 * (P : ℝ)) + 1)) *
              ((P : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (199 / 200 : ℝ)) := by dsimp [Bf]; ring
        rw [hstep1]
        have hstep2 : (64 * Real.sqrt (6 + C0) * Cdiv) * (Bl * (Real.log (2 * (P : ℝ)) + 1)) ≤
            ((1 / 3 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul (by linarith only [hconst, hPK]) h1 (by positivity) (by positivity)
        have hstep3 := mul_le_mul_of_nonneg_right hstep2
          (mul_nonneg (Real.rpow_nonneg hP_pos.le (1 / 1000 : ℝ)) (Real.rpow_nonneg hP_pos.le (199 / 200 : ℝ)))
        have hstep4 : ((1 / 3 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) *
            ((P : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (199 / 200 : ℝ)) =
            (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
          rw [← hPpow]; ring
        linarith only [hstep3, hstep4]
      have hcomm : 16 * Real.sqrt (6 + C0) * Bl * Bf * (Real.log (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) =
          16 * Real.sqrt (6 + C0) * Bf * Bl * (Real.log (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) := by ring
      linarith only [htri, hpart1, hpart2, hcomm, hsum_bd]
    rw [hv_sum]
    have htri1 := norm_sub_le
      ((∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Ioc (A / d) (B / d), (Real.log (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))) -
        (∑ t ∈ Finset.Icc 1 (U * U), (vaughanC U U t : ℂ) *
          ∑ m ∈ Finset.Ioc (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))))
      (∑ n ∈ Finset.Ioc A B, ∑ a ∈ (Finset.Icc (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
          ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ)))
    have htri2 := norm_sub_le
      (∑ d ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Ioc (A / d) (B / d), (Real.log (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ)))
      (∑ t ∈ Finset.Icc 1 (U * U), (vaughanC U U t : ℂ) *
          ∑ m ∈ Finset.Ioc (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ)))
    linarith only [htri1, htri2, hT1, hT2, hT3]
  have hprime_eq : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * e (Y / p) =
      (∑ n ∈ Finset.Ioc A B, (Λ n : ℂ) * e (Y / (n : ℝ))) -
      (∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ))) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc A B) Nat.Prime
      (fun n => (Λ n : ℂ) * e (Y / (n : ℝ)))).symm
    have h2 : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Λ p : ℂ) * e (Y / (p : ℝ)) =
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * e (Y / (p : ℝ)) :=
      Finset.sum_congr rfl fun p hp => by
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    rw [← h2]
    exact eq_sub_of_add_eq h1.symm
  have hnonprime : ‖∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ))‖ ≤
      (P : ℝ) ^ (499 / 500 : ℝ) := by
    have hsub : (Finset.Ioc A B).filter (fun n => ¬ n.Prime) ⊆ (Finset.Icc 1 (2 * P)).filter (fun n => ¬ n.Prime) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, by omega⟩, hn.2⟩
    have hst := (psi_sub_theta_le (2 * P) (by omega)).2
    have hsum_eq : ∑ n ∈ (Finset.Icc 1 (2 * P)).filter (fun n => ¬ n.Prime), Λ n =
        psi (2 * P) - theta (2 * P) := by
      unfold psi theta
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * P)) Nat.Prime (fun n => Λ n)
      have h2 : ∑ p ∈ (Finset.Icc 1 (2 * P)).filter Nat.Prime, Real.log p =
          ∑ p ∈ (Finset.Icc 1 (2 * P)).filter Nat.Prime, Λ p :=
        Finset.sum_congr rfl fun p hp =>
          (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
      linarith only [h1, h2]
    have hbd1 : ‖∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ))‖ ≤
        2 * Real.sqrt (2 * (P : ℝ)) * (Real.log (2 * (P : ℝ)) + 1) ^ 2 := by
      calc ‖∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ))‖
          ≤ ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ n.Prime), ‖(Λ n : ℂ) * e (Y / (n : ℝ))‖ := norm_sum_le _ _
        _ = ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ n.Prime), Λ n :=
            Finset.sum_congr rfl fun n _ => by
              rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ ∑ n ∈ (Finset.Icc 1 (2 * P)).filter (fun n => ¬ n.Prime), Λ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ = psi (2 * P) - theta (2 * P) := hsum_eq
        _ ≤ 2 * Real.sqrt ((2 * P : ℕ) : ℝ) * (Real.log ((2 * P : ℕ) : ℝ) + 1) ^ 2 := hst
        _ = 2 * Real.sqrt (2 * (P : ℝ)) * (Real.log (2 * (P : ℝ)) + 1) ^ 2 := by push_cast; rfl
    have hsq2 : 2 * Real.sqrt (2 * (P : ℝ)) ≤ 4 * (P : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (P : ℝ)]
      have hsq : Real.sqrt 2 ≤ 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      nlinarith only [hsq, Real.rpow_nonneg hP_pos.le (1 / 2 : ℝ)]
    have hlog2 : (Real.log (2 * (P : ℝ)) + 1) ^ 2 ≤ (P : ℝ) ^ (1 / 1000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by linarith only [hlog2P_nn]) hlogP 2
      have h2 : ((P : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 = (P : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
      linarith only [h1, h2]
    have h4le : (4 : ℝ) ≤ (P : ℝ) ^ (497 / 1000 : ℝ) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hP_ge1 (show (1 / 100 : ℝ) ≤ 497 / 1000 by norm_num)
      linarith only [hle, hP100]
    have hPsplit : (P : ℝ) ^ (499 / 500 : ℝ) =
        (P : ℝ) ^ (497 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; norm_num
    have h2 : 2 * Real.sqrt (2 * (P : ℝ)) * (Real.log (2 * (P : ℝ)) + 1) ^ 2 ≤
        (4 * (P : ℝ) ^ (1 / 2 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) :=
      mul_le_mul hsq2 hlog2 (sq_nonneg _) (by positivity)
    have h3 : (4 * (P : ℝ) ^ (1 / 2 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) ≤
        ((P : ℝ) ^ (497 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) := by
      have hnn : 0 ≤ (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) := by positivity
      nlinarith only [h4le, hnn]
    linarith only [hbd1, h2, h3, hPsplit]
  rw [hprime_eq]
  have htri := norm_sub_le (∑ n ∈ Finset.Ioc A B, (Λ n : ℂ) * e (Y / (n : ℝ)))
    (∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ)))
  linarith only [htri, hLambda_bound, hnonprime]

/- ### Section 5: Elementary Fejér Approximation, Ranges 2 & 3, and `OMA.solution` -/

private noncomputable def fejerS (M : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ Finset.Ico 1 M, (1 - (h : ℝ) / M) * Real.sin (2 * Real.pi * h * t) / (Real.pi * h)

private noncomputable def fejerF (K : ℕ) (t : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, e ((j : ℝ) * t)‖ ^ 2

private lemma fejerF_nonneg (K : ℕ) (t : ℝ) : 0 ≤ fejerF K t := by
  unfold fejerF; positivity

private lemma fejerF_eq_cos (K : ℕ) (hK : 1 ≤ K) (t : ℝ) :
    fejerF K t = 1 + 2 * ∑ h ∈ Finset.Ico 1 K, (1 - (h : ℝ) / K) * Real.cos (2 * Real.pi * h * t) := by
  unfold fejerF
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hexp : ‖∑ j ∈ Finset.range K, e ((j : ℝ) * t)‖ ^ 2 =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, Real.cos (2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t) := by
    have hmul := Complex.mul_conj' (∑ j ∈ Finset.range K, e ((j : ℝ) * t))
    have hre_eq : (‖∑ j ∈ Finset.range K, e ((j : ℝ) * t)‖ ^ 2 : ℝ) =
        ((∑ j ∈ Finset.range K, e ((j : ℝ) * t)) * starRingEnd ℂ (∑ k ∈ Finset.range K, e ((k : ℝ) * t))).re := by
      have := congr_arg Complex.re hmul
      simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using this.symm
    rw [hre_eq, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← e_sub]
    unfold e
    rw [show (2 : ℂ) * Real.pi * Complex.I * (((j : ℝ) * t - (k : ℝ) * t : ℝ) : ℂ) =
      ((2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  rw [hexp]
  -- Group pairs (j, k) by j = k, j > k (h = j - k), j < k (h = k - j)
  have hsum_split : ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        Real.cos (2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t) =
      (K : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 K, ((K - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * h * t) := by
    have hrow : ∀ j ∈ Finset.range K,
        ∑ k ∈ Finset.range K, Real.cos (2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t) =
        1 + ∑ h ∈ Finset.Ico 1 (j + 1), Real.cos (2 * Real.pi * h * t) +
            ∑ h ∈ Finset.Ico 1 (K - j), Real.cos (2 * Real.pi * h * t) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun k => k = j)]
      have hdiag : ∑ k ∈ (Finset.range K).filter (fun k => k = j),
          Real.cos (2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t) = 1 := by
        rw [show (Finset.range K).filter (fun k => k = j) = {j} by
          ext k; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩]
        simp
      rw [hdiag]
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range K).filter (fun k => ¬ k = j)) (fun k => k < j)]
      have hf1 : ((Finset.range K).filter (fun k => ¬ k = j)).filter (fun k => k < j) =
          (Finset.range K).filter (fun k => k < j) := by
        ext k; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
      have hf2 : ((Finset.range K).filter (fun k => ¬ k = j)).filter (fun k => ¬ k < j) =
          (Finset.range K).filter (fun k => j < k) := by
        ext k; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
      rw [hf1, hf2, ← add_assoc]; congr 1; congr 1
      · refine Finset.sum_nbij (fun k => j - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk1 hk2
          dsimp only at heq; omega
        · intro h hh; simp only [Finset.mem_coe, Finset.mem_Ico] at hh
          refine ⟨j - h, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
        · intro k hk; simp only [Finset.mem_filter] at hk
          rw [Nat.cast_sub hk.2.le]
      · refine Finset.sum_nbij (fun k => k - j) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk1 hk2
          dsimp only at heq; omega
        · intro h hh; simp only [Finset.mem_coe, Finset.mem_Ico] at hh
          refine ⟨j + h, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
        · intro k hk; simp only [Finset.mem_filter] at hk
          rw [Nat.cast_sub hk.2.le, ← Real.cos_neg]; congr 1; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsum1 : ∑ j ∈ Finset.range K, ∑ h ∈ Finset.Ico 1 (j + 1), Real.cos (2 * Real.pi * h * t) =
        ∑ h ∈ Finset.Ico 1 K, ((K - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * h * t) := by
      have ha : ∀ j ∈ Finset.range K,
          ∑ h ∈ Finset.Ico 1 (j + 1), Real.cos (2 * Real.pi * h * t) =
          ∑ h ∈ Finset.Ico 1 K, if h ≤ j then Real.cos (2 * Real.pi * h * t) else 0 := by
        intro j hj; rw [Finset.mem_range] at hj
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext h; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Ico] at hh
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : (Finset.range K).filter (fun j => h ≤ j) = Finset.Ico h K := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]
    have hsum2 : ∑ j ∈ Finset.range K, ∑ h ∈ Finset.Ico 1 (K - j), Real.cos (2 * Real.pi * h * t) =
        ∑ h ∈ Finset.Ico 1 K, ((K - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * h * t) := by
      have ha : ∀ j ∈ Finset.range K,
          ∑ h ∈ Finset.Ico 1 (K - j), Real.cos (2 * Real.pi * h * t) =
          ∑ h ∈ Finset.Ico 1 K, if j + h < K then Real.cos (2 * Real.pi * h * t) else 0 := by
        intro j hj; rw [Finset.mem_range] at hj
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext h; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Ico] at hh
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : (Finset.range K).filter (fun j => j + h < K) = Finset.range (K - h) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    rw [hsum1, hsum2]; ring
  rw [hsum_split, mul_add, one_div, inv_mul_cancel₀ hK_pos.ne']
  congr 1
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mem_Ico] at hh
  rw [Nat.cast_sub hh.2.le]
  field_simp [hK_pos.ne']

private lemma hasDerivAt_fejerS_add (M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    HasDerivAt (fun x => fejerS M x + x) (fejerF M t) t := by
  rw [fejerF_eq_cos M hM t]
  have hsum : HasDerivAt (fun x => fejerS M x)
      (∑ h ∈ Finset.Ico 1 M, 2 * (1 - (h : ℝ) / M) * Real.cos (2 * Real.pi * h * t)) t := by
    unfold fejerS
    have hfun : (fun x => ∑ h ∈ Finset.Ico 1 M,
          (1 - (h : ℝ) / M) * Real.sin (2 * Real.pi * h * x) / (Real.pi * h)) =
        ∑ h ∈ Finset.Ico 1 M, fun x =>
          ((1 - (h : ℝ) / M) / (Real.pi * h)) * Real.sin ((2 * Real.pi * h) * x) := by
      ext x; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun h _ => by ring
    rw [hfun]
    have hd := HasDerivAt.sum (u := Finset.Ico 1 M)
      (A := fun h x => ((1 - (h : ℝ) / M) / (Real.pi * h)) * Real.sin ((2 * Real.pi * h) * x))
      (A' := fun h => 2 * (1 - (h : ℝ) / M) * Real.cos (2 * Real.pi * h * t))
      (x := t) (fun h hh => by
        rw [Finset.mem_Ico] at hh
        have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh.1
        have hlin : HasDerivAt (fun x => (2 * Real.pi * h) * x) (2 * Real.pi * h) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (h : ℝ))
        have hsin : HasDerivAt (fun x => Real.sin ((2 * Real.pi * h) * x))
            (Real.cos ((2 * Real.pi * h) * t) * (2 * Real.pi * h)) t :=
          (Real.hasDerivAt_sin ((2 * Real.pi * h) * t)).comp t hlin
        have hmul := hsin.const_mul ((1 - (h : ℝ) / M) / (Real.pi * h))
        have hval : ((1 - (h : ℝ) / M) / (Real.pi * h)) * (Real.cos ((2 * Real.pi * h) * t) * (2 * Real.pi * h)) =
            2 * (1 - (h : ℝ) / M) * Real.cos (2 * Real.pi * h * t) := by
          field_simp [Real.pi_pos.ne', hh_pos.ne']
        rwa [hval] at hmul)
    simpa [Finset.sum_apply] using hd
  have h1 := hsum.add (hasDerivAt_id t)
  have hval : (∑ h ∈ Finset.Ico 1 M, 2 * (1 - (h : ℝ) / M) * Real.cos (2 * Real.pi * h * t)) + 1 =
      1 + 2 * ∑ h ∈ Finset.Ico 1 M, (1 - (h : ℝ) / M) * Real.cos (2 * Real.pi * h * t) := by
    rw [Finset.mul_sum, add_comm]
    congr 1; refine Finset.sum_congr rfl fun h _ => by ring
  rwa [hval] at h1

private lemma fejerF_le_inv_sin_sq (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    fejerF M t ≤ 1 / ((M : ℝ) * (Real.sin (Real.pi * t)) ^ 2) := by
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hnorm_1sub : ‖1 - e t‖ = 2 * Real.sin (Real.pi * t) := by
    have he_eq : e t = (Real.cos (2 * (Real.pi * t)) : ℂ) + (Real.sin (2 * (Real.pi * t)) : ℂ) * Complex.I := by
      unfold e
      rw [show (2 : ℂ) * Real.pi * Complex.I * t = ((2 * (Real.pi * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (1 - e t).re = 2 * (Real.sin (Real.pi * t)) ^ 2 := by
      rw [he_eq]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have him : (1 - e t).im = -2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      rw [he_eq]
      simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add]
      rw [Real.sin_two_mul]; ring
    have hsq : ‖1 - e t‖ ^ 2 = (2 * Real.sin (Real.pi * t)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hpyth := Real.sin_sq_add_cos_sq (Real.pi * t)
      nlinarith [sq_nonneg (Real.sin (Real.pi * t))]
    nlinarith [norm_nonneg (1 - e t), hsin_pos]
  have hgeom : (1 - e t) * ∑ j ∈ Finset.range M, e ((j : ℝ) * t) = 1 - e ((M : ℝ) * t) := by
    have hpow : ∀ j : ℕ, e ((j : ℝ) * t) = (e t) ^ j := by
      intro j
      induction j with
      | zero => unfold e; simp
      | succ j ih =>
        rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun j _ => hpow j, hpow M]
    have := mul_geom_sum (e t) M
    linear_combination -this
  have hsum_norm : ‖∑ j ∈ Finset.range M, e ((j : ℝ) * t)‖ ≤ 1 / Real.sin (Real.pi * t) := by
    have h1 : ‖1 - e t‖ * ‖∑ j ∈ Finset.range M, e ((j : ℝ) * t)‖ = ‖1 - e ((M : ℝ) * t)‖ := by
      rw [← norm_mul, hgeom]
    have h2 : ‖1 - e ((M : ℝ) * t)‖ ≤ 2 := by
      calc ‖1 - e ((M : ℝ) * t)‖ ≤ ‖(1 : ℂ)‖ + ‖e ((M : ℝ) * t)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_e]; norm_num
    rw [hnorm_1sub] at h1
    rw [le_div_iff₀ hsin_pos]; linarith
  unfold fejerF
  have hsq : ‖∑ j ∈ Finset.range M, e ((j : ℝ) * t)‖ ^ 2 ≤ (1 / Real.sin (Real.pi * t)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc (1 / (M : ℝ)) * ‖∑ j ∈ Finset.range M, e ((j : ℝ) * t)‖ ^ 2
      ≤ (1 / (M : ℝ)) * (1 / Real.sin (Real.pi * t)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / ((M : ℝ) * (Real.sin (Real.pi * t)) ^ 2) := by ring

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hcos : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsin : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  linarith

private lemma fejer_B1_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |(1 / 2 - t) - fejerS 200000 t| ≤ 18 / 1000 + (1 / 10) * fejerF 20 t := by
  let g : ℝ → ℝ := fun x => fejerS 200000 x + x
  have hg_deriv : ∀ x, HasDerivAt g (fejerF 200000 x) x := fun x =>
    hasDerivAt_fejerS_add 200000 (by norm_num) x
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun x => (hg_deriv x).differentiableAt)
    (fun x => by rw [(hg_deriv x).deriv]; exact fejerF_nonneg 200000 x)
  have hg0 : g 0 = 0 := by dsimp [g, fejerS]; simp
  have hg1 : g 1 = 1 := by
    dsimp [g, fejerS]
    have h0 : ∑ h ∈ Finset.Ico (1 : ℕ) 200000,
        (1 - (h : ℝ) / 200000) * Real.sin (2 * Real.pi * h * 1) / (Real.pi * h) = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      have hs : Real.sin (2 * Real.pi * (h : ℝ) * 1) = 0 := by
        rw [mul_one, show 2 * Real.pi * (h : ℝ) = ((2 * h : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * h)
      rw [hs]; ring
    rw [h0, zero_add]
  have hg_half : g (1 / 2) = 1 / 2 := by
    dsimp [g, fejerS]
    have h0 : ∑ h ∈ Finset.Ico (1 : ℕ) 200000,
        (1 - (h : ℝ) / 200000) * Real.sin (2 * Real.pi * h * (1 / 2)) / (Real.pi * h) = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      have hs : Real.sin (2 * Real.pi * (h : ℝ) * (1 / 2)) = 0 := by
        rw [show 2 * Real.pi * (h : ℝ) * (1 / 2) = (h : ℝ) * Real.pi by ring]
        exact Real.sin_nat_mul_pi h
      rw [hs]; ring
    rw [h0, zero_add]
  have hg_bounds : 0 ≤ g t ∧ g t ≤ 1 := ⟨hg0 ▸ hg_mono ht0, hg1 ▸ hg_mono ht1.le⟩
  have hdiff_eq : (1 / 2 - t) - fejerS 200000 t = 1 / 2 - g t := by dsimp [g]; ring
  rw [hdiff_eq]
  by_cases hmid : 1 / 120 ≤ t ∧ t ≤ 119 / 120
  · have hderiv_le : ∀ x ∈ Set.Icc (1 / 120 : ℝ) (119 / 120), deriv g x ≤ 18 / 1000 := by
      intro x hx
      rw [(hg_deriv x).deriv]
      have h1 := fejerF_le_inv_sin_sq 200000 (by norm_num) (t := x) (by linarith [hx.1]) (by linarith [hx.2])
      have hsin_ge : 1 / 60 ≤ Real.sin (Real.pi * x) := by
        by_cases hx2 : x ≤ 1 / 2
        · linarith [two_mul_le_sin_pi (by linarith [hx.1]) hx2, hx.1]
        · have hx2' : 1 - x ≤ 1 / 2 := by linarith
          have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
            rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
          rw [hsym]
          linarith [two_mul_le_sin_pi (by linarith [hx.2]) hx2', hx.2]
      have hsq : (1 / 60 : ℝ) ^ 2 ≤ (Real.sin (Real.pi * x)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hsin_ge 2
      have h2 : 1 / ((200000 : ℝ) * (Real.sin (Real.pi * x)) ^ 2) ≤ 1 / ((200000 : ℝ) * (1 / 60 : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h3 : 1 / ((200000 : ℝ) * (1 / 60 : ℝ) ^ 2) = 18 / 1000 := by norm_num
      linarith only [h1, h2, h3]
    have hlip : |g t - g (1 / 2)| ≤ 18 / 1000 := by
      by_cases hle : t ≤ 1 / 2
      · have hbd := deriv_bounds_of_second_deriv hle
          (fun x _ => (hg_deriv x).differentiableAt)
          (fun x _ => by rw [(hg_deriv x).deriv]; exact fejerF_nonneg 200000 x)
          (fun x hx => hderiv_le x ⟨le_trans hmid.1 hx.1, le_trans hx.2 (by norm_num)⟩)
        rw [abs_of_nonpos (by linarith [hbd.1])]
        nlinarith [hbd.2, hmid.1]
      · have hge : 1 / 2 ≤ t := le_of_not_ge hle
        have hbd := deriv_bounds_of_second_deriv hge
          (fun x _ => (hg_deriv x).differentiableAt)
          (fun x _ => by rw [(hg_deriv x).deriv]; exact fejerF_nonneg 200000 x)
          (fun x hx => hderiv_le x ⟨le_trans (by norm_num) hx.1, le_trans hx.2 hmid.2⟩)
        rw [abs_of_nonneg (by linarith [hbd.1])]
        nlinarith [hbd.2, hmid.2]
    rw [hg_half, abs_sub_comm] at hlip
    have hf20 := fejerF_nonneg 20 t
    linarith
  · -- Near 0 or 1: |1/2 - g t| ≤ 1/2 and fejerF 20 t ≥ 5
    have htriv : |1 / 2 - g t| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hF20 : 5 ≤ fejerF 20 t := by
      have hre_ge : ∀ j ∈ Finset.range 20, (1 / 2 : ℝ) ≤ (e ((j : ℝ) * t)).re := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hre : (e ((j : ℝ) * t)).re = Real.cos (2 * Real.pi * (j : ℝ) * t) := by
          unfold e
          rw [show (2 : ℂ) * Real.pi * Complex.I * (((j : ℝ) * t : ℝ) : ℂ) =
            ((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        rw [hre]
        have hj19 : (j : ℝ) ≤ 19 := by exact_mod_cast (show j ≤ 19 by omega)
        have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        have h2pj : 2 * Real.pi * (j : ℝ) ≤ 120 := by
          nlinarith only [hpi, hj19, Real.pi_pos, Nat.cast_nonneg (α := ℝ) j]
        have h2pj_nn : 0 ≤ 2 * Real.pi * (j : ℝ) := by positivity
        have hcase : t < 1 / 120 ∨ 119 / 120 < t := by
          by_contra h
          exact hmid ⟨by linarith [not_or.mp h |>.1], by linarith [not_or.mp h |>.2]⟩
        rcases hcase with hlt | hgt
        · have hx : |2 * Real.pi * (j : ℝ) * t| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg h2pj_nn ht0)]
            nlinarith only [h2pj, h2pj_nn, hlt, ht0]
          have hx2 : (2 * Real.pi * (j : ℝ) * t) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith only [hx, abs_nonneg (2 * Real.pi * (j : ℝ) * t)]
          linarith [one_sub_sq_div_two_le_cos (2 * Real.pi * (j : ℝ) * t)]
        · have hcos_eq : Real.cos (2 * Real.pi * (j : ℝ) * t) = Real.cos (2 * Real.pi * (j : ℝ) * (1 - t)) := by
            calc Real.cos (2 * Real.pi * (j : ℝ) * t)
                = Real.cos (2 * Real.pi * (j : ℝ) * t - (j : ℕ) * (2 * Real.pi)) :=
                  (Real.cos_sub_nat_mul_two_pi _ j).symm
              _ = Real.cos (-(2 * Real.pi * (j : ℝ) * (1 - t))) := by congr 1; ring
              _ = Real.cos (2 * Real.pi * (j : ℝ) * (1 - t)) := Real.cos_neg _
          rw [hcos_eq]
          have hx : |2 * Real.pi * (j : ℝ) * (1 - t)| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg h2pj_nn (by linarith only [ht1]))]
            nlinarith only [h2pj, h2pj_nn, hgt, ht1]
          have hx2 : (2 * Real.pi * (j : ℝ) * (1 - t)) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith only [hx, abs_nonneg (2 * Real.pi * (j : ℝ) * (1 - t))]
          linarith [one_sub_sq_div_two_le_cos (2 * Real.pi * (j : ℝ) * (1 - t))]
      have hsum_re : (10 : ℝ) ≤ (∑ j ∈ Finset.range 20, e ((j : ℝ) * t)).re := by
        rw [Complex.re_sum]
        calc (10 : ℝ) = ∑ _j ∈ Finset.range 20, (1 / 2 : ℝ) := by norm_num
          _ ≤ ∑ j ∈ Finset.range 20, (e ((j : ℝ) * t)).re := Finset.sum_le_sum hre_ge
      have hnorm : (10 : ℝ) ≤ ‖∑ j ∈ Finset.range 20, e ((j : ℝ) * t)‖ :=
        le_trans hsum_re (Complex.re_le_norm _)
      unfold fejerF
      have hsq : (10 : ℝ) ^ 2 ≤ ‖∑ j ∈ Finset.range 20, e ((j : ℝ) * t)‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hnorm 2
      norm_num at hsq ⊢; linarith
    linarith

private lemma fejer_prime_sum_bounds {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {X : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (hexp : ∀ h ∈ Finset.Ico (1 : ℕ) 200000,
      ‖∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))‖ ≤ E) :
    |∑ p ∈ S, Real.log p * fejerS 200000 (((X % p : ℕ) : ℝ) / p)| ≤ 200000 * E ∧
    |∑ p ∈ S, Real.log p * (fejerF 20 (((X % p : ℕ) : ℝ) / p) - 1)| ≤ 40 * E := by
  have he_mod : ∀ p ∈ S, ∀ h : ℕ,
      e ((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ))) = e (((h : ℝ) * (X : ℝ)) / (p : ℝ)) := by
    intro p hp h
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
    set q : ℕ := X / p
    have hdiv : (X : ℝ) = (p : ℝ) * (q : ℝ) + ((X % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod X p).symm
    have heq : ((h : ℝ) * (X : ℝ)) / (p : ℝ) =
        (h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)) + (((h * q : ℕ) : ℤ) : ℝ) := by
      rw [hdiv]; push_cast; field_simp [hp_pos.ne']; ring
    rw [heq, e_add_int]
  constructor
  · have hswap : ∑ p ∈ S, Real.log p * fejerS 200000 (((X % p : ℕ) : ℝ) / p) =
        ∑ h ∈ Finset.Ico (1 : ℕ) 200000, ((1 - (h : ℝ) / 200000) / (Real.pi * h)) *
          (∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im := by
      unfold fejerS
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← he_mod p hp h]
      have him : ((Real.log p : ℂ) * e ((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)))).im =
          Real.log p * Real.sin (2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ))) := by
        unfold e
        rw [show (2 : ℂ) * Real.pi * Complex.I * (((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
          ((2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
          Complex.I_re, mul_zero, zero_mul, Complex.I_im, mul_one, zero_add, add_zero]
      rw [him]; ring
    rw [hswap]
    calc |∑ h ∈ Finset.Ico (1 : ℕ) 200000, ((1 - (h : ℝ) / 200000) / (Real.pi * h)) *
            (∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im|
        ≤ ∑ h ∈ Finset.Ico (1 : ℕ) 200000, |((1 - (h : ℝ) / 200000) / (Real.pi * h)) *
            (∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ Finset.Ico (1 : ℕ) 200000, E := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [abs_mul]
          have hhh := Finset.mem_Ico.mp hh
          have hcoef : |(1 - (h : ℝ) / 200000) / (Real.pi * h)| ≤ 1 := by
            have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhh.1
            have h1 : 0 ≤ (1 - (h : ℝ) / 200000) / (Real.pi * h) := by
              apply div_nonneg _ (mul_pos Real.pi_pos hh_pos).le
              have : (h : ℝ) ≤ 200000 := by exact_mod_cast hhh.2.le
              linarith
            rw [abs_of_nonneg h1, div_le_one (mul_pos Real.pi_pos hh_pos)]
            have h1' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhh.1
            have h2' : 0 ≤ (h : ℝ) / 200000 := by positivity
            nlinarith [Real.pi_gt_three]
          have him_le : |(∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im| ≤ E :=
            le_trans (Complex.abs_im_le_norm _) (hexp h hh)
          calc |(1 - (h : ℝ) / 200000) / (Real.pi * h)| *
                |(∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im|
              ≤ 1 * E := mul_le_mul hcoef him_le (abs_nonneg _) (by norm_num)
            _ = E := one_mul E
      _ ≤ 200000 * E := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : ((200000 - 1 : ℕ) : ℝ) ≤ 200000 := by norm_num
          nlinarith
  · have hswap : ∑ p ∈ S, Real.log p * (fejerF 20 (((X % p : ℕ) : ℝ) / p) - 1) =
        ∑ h ∈ Finset.Ico (1 : ℕ) 20, (2 * (1 - (h : ℝ) / 20)) *
          (∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).re := by
      have hf : ∀ p ∈ S, Real.log p * (fejerF 20 (((X % p : ℕ) : ℝ) / p) - 1) =
          ∑ h ∈ Finset.Ico (1 : ℕ) 20, (2 * (1 - (h : ℝ) / 20)) *
            (Real.log p * Real.cos (2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ)))) := by
        intro p _
        rw [fejerF_eq_cos 20 (by norm_num), add_sub_cancel_left, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [Finset.sum_congr rfl hf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← he_mod p hp h]
      have hre : ((Real.log p : ℂ) * e ((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)))).re =
          Real.log p * Real.cos (2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ))) := by
        unfold e
        rw [show (2 : ℂ) * Real.pi * Complex.I * (((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
          ((2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.ofReal_im,
          Complex.I_re, mul_zero, zero_mul, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [hre]
    rw [hswap]
    calc |∑ h ∈ Finset.Ico (1 : ℕ) 20, (2 * (1 - (h : ℝ) / 20)) *
            (∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).re|
        ≤ ∑ h ∈ Finset.Ico (1 : ℕ) 20, |(2 * (1 - (h : ℝ) / 20)) *
            (∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ Finset.Ico (1 : ℕ) 20, (2 * E) := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [abs_mul]
          have hhh := Finset.mem_Ico.mp hh
          have hcoef : |2 * (1 - (h : ℝ) / 20)| ≤ 2 := by
            have h1 : 0 ≤ 1 - (h : ℝ) / 20 := by
              have : (h : ℝ) ≤ 20 := by exact_mod_cast hhh.2.le
              linarith
            rw [abs_of_nonneg (by linarith)]
            have : 0 ≤ (h : ℝ) / 20 := by positivity
            linarith
          have hre_le : |(∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).re| ≤ E :=
            le_trans (Complex.abs_re_le_norm _) (hexp h (Finset.mem_Ico.mpr ⟨hhh.1, by omega⟩))
          exact mul_le_mul hcoef hre_le (abs_nonneg _) (by norm_num)
      _ ≤ 40 * E := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : ((20 - 1 : ℕ) : ℝ) ≤ 20 := by norm_num
          nlinarith

private lemma theta_Ioc_eq (A B : ℕ) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log p = theta B - theta A := by
  unfold theta
  have hsplit : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Ioc A B := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hfsplit : (Finset.Icc 1 B).filter Nat.Prime =
      (Finset.Icc 1 A).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime := by
    rw [hsplit, Finset.filter_union]
  have hfdisj : Disjoint ((Finset.Icc 1 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) :=
    Finset.disjoint_filter_filter hdisj
  rw [hfsplit, Finset.sum_union hfdisj]
  ring

private lemma range2_exists_prime_dvd :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k + 1 < n →
      (k : ℝ) ^ (11 / 20 : ℝ) < ((n - k : ℕ) : ℝ) →
      (n : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ) →
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k := by
  have ht_35 : Tendsto (fun k : ℕ => Nat.floor ((k : ℝ) ^ (35 / 100 : ℝ))) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b =>
      (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (b : ℝ))).mono fun k hk => Nat.le_floor hk
  have ht_60 : Tendsto (fun k : ℕ => Nat.floor ((k : ℝ) ^ (6 / 10 : ℝ))) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b =>
      (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (b : ℝ))).mono fun k hk => Nat.le_floor hk
  have hP_gap : ∀ᶠ P : ℕ in atTop, (20000000 : ℝ) < (P : ℝ) ^ (1 / 500 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 500 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_gt_atTop (20000000 : ℝ))
  have hP_big305 : ∀ᶠ P : ℕ in atTop, (10000000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (10000000 : ℝ))
  have hGoodP : ∀ᶠ P : ℕ in atTop,
      (7 / 10 : ℝ) * (P : ℝ) ≤ theta (2 * P) - theta P ∧
      (∀ A B : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
        ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
          ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * e (Y / p)‖ ≤
            2 * (P : ℝ) ^ (499 / 500 : ℝ)) ∧
      (20000000 : ℝ) < (P : ℝ) ^ (1 / 500 : ℝ) ∧
      (10000000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ) ∧
      1000 ≤ P := by
    filter_upwards [theta_dyadic_lower, prime_exp_sum_bound, hP_gap, hP_big305, eventually_ge_atTop (1000 : ℕ)]
      with P h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [ht_35.eventually hGoodP, ht_60.eventually hGoodP, eventually_ge_atTop (100000 : ℕ)]
    with k hG35 hG60 hk n hkn hr_gt hn_le
  by_contra! hno
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  -- Helper: given a valid P with 2*P ≤ k and all 3 shifted terms in [P^1.54, P^3.05], derive contradiction
  have hcontra_P : ∀ P : ℕ, 2 * P ≤ k →
      ((7 / 10 : ℝ) * (P : ℝ) ≤ theta (2 * P) - theta P) →
      (∀ A B : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
        ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
          ‖∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * e (Y / p)‖ ≤
            2 * (P : ℝ) ^ (499 / 500 : ℝ)) →
      (20000000 : ℝ) < (P : ℝ) ^ (1 / 500 : ℝ) →
      1000 ≤ P →
      (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((n - k : ℕ) : ℝ) →
      (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) →
      (P : ℝ) ^ (154 / 100 : ℝ) ≤ (n : ℝ) →
      (200000 : ℝ) * (n : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
      False := by
    intro P h2Pk hth hexpP hgap hP1000 hlo1 hlo2 hlo3 hhi
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    let S := (Finset.Ioc P (2 * P)).filter Nat.Prime
    set E : ℝ := 2 * (P : ℝ) ^ (499 / 500 : ℝ)
    have hE_nn : 0 ≤ E := by positivity
    have hcall : ∀ X : ℕ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ (X : ℝ) → (X : ℝ) ≤ (n : ℝ) →
        ∀ h ∈ Finset.Ico (1 : ℕ) 200000,
          ‖∑ p ∈ S, (Real.log p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))‖ ≤ E := by
      intro X hXlo hXhi h hh
      rw [Finset.mem_Ico] at hh
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh.1
      have hh2 : (h : ℝ) ≤ 200000 := by exact_mod_cast hh.2.le
      have hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (h : ℝ) * (X : ℝ) := by
        nlinarith [Real.rpow_pos_of_pos hP_pos (154 / 100 : ℝ)]
      have hYhi : (h : ℝ) * (X : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
        have : (h : ℝ) * (X : ℝ) ≤ 200000 * (n : ℝ) :=
          mul_le_mul hh2 hXhi (Nat.cast_nonneg X) (by norm_num)
        linarith
      exact hexpP P (2 * P) (le_refl P) (by omega) (le_refl _) ((h : ℝ) * (X : ℝ)) hYlo hYhi
    have hfb1 := fejer_prime_sum_bounds (S := S) (fun p hp => (Finset.mem_filter.mp hp).2) hE_nn
      (hcall (n - k) hlo1 (by exact_mod_cast (show n - k ≤ n by omega)))
    have hfb2 := fejer_prime_sum_bounds (S := S) (fun p hp => (Finset.mem_filter.mp hp).2) hE_nn
      (hcall k hlo2 (by exact_mod_cast (show k ≤ n by omega)))
    have hfb3 := fejer_prime_sum_bounds (S := S) (fun p hp => (Finset.mem_filter.mp hp).2) hE_nn
      (hcall n hlo3 (le_refl _))
    -- Pointwise Kummer + Fejer inequality for each p ∈ S
    have hpt : ∀ p ∈ S,
        (1 / 10 : ℝ) * Real.log p ≤
          Real.log p * (fejerS 200000 ((((n - k) % p : ℕ) : ℝ) / p) +
            fejerS 200000 (((k % p : ℕ) : ℝ) / p) -
            fejerS 200000 (((n % p : ℕ) : ℝ) / p) +
            (1 / 10) * (fejerF 20 ((((n - k) % p : ℕ) : ℝ) / p) - 1) +
            (1 / 10) * (fejerF 20 (((k % p : ℕ) : ℝ) / p) - 1) +
            (1 / 10) * (fejerF 20 (((n % p : ℕ) : ℝ) / p) - 1)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := hp'.2
      have hp_le_k : p ≤ k := le_trans (Finset.mem_Ioc.mp hp'.1).2 h2Pk
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hkm : k % p ≤ n % p := kummer_mod_le hp_prime (hno p hp_prime hp_le_k)
      have hmod_sum : (n - k) % p + k % p = n % p := by
        have h1 : (n - k) + k = n := by omega
        have h2 : ((n - k) % p + k % p) % p = n % p := by
          rw [← Nat.add_mod, h1]
        have hlt1 : k % p < p := Nat.mod_lt k hp_prime.pos
        have hlt2 : (n - k) % p < p := Nat.mod_lt (n - k) hp_prime.pos
        have hlt3 : n % p < p := Nat.mod_lt n hp_prime.pos
        by_cases hsum_lt : (n - k) % p + k % p < p
        · rwa [Nat.mod_eq_of_lt hsum_lt] at h2
        · have hmod2 : ((n - k) % p + k % p) % p = (n - k) % p + k % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod2] at h2; omega
      set x := (((n - k) % p : ℕ) : ℝ) / p
      set y := ((k % p : ℕ) : ℝ) / p
      set z := ((n % p : ℕ) : ℝ) / p
      have hxyz : x + y - z = 0 := by
        dsimp [x, y, z]
        have : (((n - k) % p : ℕ) : ℝ) + ((k % p : ℕ) : ℝ) = ((n % p : ℕ) : ℝ) := by
          exact_mod_cast hmod_sum
        field_simp [hp_pos.ne']; linarith
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast Nat.mod_lt (n - k) hp_prime.pos)
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast Nat.mod_lt k hp_prime.pos)
      have hz0 : 0 ≤ z := by positivity
      have hz1 : z < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast Nat.mod_lt n hp_prime.pos)
      have hbx := abs_le.mp (fejer_B1_bound hx0 hx1)
      have hby := abs_le.mp (fejer_B1_bound hy0 hy1)
      have hbz := abs_le.mp (fejer_B1_bound hz0 hz1)
      have hinner : (1 / 10 : ℝ) ≤ fejerS 200000 x + fejerS 200000 y - fejerS 200000 z +
          (1 / 10) * (fejerF 20 x - 1) + (1 / 10) * (fejerF 20 y - 1) + (1 / 10) * (fejerF 20 z - 1) := by
        linarith only [hxyz, hbx.2, hby.2, hbz.1]
      nlinarith only [hinner, hlog_nn]
    have hsum_ge := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, theta_Ioc_eq P (2 * P) (by omega)] at hsum_ge
    have hpt_rw : ∀ p ∈ S,
        Real.log (p : ℝ) * (fejerS 200000 ((((n - k) % p : ℕ) : ℝ) / p) + fejerS 200000 (((k % p : ℕ) : ℝ) / p) -
          fejerS 200000 (((n % p : ℕ) : ℝ) / p) +
          (1 / 10 : ℝ) * (fejerF 20 ((((n - k) % p : ℕ) : ℝ) / p) - 1) +
          (1 / 10 : ℝ) * (fejerF 20 (((k % p : ℕ) : ℝ) / p) - 1) +
          (1 / 10 : ℝ) * (fejerF 20 (((n % p : ℕ) : ℝ) / p) - 1)) =
        Real.log (p : ℝ) * fejerS 200000 ((((n - k) % p : ℕ) : ℝ) / p) +
        Real.log (p : ℝ) * fejerS 200000 (((k % p : ℕ) : ℝ) / p) -
        Real.log (p : ℝ) * fejerS 200000 (((n % p : ℕ) : ℝ) / p) +
        (1 / 10 : ℝ) * (Real.log (p : ℝ) * (fejerF 20 ((((n - k) % p : ℕ) : ℝ) / p) - 1)) +
        (1 / 10 : ℝ) * (Real.log (p : ℝ) * (fejerF 20 (((k % p : ℕ) : ℝ) / p) - 1)) +
        (1 / 10 : ℝ) * (Real.log (p : ℝ) * (fejerF 20 (((n % p : ℕ) : ℝ) / p) - 1)) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt_rw] at hsum_ge
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ge
    have h1 := (abs_le.mp hfb1.1).2
    have h2 := (abs_le.mp hfb2.1).2
    have h3 := (abs_le.mp hfb3.1).1
    have h4 := (abs_le.mp hfb1.2).2
    have h5 := (abs_le.mp hfb2.2).2
    have h6 := (abs_le.mp hfb3.2).2
    have hPsplit : (P : ℝ) = (P : ℝ) ^ (499 / 500 : ℝ) * (P : ℝ) ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    have hrhs_le : (1 / 10 : ℝ) * (theta (2 * P) - theta P) ≤ 600012 * E := by
      linarith only [hsum_ge, h1, h2, h3, h4, h5, h6]
    have hcontra : (7 / 100 : ℝ) * (P : ℝ) ≤ 1200024 * (P : ℝ) ^ (499 / 500 : ℝ) := by
      dsimp [E] at hrhs_le; linarith only [hth, hrhs_le]
    conv_lhs at hcontra => rw [hPsplit]
    nlinarith only [hcontra, hgap, Real.rpow_pos_of_pos hP_pos (499 / 500 : ℝ)]
  -- Split into subcase 2a (n ≤ 2 * k) and subcase 2b (2 * k < n)
  by_cases hn2k : n ≤ 2 * k
  · set P := Nat.floor ((k : ℝ) ^ (35 / 100 : ℝ))
    have hP_le : (P : ℝ) ≤ (k : ℝ) ^ (35 / 100 : ℝ) := Nat.floor_le (Real.rpow_nonneg hk_pos.le _)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hP_ge_half : (k : ℝ) ^ (35 / 100 : ℝ) / 2 ≤ (P : ℝ) := by
      have h1 : (k : ℝ) ^ (35 / 100 : ℝ) - 1 < (P : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (1000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hG35.2.2.2.2
      linarith
    have h2Pk : 2 * P ≤ k := by
      have h1 : (2 : ℝ) * (P : ℝ) ≤ (k : ℝ) := by
        have h1' : (k : ℝ) ^ (35 / 100 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
        have h2' : 2 * (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
          have hsq : (k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have h100 : (2 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
            have h4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
            have := Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            have h42 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          conv_rhs => rw [hsq]
          nlinarith only [h100, Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ)]
        linarith
      exact_mod_cast h1
    have hlo1 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      have h1 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) ^ (11 / 20 : ℝ) := by
        calc (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((k : ℝ) ^ (35 / 100 : ℝ)) ^ (154 / 100 : ℝ) :=
              Real.rpow_le_rpow hP_pos.le hP_le (by norm_num)
          _ = (k : ℝ) ^ (539 / 1000 : ℝ) := by rw [← Real.rpow_mul hk_pos.le]; congr 1; norm_num
          _ ≤ (k : ℝ) ^ (11 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      linarith
    have hlo2 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) :=
      le_trans hlo1 (by exact_mod_cast (show n - k ≤ k by omega))
    have hlo3 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (n : ℝ) :=
      le_trans hlo2 (by exact_mod_cast (show k ≤ n by omega))
    have hhi : (200000 : ℝ) * (n : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
      have hk_le : (k : ℝ) ≤ (2 * (P : ℝ)) ^ (20 / 7 : ℝ) := by
        have h1 : (k : ℝ) ^ (35 / 100 : ℝ) ≤ 2 * (P : ℝ) := by linarith
        calc (k : ℝ) = ((k : ℝ) ^ (35 / 100 : ℝ)) ^ (20 / 7 : ℝ) := by
              rw [← Real.rpow_mul hk_pos.le]; norm_num
          _ ≤ (2 * (P : ℝ)) ^ (20 / 7 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h2p : (2 : ℝ) ^ (20 / 7 : ℝ) ≤ 8 := by
        calc (2 : ℝ) ^ (20 / 7 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hPge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
      have h1 : (200000 : ℝ) * (n : ℝ) ≤ 400000 * (k : ℝ) := by
        have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn2k
        linarith
      have h2 : 400000 * (k : ℝ) ≤ 3200000 * (P : ℝ) ^ (3 : ℝ) := by
        have ha : (2 * (P : ℝ)) ^ (20 / 7 : ℝ) ≤ 8 * (P : ℝ) ^ (3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hP_pos.le]
          have hb : (P : ℝ) ^ (20 / 7 : ℝ) ≤ (P : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hPge1 (by norm_num)
          exact mul_le_mul h2p hb (Real.rpow_nonneg hP_pos.le _) (by norm_num)
        nlinarith only [hk_le, ha]
      have h3 : 3200000 * (P : ℝ) ^ (3 : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
        have hsplit : (P : ℝ) ^ (305 / 100 : ℝ) = (P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_add hP_pos]; norm_num
        rw [hsplit]
        nlinarith only [hG35.2.2.2.1, Real.rpow_pos_of_pos hP_pos (3 : ℝ)]
      linarith only [h1, h2, h3]
    exact hcontra_P P h2Pk hG35.1 hG35.2.1 hG35.2.2.1 hG35.2.2.2.2 hlo1 hlo2 hlo3 hhi
  · -- Subcase 2b: 2 * k < n ≤ k^(9/5)
    set P := Nat.floor ((k : ℝ) ^ (6 / 10 : ℝ))
    have hP_le : (P : ℝ) ≤ (k : ℝ) ^ (6 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg hk_pos.le _)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hP_ge_half : (k : ℝ) ^ (6 / 10 : ℝ) / 2 ≤ (P : ℝ) := by
      have h1 : (k : ℝ) ^ (6 / 10 : ℝ) - 1 < (P : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (1000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hG60.2.2.2.2
      linarith
    have h2Pk : 2 * P ≤ k := by
      have h1 : (2 : ℝ) * (P : ℝ) ≤ (k : ℝ) := by
        have hsplit : (k : ℝ) = (k : ℝ) ^ (6 / 10 : ℝ) * (k : ℝ) ^ (4 / 10 : ℝ) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have h2ge : (2 : ℝ) ≤ (k : ℝ) ^ (4 / 10 : ℝ) := by
          have h100 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by omega)
          have h1' := Real.rpow_le_rpow (by norm_num) h100 (by norm_num : (0 : ℝ) ≤ 4 / 10)
          have h2' : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          have h3' : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (4 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith
        conv_rhs => rw [hsplit]
        nlinarith only [hP_le, h2ge, Real.rpow_pos_of_pos hk_pos (6 / 10 : ℝ)]
      exact_mod_cast h1
    have hlo2 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) := by
      calc (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((k : ℝ) ^ (6 / 10 : ℝ)) ^ (154 / 100 : ℝ) :=
            Real.rpow_le_rpow hP_pos.le hP_le (by norm_num)
        _ = (k : ℝ) ^ (924 / 1000 : ℝ) := by rw [← Real.rpow_mul hk_pos.le]; congr 1; norm_num
        _ ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
        _ = (k : ℝ) := Real.rpow_one _
    have hlo1 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((n - k : ℕ) : ℝ) :=
      le_trans hlo2 (by exact_mod_cast (show k ≤ n - k by omega))
    have hlo3 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (n : ℝ) :=
      le_trans hlo2 (by exact_mod_cast (show k ≤ n by omega))
    have hhi : (200000 : ℝ) * (n : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
      have hk95 : (k : ℝ) ^ (9 / 5 : ℝ) ≤ 8 * (P : ℝ) ^ (3 : ℝ) := by
        have h1 : (k : ℝ) ^ (6 / 10 : ℝ) ≤ 2 * (P : ℝ) := by linarith
        calc (k : ℝ) ^ (9 / 5 : ℝ) = ((k : ℝ) ^ (6 / 10 : ℝ)) ^ (3 : ℝ) := by
              rw [← Real.rpow_mul hk_pos.le]; congr 1; norm_num
          _ ≤ (2 * (P : ℝ)) ^ (3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ = (2 : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (3 : ℝ) := Real.mul_rpow (by norm_num) hP_pos.le
          _ = 8 * (P : ℝ) ^ (3 : ℝ) := by norm_num
      have hsplit : (P : ℝ) ^ (305 / 100 : ℝ) = (P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      have h1 : (200000 : ℝ) * (n : ℝ) ≤ 1600000 * (P : ℝ) ^ (3 : ℝ) := by nlinarith only [hn_le, hk95]
      rw [hsplit]
      nlinarith only [h1, hG60.2.2.2.1, Real.rpow_pos_of_pos hP_pos (3 : ℝ)]
    exact hcontra_P P h2Pk hG60.1 hG60.2.1 hG60.2.2.1 hG60.2.2.2.2 hlo1 hlo2 hlo3 hhi

private lemma range3_exists_prime_dvd :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ (9 / 5 : ℝ) < (n : ℝ) → n < k ^ 3 →
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k := by
  have ht_half : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨2 * b + 2, fun k hk => by omega⟩
  have hP_gap : ∀ᶠ P : ℕ in atTop, (1000 : ℝ) < (P : ℝ) ^ (1 / 500 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 500 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_gt_atTop (1000 : ℝ))
  have hP_305 : ∀ᶠ P : ℕ in atTop, (27 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (27 : ℝ))
  filter_upwards [theta_five_eighths_lower, ht_half.eventually prime_exp_sum_bound,
    ht_half.eventually hP_gap, ht_half.eventually hP_305, eventually_ge_atTop (1000 : ℕ)]
    with k hth hexpP hgap h305 hk n hn_gt hn_lt
  by_contra! hno
  set P := k / 2
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  let S := (Finset.Ioc (k / 2) (5 * k / 8)).filter Nat.Prime
  have hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (n : ℝ) := by
    have h1 : (P : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k / 2 ≤ k by omega)
    calc (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) ^ (154 / 100 : ℝ) :=
          Real.rpow_le_rpow hP_pos.le h1 (by norm_num)
      _ ≤ (k : ℝ) ^ (9 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      _ ≤ (n : ℝ) := hn_gt.le
  have hYhi : (n : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
    have hk_le : (k : ℝ) ≤ 3 * (P : ℝ) := by exact_mod_cast (show k ≤ 3 * (k / 2) by omega)
    have hn_r : (n : ℝ) ≤ (k : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hn_lt.le
    have h1 : (k : ℝ) ^ (3 : ℝ) ≤ 27 * (P : ℝ) ^ (3 : ℝ) := by
      calc (k : ℝ) ^ (3 : ℝ) ≤ (3 * (P : ℝ)) ^ (3 : ℝ) := Real.rpow_le_rpow hk_pos.le hk_le (by norm_num)
        _ = (3 : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (3 : ℝ) := Real.mul_rpow (by norm_num) hP_pos.le
        _ = 27 * (P : ℝ) ^ (3 : ℝ) := by norm_num
    have hsplit : (P : ℝ) ^ (305 / 100 : ℝ) = (P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hP_pos]; norm_num
    rw [hsplit]
    nlinarith only [hn_r, h1, h305, Real.rpow_pos_of_pos hP_pos (3 : ℝ)]
  have hexp := hexpP (k / 2) (5 * k / 8) (le_refl _) (by omega) (by omega) (n : ℝ) hYlo hYhi
  -- Lower bound ‖∑_{p ∈ S} log p * e(n / p)‖ ≥ (1/5) * (theta (5*k/8) - theta (k/2))
  have hlower : (1 / 5 : ℝ) * (theta (5 * k / 8) - theta (k / 2)) ≤
      ‖∑ p ∈ S, (Real.log p : ℂ) * e ((n : ℝ) / (p : ℝ))‖ := by
    have hpt : ∀ p ∈ S, (1 / 5 : ℝ) * Real.log p ≤
        (e (-(4 / 5 : ℝ)) * ((Real.log p : ℂ) * e ((n : ℝ) / (p : ℝ)))).re := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := hp'.2
      have hp_Ioc := Finset.mem_Ioc.mp hp'.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hkm : k % p ≤ n % p := kummer_mod_le hp_prime (hno p hp_prime (by omega))
      have hkmod : k % p = k - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h35 : (3 / 5 : ℝ) ≤ ((n % p : ℕ) : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have h1 : 3 * p ≤ 5 * (k - p) := by omega
        have h2 : 3 * p ≤ 5 * (n % p) := by omega
        have h3 : (3 : ℝ) * (p : ℝ) ≤ 5 * ((n % p : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      have hlt1 : ((n % p : ℕ) : ℝ) / (p : ℝ) < 1 :=
        (div_lt_one hp_pos).mpr (by exact_mod_cast Nat.mod_lt n hp_prime.pos)
      set t : ℝ := ((n % p : ℕ) : ℝ) / (p : ℝ)
      have hre_eq : (e (-(4 / 5 : ℝ)) * ((Real.log p : ℂ) * e ((n : ℝ) / (p : ℝ)))).re =
          Real.log p * Real.cos (2 * Real.pi * (t - 4 / 5)) := by
        set q : ℕ := n / p
        have hdiv : (n : ℝ) = (p : ℝ) * (q : ℝ) + ((n % p : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod n p).symm
        have he_eq : e (-(4 / 5 : ℝ)) * e ((n : ℝ) / (p : ℝ)) = e (t - 4 / 5) := by
          rw [← e_add]
          have : -(4 / 5 : ℝ) + (n : ℝ) / (p : ℝ) = (t - 4 / 5) + ((q : ℤ) : ℝ) := by
            dsimp [t]; rw [hdiv]; push_cast; field_simp [hp_pos.ne']; ring
          rw [this, e_add_int]
        have hmul_eq : e (-(4 / 5 : ℝ)) * ((Real.log p : ℂ) * e ((n : ℝ) / (p : ℝ))) =
            (Real.log p : ℂ) * e (t - 4 / 5) := by rw [← he_eq]; ring
        rw [hmul_eq]
        unfold e
        rw [show (2 : ℂ) * Real.pi * Complex.I * ((t - 4 / 5 : ℝ) : ℂ) =
          ((2 * Real.pi * (t - 4 / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.ofReal_im,
          Complex.I_re, mul_zero, zero_mul, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [hre_eq]
      have hcos_ge : (1 / 5 : ℝ) ≤ Real.cos (2 * Real.pi * (t - 4 / 5)) := by
        have habs : |t - 4 / 5| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith
        have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        have hx : |2 * Real.pi * (t - 4 / 5)| ≤ 126 / 100 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [abs_nonneg (t - 4 / 5)]
        have hx2 : (2 * Real.pi * (t - 4 / 5)) ^ 2 ≤ (126 / 100 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        linarith [one_sub_sq_div_two_le_cos (2 * Real.pi * (t - 4 / 5))]
      nlinarith only [hcos_ge, hlog_nn]
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, theta_Ioc_eq (k / 2) (5 * k / 8) (by omega),
      ← Complex.re_sum, ← Finset.mul_sum] at hsum
    have hnorm : ‖e (-(4 / 5 : ℝ)) * ∑ p ∈ S, (Real.log p : ℂ) * e ((n : ℝ) / (p : ℝ))‖ =
        ‖∑ p ∈ S, (Real.log p : ℂ) * e ((n : ℝ) / (p : ℝ))‖ := by
      rw [norm_mul, norm_e, one_mul]
    exact le_trans hsum (hnorm ▸ Complex.re_le_norm _)
  have hk_ge2P : 2 * (P : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
  have hPsplit : (P : ℝ) = (P : ℝ) ^ (499 / 500 : ℝ) * (P : ℝ) ^ (1 / 500 : ℝ) := by
    rw [← Real.rpow_add hP_pos]; norm_num
  have hcontra : (1 / 125 : ℝ) * (P : ℝ) ≤ 2 * (P : ℝ) ^ (499 / 500 : ℝ) := by
    linarith only [hth, hlower, hexp, hk_ge2P]
  conv_lhs at hcontra => rw [hPsplit]
  nlinarith only [hcontra, hgap, Real.rpow_pos_of_pos hP_pos (499 / 500 : ℝ)]

end Erdos1095H1

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H1 := by
  unfold OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H1
  filter_upwards [Erdos1095H1.range2_exists_prime_dvd, Erdos1095H1.range3_exists_prime_dvd,
    Filter.eventually_ge_atTop (100000 : ℕ)] with k hr2 hr3 hk n hkn hnk3
  by_cases h1 : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) ^ (11 / 20 : ℝ)
  · exact Erdos1095H1.range1_exists_prime_dvd hk hkn h1
  · by_cases h2 : (n : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ)
    · exact hr2 n hkn (lt_of_not_ge h1) h2
    · exact hr3 n (lt_of_not_ge h2) hnk3
