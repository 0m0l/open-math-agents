import OMAReductions.R_oeis_a292794_R1
import Mathlib

open Nat Finset Set
-- Step oeis-a292794.R1.H1. Credit: OEIS A292794 and its authors; proof by claude-code (agent S3d).

/-!
Let `L = lcm(F_1, ..., F_n)`, `n ≥ 4`, `k ≥ 2`, and suppose `L ≡ F_k (mod F_(k+1))`. Then
`gcd(L, F_(k+1)) = gcd(F_k, F_(k+1)) = 1`.
* If `d ∣ k + 1` with `3 ≤ d ≤ n`, then `F_d` divides `L` and `F_(k+1)` (`gcd(F_a, F_b) = F_(gcd(a,b))`), so
  `F_d = 1`, but `F_d ≥ F_3 = 2`.
* If `L < F_(k+1)`, both residues are the numbers themselves, so `L = F_k`. Then `F_n ∣ F_k` and
  `F_(n-1) ∣ F_k` give `n ∣ k` and `n - 1 ∣ k`, so `k ≥ n (n - 1)`. But `L ≤ F_1 ⋯ F_n ≤ F_t` with
  `2 t = n (n + 1)` (from `F_a F_b ≤ F_(a+b)`), and `t < k`, so `L < F_k`.
-/

namespace OMA.A292794_R1_H1

open OMA.S_oeis_a292794

lemma fib_three : fib 3 = 2 := by
  simp [fib_add_two]

lemma fib_dvd_of_dvd {d m : ℕ} (h : d ∣ m) : fib d ∣ fib m := by
  have hg := fib_gcd d m
  rw [gcd_eq_left h] at hg
  rw [hg]
  exact Nat.gcd_dvd_right _ _

lemma fib_dvd_lcm {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : fib i ∣ fibLcm n :=
  dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h2⟩)

lemma dvd_of_fib_dvd {m k : ℕ} (hm : 3 ≤ m) (hk : 0 < k) (h : fib m ∣ fib k) : m ∣ k := by
  have hg := fib_gcd m k
  rw [gcd_eq_left h] at hg
  have hpos : 0 < Nat.gcd m k := gcd_pos_of_pos_right m hk
  by_cases h1 : Nat.gcd m k = 1
  · rw [h1, fib_one] at hg
    have h3 : fib 3 ≤ fib m := fib_mono hm
    rw [fib_three] at h3
    omega
  · have h2 : 2 ≤ Nat.gcd m k := by omega
    have he : Nat.gcd m k = m :=
      fib_strictMonoOn.injOn (mem_Ici.mpr h2) (mem_Ici.mpr (by omega)) hg
    rw [← he]
    exact Nat.gcd_dvd_right m k

lemma fib_mul_le (a b : ℕ) : fib a * fib b ≤ fib (a + b) := by
  rcases a with _ | m
  · simp
  · have h := fib_add m b
    have hb : fib b ≤ fib (b + 1) := fib_mono (le_succ b)
    have he : m + 1 + b = m + b + 1 := by ring
    rw [he, h]
    calc fib (m + 1) * fib b ≤ fib (m + 1) * fib (b + 1) :=
          mul_le_mul_left _ hb
      _ ≤ fib m * fib b + fib (m + 1) * fib (b + 1) := le_add_left _ _

lemma prod_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : ℕ, 2 * t = n * (n + 1) ∧ ∏ i ∈ Finset.Icc 1 n, fib i ≤ fib t := by
  induction n, hn using le_induction with
  | base => exact ⟨1, by norm_num, by simp⟩
  | succ n hn ih =>
    obtain ⟨t, ht, hp⟩ := ih
    refine ⟨t + (n + 1), by rw [mul_add, ht]; ring, ?_⟩
    rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    calc (∏ i ∈ Finset.Icc 1 n, fib i) * fib (n + 1) ≤ fib t * fib (n + 1) :=
          mul_le_mul_right _ hp
      _ ≤ fib (t + (n + 1)) := fib_mul_le _ _

lemma lcm_le (n : ℕ) : fibLcm n ≤ ∏ i ∈ Finset.Icc 1 n, fib i := by
  show (Finset.Icc 1 n).lcm fib ≤ _
  apply le_of_dvd
  · apply prod_pos
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact fib_pos.mpr (by omega)
  · exact lcm_dvd (fun i hi => dvd_prod_of_mem _ hi)

end OMA.A292794_R1_H1

open OMA.S_oeis_a292794 OMA.A292794_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a292794_R1.H1 := by
  intro n hn k hk hcase hmod
  have hg : Nat.gcd (fibLcm n) (fib (k + 1)) = 1 := by
    rw [ModEq.gcd_eq hmod]
    exact fib_coprime_fib_succ k
  rcases hcase with ⟨d, hd3, hdn, hdk⟩ | hs
  · have h1 : fib d ∣ fibLcm n := fib_dvd_lcm (by omega) hdn
    have h2 : fib d ∣ fib (k + 1) := fib_dvd_of_dvd hdk
    have h3 : fib d ∣ 1 := hg ▸ Nat.dvd_gcd h1 h2
    have h4 : fib 3 ≤ fib d := fib_mono hd3
    have h5 := le_of_dvd one_pos h3
    rw [fib_three] at h4
    omega
  · have hk1 : fib k < fib (k + 1) := fib_lt_fib_succ hk
    have hL : fibLcm n = fib k := by
      have h := hmod
      unfold ModEq at h
      rwa [mod_eq_of_lt hs, mod_eq_of_lt hk1] at h
    have hkpos : 0 < k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hnk : m + 1 ∣ k :=
      dvd_of_fib_dvd (by omega) hkpos (hL ▸ fib_dvd_lcm (by omega) le_rfl)
    have hmk : m ∣ k :=
      dvd_of_fib_dvd (by omega) hkpos (hL ▸ fib_dvd_lcm (by omega) (by omega))
    obtain ⟨a, ha⟩ := hnk
    have hma : m ∣ a := by
      have he : k = m * a + a := by rw [ha]; ring
      rw [he] at hmk
      exact (Nat.dvd_add_right (dvd_mul_right m a)).mp hmk
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0] at ha; omega
      · exact h0
    have hale : m ≤ a := le_of_dvd ha0 hma
    obtain ⟨t, ht, hp⟩ := prod_le (m + 1) (by omega)
    have hmul : (m + 1) * m ≤ (m + 1) * a := mul_le_mul_left (m + 1) hale
    have htk : t < k := by nlinarith
    have ht2 : 2 ≤ t := by nlinarith
    have hft : fib t < fib k := (fib_lt_fib ht2).mpr htk
    have hl := lcm_le (m + 1)
    omega

