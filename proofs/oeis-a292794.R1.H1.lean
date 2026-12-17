import OMAReductions.R_oeis_a292794_R1
import Mathlib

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

lemma fib_three : Nat.fib 3 = 2 := by
  simp [Nat.fib_add_two]

lemma fib_dvd_of_dvd {d m : ℕ} (h : d ∣ m) : Nat.fib d ∣ Nat.fib m := by
  have hg := Nat.fib_gcd d m
  rw [Nat.gcd_eq_left h] at hg
  rw [hg]
  exact Nat.gcd_dvd_right _ _

lemma fib_dvd_lcm {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : Nat.fib i ∣ fibLcm n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h2⟩)

lemma dvd_of_fib_dvd {m k : ℕ} (hm : 3 ≤ m) (hk : 0 < k) (h : Nat.fib m ∣ Nat.fib k) : m ∣ k := by
  have hg := Nat.fib_gcd m k
  rw [Nat.gcd_eq_left h] at hg
  have hpos : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_right m hk
  by_cases h1 : Nat.gcd m k = 1
  · rw [h1, Nat.fib_one] at hg
    have h3 : Nat.fib 3 ≤ Nat.fib m := Nat.fib_mono hm
    rw [fib_three] at h3
    omega
  · have h2 : 2 ≤ Nat.gcd m k := by omega
    have he : Nat.gcd m k = m :=
      Nat.fib_strictMonoOn.injOn (Set.mem_Ici.mpr h2) (Set.mem_Ici.mpr (by omega)) hg
    rw [← he]
    exact Nat.gcd_dvd_right m k

lemma fib_mul_le (a b : ℕ) : Nat.fib a * Nat.fib b ≤ Nat.fib (a + b) := by
  rcases a with _ | m
  · simp
  · have h := Nat.fib_add m b
    have hb : Nat.fib b ≤ Nat.fib (b + 1) := Nat.fib_mono (Nat.le_succ b)
    have he : m + 1 + b = m + b + 1 := by ring
    rw [he, h]
    calc Nat.fib (m + 1) * Nat.fib b ≤ Nat.fib (m + 1) * Nat.fib (b + 1) :=
          Nat.mul_le_mul_left _ hb
      _ ≤ Nat.fib m * Nat.fib b + Nat.fib (m + 1) * Nat.fib (b + 1) := Nat.le_add_left _ _

lemma prod_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : ℕ, 2 * t = n * (n + 1) ∧ ∏ i ∈ Finset.Icc 1 n, Nat.fib i ≤ Nat.fib t := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by norm_num, by simp⟩
  | succ n hn ih =>
    obtain ⟨t, ht, hp⟩ := ih
    refine ⟨t + (n + 1), by rw [mul_add, ht]; ring, ?_⟩
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    calc (∏ i ∈ Finset.Icc 1 n, Nat.fib i) * Nat.fib (n + 1) ≤ Nat.fib t * Nat.fib (n + 1) :=
          Nat.mul_le_mul_right _ hp
      _ ≤ Nat.fib (t + (n + 1)) := fib_mul_le _ _

lemma lcm_le (n : ℕ) : fibLcm n ≤ ∏ i ∈ Finset.Icc 1 n, Nat.fib i := by
  show (Finset.Icc 1 n).lcm Nat.fib ≤ _
  apply Nat.le_of_dvd
  · apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact Nat.fib_pos.mpr (by omega)
  · exact Finset.lcm_dvd (fun i hi => Finset.dvd_prod_of_mem _ hi)

end OMA.A292794_R1_H1

open OMA.S_oeis_a292794 OMA.A292794_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a292794_R1.H1 := by
  intro n hn k hk hcase hmod
  have hg : Nat.gcd (fibLcm n) (Nat.fib (k + 1)) = 1 := by
    rw [Nat.ModEq.gcd_eq hmod]
    exact Nat.fib_coprime_fib_succ k
  rcases hcase with ⟨d, hd3, hdn, hdk⟩ | hs
  · have h1 : Nat.fib d ∣ fibLcm n := fib_dvd_lcm (by omega) hdn
    have h2 : Nat.fib d ∣ Nat.fib (k + 1) := fib_dvd_of_dvd hdk
    have h3 : Nat.fib d ∣ 1 := hg ▸ Nat.dvd_gcd h1 h2
    have h4 : Nat.fib 3 ≤ Nat.fib d := Nat.fib_mono hd3
    have h5 := Nat.le_of_dvd one_pos h3
    rw [fib_three] at h4
    omega
  · have hk1 : Nat.fib k < Nat.fib (k + 1) := Nat.fib_lt_fib_succ hk
    have hL : fibLcm n = Nat.fib k := by
      have h := hmod
      unfold Nat.ModEq at h
      rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hk1] at h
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
    have hale : m ≤ a := Nat.le_of_dvd ha0 hma
    obtain ⟨t, ht, hp⟩ := prod_le (m + 1) (by omega)
    have hmul : (m + 1) * m ≤ (m + 1) * a := Nat.mul_le_mul_left (m + 1) hale
    have htk : t < k := by nlinarith
    have ht2 : 2 ≤ t := by nlinarith
    have hft : Nat.fib t < Nat.fib k := (Nat.fib_lt_fib ht2).mpr htk
    have hl := lcm_le (m + 1)
    omega

