import OMAStatements.S_mo_48357
import Mathlib

theorem OMA.mo48357_key (N : ℕ) (hN : 0 < N) : ∀ M : ℕ, N ≤ M →
    (∑ k ∈ Finset.Icc N M, N ^ 2 / k) + N ^ 2 =
      M * (N ^ 2 / M) + (∑ k ∈ Finset.Ioc (N ^ 2 / M) N, N ^ 2 / k) + N := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    have h1 : N ^ 2 / N = N := by rw [pow_two, Nat.mul_div_cancel _ hN]
    simp [h1]; ring
  | succ M hM ih =>
    have hMpos : 0 < M := lt_of_lt_of_le hN hM
    set n := N ^ 2 with hn
    set q := n / M with hq
    set q' := n / (M + 1) with hq'
    have hqq : q' ≤ q := Nat.div_le_div_left (Nat.le_succ M) hMpos
    have hqN : q ≤ N := by
      have : n / M ≤ n / N := Nat.div_le_div_left hM hN
      have h1 : n / N = N := by rw [hn, pow_two, Nat.mul_div_cancel _ hN]
      omega
    have hsplit : (∑ k ∈ Finset.Ioc q' N, n / k) =
        (∑ k ∈ Finset.Ioc q' q, n / k) + ∑ k ∈ Finset.Ioc q N, n / k :=
      (Finset.sum_Ioc_consecutive _ hqq hqN).symm
    have hmid : (∑ k ∈ Finset.Ioc q' q, n / k) = (q - q') * M := by
      rw [Finset.sum_congr rfl (g := fun _ => M), Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
      intro k hk
      rw [Finset.mem_Ioc] at hk
      apply Nat.div_eq_of_lt_le
      · have : k ≤ n / M := hk.2
        rw [Nat.le_div_iff_mul_le hMpos] at this
        linarith
      · have : n / (M + 1) < k := hk.1
        rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos M)] at this
        linarith
    rw [Finset.sum_Icc_succ_top (by omega), hsplit, hmid]
    obtain ⟨d, hd⟩ : ∃ d, q = q' + d := ⟨q - q', by omega⟩
    rw [hd] at ih
    have : q' + d - q' = d := by omega
    rw [hd, this]
    nlinarith [ih]

theorem OMA.solution : type_of% @OMA.S_mo_48357.main := by
  intro N hN x hx M hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNM : N ≤ M := by
    have : (N : ℝ) ≤ M := by rw [← hM]; nlinarith
    exact_mod_cast this
  have hMpos : 0 < M := lt_of_lt_of_le hN hNM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hx0 : x ≠ 0 := by positivity
  have hdiv : (N : ℝ) / x = ((N ^ 2 : ℕ) : ℝ) / (M : ℝ) := by
    rw [← hM]; push_cast; field_simp
  have hfloor : ⌊(N : ℝ) / x⌋₊ = N ^ 2 / M := by
    rw [hdiv, Nat.floor_div_eq_div]
  have hfract : x * N * Int.fract ((N : ℝ) / x) = ((N ^ 2 : ℕ) : ℝ) - M * ((N ^ 2 / M : ℕ) : ℝ) := by
    have hfl : ((⌊(N : ℝ) / x⌋ : ℤ) : ℝ) = ((N ^ 2 / M : ℕ) : ℝ) := by
      rw [← natCast_floor_eq_intCast_floor (by positivity), hfloor]
    rw [Int.fract, hfl, hdiv, hM]
    field_simp
  rw [hfloor, hfract]
  have key := OMA.mo48357_key N hN M hNM
  have hIcc : Finset.Icc (N ^ 2 / M + 1) N = Finset.Ioc (N ^ 2 / M) N := by
    ext k; simp [Finset.mem_Icc, Finset.mem_Ioc]
  rw [hIcc]
  have key' : ((∑ k ∈ Finset.Icc N M, N ^ 2 / k : ℕ) : ℝ) + ((N ^ 2 : ℕ) : ℝ) =
      (M : ℝ) * ((N ^ 2 / M : ℕ) : ℝ) + ((∑ k ∈ Finset.Ioc (N ^ 2 / M) N, N ^ 2 / k : ℕ) : ℝ)
        + N := by
    exact_mod_cast key
  push_cast at key' ⊢
  linarith
