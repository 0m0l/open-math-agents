import OMAStatements.S_mo_446718
import Mathlib

theorem OMA.greedy (a : ℕ) : ∀ b m : ℕ, 0 < b → 0 < m → (a:ℚ)/b < 1/m →
    ∃ S : Finset ℕ, (∀ n ∈ S, m < n) ∧ (a:ℚ)/b = ∑ n ∈ S, 1/(n:ℚ) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b m hb hm hlt
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨∅, by simp, by simp⟩
  have hamb : a * m < b := by
    have h := hlt
    rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hm)] at h
    exact_mod_cast (by linarith : (a:ℚ) * m < b)
  have hex : ∃ n, b ≤ a * n := ⟨b, Nat.le_mul_of_pos_left b ha⟩
  have hbn : b ≤ a * Nat.find hex := Nat.find_spec hex
  have hmin0 := fun h => Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex from h)
  generalize hn : Nat.find hex = n at hbn hmin0
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hbn; simp at hbn; omega
    · exact h
  have hmin : a * (n - 1) < b := by
    have := hmin0 (by omega)
    omega
  rw [Nat.mul_sub_one] at hmin
  have hmn : m < n := by
    by_contra h
    push_neg at h
    have := Nat.mul_le_mul_left a h
    omega
  have hab : a < b := by
    have := Nat.mul_le_mul_left a hm
    simp at this
    omega
  have hmin' : a * n < b + a := by
    have : a ≤ a * n := Nat.le_mul_of_pos_right a hn0
    omega
  have h1 : ((a * n - b : ℕ) : ℚ) = (a:ℚ) * n - b := by
    rw [Nat.cast_sub hbn]; push_cast; ring
  obtain ⟨S', hS'1, hS'2⟩ := ih (a * n - b) (by omega) (b * n) n (Nat.mul_pos hb hn0) hn0 (by
    rw [div_lt_div_iff₀ (by positivity) (by exact_mod_cast hn0)]
    rw [h1]
    have h2 : (a:ℚ) * n < b + b := by exact_mod_cast (by omega : a * n < b + b)
    have h3 : (0:ℚ) < n := by exact_mod_cast hn0
    push_cast
    nlinarith)
  refine ⟨insert n S', ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmn
    · exact lt_trans hmn (hS'1 x hx)
  · have hnS : n ∉ S' := fun h => lt_irrefl n (hS'1 n h)
    rw [Finset.sum_insert hnS, ← hS'2, h1]
    have h3 : (0:ℚ) < n := by exact_mod_cast hn0
    have h4 : (0:ℚ) < b := by exact_mod_cast hb
    push_cast
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_446718.main := by
  intro r hr
  have hex : ∃ N, r < harmonic N := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, Real.exp ((r:ℝ) + 1) ≤ N := exists_nat_ge _
    refine ⟨N, ?_⟩
    have h1 := log_add_one_le_harmonic N
    have h2 : (r:ℝ) + 1 ≤ Real.log ((N:ℝ) + 1) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    have : (r:ℝ) < (harmonic N : ℝ) := by push_cast at h1 ⊢; linarith
    exact_mod_cast this
  have hN : r < harmonic (Nat.find hex) := Nat.find_spec hex
  have hmin0 := fun M (h : M < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = N at hN hmin0
  have hN0 : N ≠ 0 := by intro h; rw [h, harmonic_zero] at hN; linarith
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hle : harmonic M ≤ r := by
    have := hmin0 M (by omega)
    push_neg at this; exact this
  rw [hM, harmonic_succ] at hN
  set q := r - harmonic M with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 / ((M + 1 : ℕ) : ℚ) := by rw [one_div]; linarith
  have hqe : ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ) = q := by
    have hnum : (0:ℤ) ≤ q.num := Rat.num_nonneg.mpr hq0
    rw [show ((q.num.toNat : ℕ) : ℚ) = ((q.num : ℤ) : ℚ) by exact_mod_cast Int.toNat_of_nonneg hnum]
    exact Rat.num_div_den q
  obtain ⟨S', h1, h2⟩ := OMA.greedy q.num.toNat q.den (M+1) q.den_pos (by omega)
    (by rw [hqe]; exact hq1)
  have hdisj : Disjoint S' (Finset.Icc 1 M) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := h1 x hx
    simp at hx'
    omega
  refine ⟨S' ∪ Finset.Icc 1 M, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · have := h1 n hn; omega
    · simp at hn; omega
  · rw [Finset.sum_union hdisj, ← h2, hqe]
    have : ∑ x ∈ Finset.Icc 1 M, 1 / (x:ℚ) = harmonic M := by
      rw [harmonic_eq_sum_Icc]; simp [one_div]
    rw [this, hq]; ring
