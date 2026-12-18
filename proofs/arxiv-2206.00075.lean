import OMAStatements.S_arxiv_2206_00075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  have kpos : 0 < M.gcd N := Int.gcd_pos_of_ne_zero_left N hM.ne'
  have kposZ : (0 : ℤ) < (M.gcd N : ℤ) := by exact_mod_cast kpos
  obtain ⟨M', hM'⟩ := Int.gcd_dvd_left (a := M) (b := N)
  obtain ⟨N', hN'⟩ := Int.gcd_dvd_right (a := M) (b := N)
  have hcop := Int.gcd_div_gcd_div_gcd (i := M) (j := N) kpos
  have eM : M / (M.gcd N : ℤ) = M' := by
    exact Int.ediv_eq_of_eq_mul_right kposZ.ne' hM'
  have eN : N / (M.gcd N : ℤ) = N' := by
    exact Int.ediv_eq_of_eq_mul_right kposZ.ne' hN'
  rw [eM, eN] at hcop
  have hbez := Int.gcd_eq_gcd_ab M N
  generalize hkk : (M.gcd N : ℤ) = k at *
  have N'pos : 0 < N' := by
    rcases lt_trichotomy N' 0 with h | h | h
    · nlinarith
    · subst h; simp at hN'; omega
    · exact h
  have hcop' : IsCoprime M' N' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨y, hy⟩, x⟩ ⟨⟨i', hi'⟩, ⟨y', hy'⟩, x'⟩ h
    simp only [OMA.S_arxiv_2206_00075.content] at h
    have hy1 := hy.1
    have hy2 := hy.2
    have hy1' := hy'.1
    have hy2' := hy'.2
    rw [hkk, eN] at hy2 hy2'
    have hik : (i : ℤ) < k := by rw [← hkk]; exact_mod_cast hi
    have hik' : (i' : ℤ) < k := by rw [← hkk]; exact_mod_cast hi'
    have hdiv : k ∣ ((i : ℤ) - i') := ⟨N' * (x - x') - M' * (y - y'), by rw [hM', hN'] at h; linarith⟩
    have hii : (i : ℤ) = i' := by
      have := Int.eq_zero_of_abs_lt_dvd hdiv (by rw [abs_lt]; constructor <;> omega)
      omega
    have h2 : k * (M' * (y - y')) = k * (N' * (x - x')) := by rw [hM', hN'] at h; linarith
    have h3 : M' * (y - y') = N' * (x - x') := mul_left_cancel₀ kposZ.ne' h2
    have h4 : N' ∣ M' * (y - y') := ⟨x - x', h3⟩
    have h5 : N' ∣ y - y' := hcop'.symm.dvd_of_dvd_mul_left h4
    have h6 : y - y' = 0 := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
    have h7 : x - x' = 0 := by
      rw [h6, mul_zero] at h3
      rcases mul_eq_zero.mp h3.symm with h | h
      · omega
      · exact h
    have hii' : i = i' := by exact_mod_cast hii
    subst hii'
    have : y = y' := by omega
    subst this
    have : x = x' := by omega
    subst this
    rfl
  · intro c
    have r0 : 0 ≤ c % k := Int.emod_nonneg _ kposZ.ne'
    have r1 : c % k < k := Int.emod_lt_of_pos _ kposZ
    have e1 : c % k + k * (c / k) = c := by rw [Int.emod_def]; ring
    have s0 : 0 ≤ (M.gcdA N * (c / k) - b) % N' := Int.emod_nonneg _ N'pos.ne'
    have s1 : (M.gcdA N * (c / k) - b) % N' < N' := Int.emod_lt_of_pos _ N'pos
    have e2 : (M.gcdA N * (c / k) - b) % N' + N' * ((M.gcdA N * (c / k) - b) / N')
        = M.gcdA N * (c / k) - b := by rw [Int.emod_def]; ring
    refine ⟨⟨⟨(c % k).toNat, ?_⟩, ⟨b + (M.gcdA N * (c / k) - b) % N', ?_⟩,
      -(M.gcdB N * (c / k) + M' * ((M.gcdA N * (c / k) - b) / N'))⟩, ?_⟩
    · have : ((c % k).toNat : ℤ) < (M.gcd N : ℤ) := by rw [hkk]; omega
      exact_mod_cast this
    · rw [hkk, eN]
      simp only [Set.mem_Ico]
      constructor <;> omega
    · simp only [OMA.S_arxiv_2206_00075.content]
      rw [Int.toNat_of_nonneg r0]
      linear_combination e1 + M * e2 - (c / k) * hbez + (((M.gcdA N * (c / k) - b) / N') * M') * hN' - (((M.gcdA N * (c / k) - b) / N') * N') * hM'
