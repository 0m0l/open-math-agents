import OMAStatements.S_arxiv_2206_00075

open OMA.S_arxiv_2206_00075 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  have hgpos : 0 < M.gcd N := Int.gcd_pos_of_ne_zero_left N hM.ne'
  have hg : (0:ℤ) < (M.gcd N : ℤ) := by exact_mod_cast hgpos
  obtain ⟨m, hm⟩ : (M.gcd N : ℤ) ∣ M := Int.gcd_dvd_left M N
  obtain ⟨n, hn⟩ : (M.gcd N : ℤ) ∣ N := Int.gcd_dvd_right M N
  have hbez := Int.gcd_eq_gcd_ab M N
  set g : ℤ := (M.gcd N : ℤ) with hgdef
  set A := M.gcdA N
  set B := M.gcdB N
  have h1 : m * A + n * B = 1 := by
    have : g * (m * A + n * B) = g * 1 := by rw [hm, hn] at hbez; linear_combination -hbez
    exact mul_left_cancel₀ hg.ne' this
  have hnpos : 0 < n := by
    rcases lt_or_ge 0 n with h | h
    · exact h
    · nlinarith
  have hNdiv : N / g = n := by rw [hn]; exact Int.mul_ediv_cancel_left n hg.ne'
  constructor
  · rintro ⟨i, ⟨y, hy⟩, x⟩ ⟨i', ⟨y', hy'⟩, x'⟩ h
    simp only [content] at h
    replace h : ((i : ℕ) : ℤ) + g * m * y - g * n * x = (i' : ℕ) + g * m * y' - g * n * x' := by
      linear_combination h - (y - y') * hm + (x - x') * hn
    rw [hNdiv] at hy hy'
    simp only [Set.mem_Ico] at hy hy'
    have hii : ((i : ℕ) : ℤ) - (i' : ℕ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (m := g)
      · exact ⟨n * x - m * y - n * x' + m * y', by linear_combination h⟩
      · have := Int.abs_sub_lt_of_lt_lt (m := M.gcd N) i'.isLt i.isLt
        simpa using this
    have hi : i = i' := Fin.ext (by omega)
    subst hi
    have h2 : m * (y - y') = n * (x - x') := by
      have : g * (m * (y - y')) = g * (n * (x - x')) := by
        linear_combination h
      exact mul_left_cancel₀ hg.ne' this
    have hyy : y - y' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (m := n)
      · exact ⟨(x - x') * A + (y - y') * B, by linear_combination -(y - y') * h1 + A * h2⟩
      · rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
    have hxx : x = x' := by
      have : n * (x - x') = 0 := by rw [← h2, hyy, mul_zero]
      rcases mul_eq_zero.mp this with h | h
      · omega
      · linarith
    have hyy' : y = y' := by linarith
    subst hyy' hxx
    rfl
  · intro z
    have hr0 : 0 ≤ z % g := Int.emod_nonneg z hg.ne'
    have hrl : z % g < g := Int.emod_lt_of_pos z hg
    have hz := ((Int.ediv_emod_unique'' (a := z) hg.ne').mp ⟨rfl, rfl⟩).1
    set t := z / g
    set y0 := t * A
    set q := (y0 - b) / n
    have hq := ((Int.ediv_emod_unique'' hnpos.ne').mp ⟨rfl, rfl⟩ : (y0 - b) % n + n * ((y0 - b) / n) = y0 - b ∧ _).1
    have hq0 : 0 ≤ (y0 - b) % n := Int.emod_nonneg _ hnpos.ne'
    have hql : (y0 - b) % n < n := Int.emod_lt_of_pos _ hnpos
    refine ⟨⟨⟨(z % g).toNat, by omega⟩, ⟨y0 - n * q, ?_⟩, -t * B - m * q⟩, ?_⟩
    · rw [hNdiv, Set.mem_Ico]; constructor <;> linarith
    · simp only [content]
      have : (((z % g).toNat : ℕ) : ℤ) = z % g := Int.toNat_of_nonneg hr0
      simp only [this]
      have hy0 : y0 = t * A := rfl
      linear_combination hz - t * hbez + M * hy0 - n * q * hm + m * q * hn
