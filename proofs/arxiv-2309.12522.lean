import OMAStatements.S_arxiv_2309_12522

open OMA.S_arxiv_2309_12522

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_12522.main := by
  have hpow_all (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ m ih =>
      push_cast
      rw [pow_succ]
      have : (0 : ℝ) ≤ m := by positivity
      linarith
  intro n r hn hr hnr
  have hpow := hpow_all n
  have hn2 : 2 ≤ n := by
    by_contra h
    have : (n : ℝ) < 2 := by exact_mod_cast (show n < 2 by omega)
    linarith
  have hr0 : (0 : ℝ) < r := by linarith
  let a : ℝ := (n : ℝ) / r
  change k n a ((r : ℝ) ^ (n - 1)) (1 / (r : ℝ)) < 1
  have har : a * r = n := by dsimp [a]; field_simp
  have ha1 : 1 < a := by
    dsimp [a]
    exact (lt_div_iff₀ hr0).2 (by simpa using hnr)
  have ha2 : a < 2 := by
    dsimp [a]
    exact (div_lt_iff₀ hr0).2 (by linarith)
  have hb : 0 < a - 1 := by linarith
  have ha : 0 < a := by linarith
  have hcompare : (2 * (a - 1))^n ≤ a^n :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at hcompare
  have hbp : 0 < (a - 1)^n := pow_pos hb _
  have hbig : (r + 1 : ℝ) * (a - 1)^n < a^n := by
    apply lt_of_lt_of_le _ hcompare
    apply mul_lt_mul_of_pos_right _ hbp
    linarith
  have hdiff : 0 < a^n - (a - 1)^n := by
    have : 0 < (r : ℝ) * (a - 1)^n := mul_pos hr0 hbp
    nlinarith
  have hden : 0 < ((n : ℝ) + 1) * (a^n - (a - 1)^n) := by positivity
  have hs : n - 1 = (n - 2) + 1 := by omega
  have hcancel : (r : ℝ)^(n-1) * (1 / (r : ℝ))^(n-2) = r := by
    rw [hs, pow_succ, div_pow, one_pow]
    have hp : (r : ℝ)^(n-2) ≠ 0 := pow_ne_zero _ (ne_of_gt hr0)
    field_simp
  unfold k
  rw [hcancel, pow_succ, pow_succ]
  have hpos : 0 < (2 - a) * (a^n - (r + 1) * (a - 1)^n) :=
    mul_pos (by linarith) (sub_pos.mpr hbig)
  have hd : ((n : ℝ) + 1) * (a^n - (a - 1)^n) ≠ 0 := ne_of_gt hden
  have heq :
      (a^n * a - (a - 1)^n * (a - 1)) / (((n : ℝ) + 1) * (a^n - (a - 1)^n)) * r +
        (a^n * a - (a + n) * (a - 1)^n) / (2 * ((n : ℝ) + 1) * (a^n - (a - 1)^n)) =
      (2 * r * (a^n * a - (a - 1)^n * (a - 1)) +
        (a^n * a - (a + n) * (a - 1)^n)) / (2 * (((n : ℝ) + 1) * (a^n - (a - 1)^n))) := by
    have hd2 : 2 * ((n : ℝ) + 1) * (a^n - (a - 1)^n) ≠ 0 := by positivity
    field_simp
    <;> ring
  rw [heq]
  apply (div_lt_iff₀ (show 0 < 2 * (((n : ℝ) + 1) * (a^n - (a - 1)^n)) by positivity)).2
  nlinarith [congrArg (fun x : ℝ => x * a^n) har,
    congrArg (fun x : ℝ => x * (a - 1)^n) har]
