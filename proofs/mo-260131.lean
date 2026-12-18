import OMAStatements.S_mo_260131

open OMA.S_mo_260131

namespace OMA.P_mo_260131

def LL : (ℤ × ℤ) →ₗ[ℤ] Mat where
  toFun p := !![(p.1 : ℚ), (p.2 : ℚ); 2 * (p.2 : ℚ), (p.1 : ℚ)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

lemma LL_apply (a b : ℤ) : LL (a, b) = !![(a : ℚ), (b : ℚ); 2 * (b : ℚ), (a : ℚ)] := rfl

lemma LL_det (a b : ℤ) : (LL (a, b)).det = (a : ℚ) ^ 2 - 2 * (b : ℚ) ^ 2 := by
  rw [LL_apply, Matrix.det_fin_two_of]
  ring

lemma LL_inj : Function.Injective LL := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h1 := congrArg (fun A : Mat => A 0 0) h
  have h2 := congrArg (fun A : Mat => A 0 1) h
  simp [LL_apply] at h1 h2
  simp [h1, h2]

lemma no_sqrt2 (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  have h : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
  rw [← h, Real.sqrt_sq_eq_abs]
  push_cast
  rfl

lemma det_ne (a b : ℤ) (hab : (a, b) ≠ 0) : (a : ℚ) ^ 2 - 2 * (b : ℚ) ^ 2 ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · subst hb
    have : (a : ℚ) = 0 := by
      have : (a : ℚ) ^ 2 = 0 := by simpa using h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have ha : a = 0 := by exact_mod_cast this
    exact hab (by simp [ha])
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    apply no_sqrt2 ((a : ℚ) / b)
    rw [div_pow]
    field_simp
    linarith

def seq : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((seq n).1 + 2 * (seq n).2, (seq n).1 + (seq n).2)

lemma seq_prop (n : ℕ) : ((seq n).1 ^ 2 - 2 * (seq n).2 ^ 2 = 1 ∨
    (seq n).1 ^ 2 - 2 * (seq n).2 ^ 2 = -1) ∧ 0 < (seq n).1 ∧ 0 ≤ (seq n).2 := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [seq]
    refine ⟨?_, by omega, by omega⟩
    rcases h1 with h | h
    · right; linear_combination (-1 : ℤ) * h
    · left; linear_combination (-1 : ℤ) * h

lemma seq_strict : StrictMono (fun n => (seq n).1 + (seq n).2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨_, h2, h3⟩ := seq_prop n
  simp only [seq]
  omega

lemma seq_inj : Function.Injective seq := by
  intro m n h
  apply seq_strict.injective
  simp [h]

end OMA.P_mo_260131

open OMA.P_mo_260131 in
theorem OMA.solution : type_of% @OMA.S_mo_260131.main := by
  refine ⟨LL, LL_inj, ?_, ?_⟩
  · rintro A ⟨⟨a, b⟩, rfl⟩ hA
    rw [LL_det]
    apply det_ne
    rintro h
    apply hA
    rw [h, map_zero]
  · intro s hs
    have hmem : ∀ n, LL (seq n) ∈ LinearMap.range LL ∧ LL (seq n) ≠ 0 := by
      intro n
      refine ⟨⟨seq n, rfl⟩, ?_⟩
      intro h0
      have : seq n = 0 := LL_inj (by rw [h0, map_zero])
      have := (seq_prop n).2.1
      simp_all
    let g : ℕ → {A : Mat // A ∈ LinearMap.range LL ∧ A ≠ 0} := fun n => ⟨LL (seq n), hmem n⟩
    have hg : Function.Injective g := by
      intro m n h
      apply seq_inj
      apply LL_inj
      exact congrArg Subtype.val h
    have hs2 := hs.comp_injective hg
    have hval : ∀ n, ((|(g n).val.det| : ℚ) : ℂ) ^ (-s) = 1 := by
      intro n
      have hd : |(g n).val.det| = 1 := by
        show |(LL (seq n)).det| = 1
        have hp := (seq_prop n).1
        rw [show seq n = ((seq n).1, (seq n).2) from rfl, LL_det]
        rcases hp with h | h
        · have h' : ((seq n).1 : ℚ) ^ 2 - 2 * ((seq n).2 : ℚ) ^ 2 = 1 := by exact_mod_cast h
          rw [h']
          simp
        · have h' : ((seq n).1 : ℚ) ^ 2 - 2 * ((seq n).2 : ℚ) ^ 2 = -1 := by exact_mod_cast h
          rw [h']
          norm_num
      rw [hd]
      simp
    have ht := hs2.tendsto_atTop_zero
    simp only [Function.comp_def, hval] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
