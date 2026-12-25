import OMAStatements.S_mo_255011

open Filter

private def smallTriple (n : ℤ) :=
  {v : Fin 3 × Fin 3 × Fin 3 //
    ((v.1.val : ℤ) - 1)^2 + ((v.2.1.val : ℤ) - 1)^2 +
      ((v.2.2.val : ℤ) - 1)^2 = n}

private instance (n : ℤ) : Fintype (smallTriple n) := by
  unfold smallTriple
  infer_instance

private theorem small_card (n : ℤ) (hn : n ≤ 3) :
    Nat.card {v : ℤ × ℤ × ℤ // v.1^2 + v.2.1^2 + v.2.2^2 = n} =
      Fintype.card (smallTriple n) := by
  rw [← Nat.card_eq_fintype_card]
  have bound (x y z : ℤ) (h : x^2 + y^2 + z^2 = n) :
      0 ≤ x + 1 ∧ x + 1 < 3 := by
    have h' : x^2 ≤ 3 := by nlinarith [sq_nonneg y, sq_nonneg z]
    constructor
    · by_contra! q
      have hx : x ≤ -2 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -x - 2 by omega) (show 0 ≤ -x + 2 by omega)]
    · by_contra! q
      have hx : 2 ≤ x := by omega
      nlinarith [mul_nonneg (show 0 ≤ x - 2 by omega) (show 0 ≤ x + 2 by omega)]
  let enc (x : ℤ) (h : 0 ≤ x + 1 ∧ x + 1 < 3) : Fin 3 :=
    ⟨(x + 1).toNat, by omega⟩
  have enc_val (x : ℤ) (h : 0 ≤ x + 1 ∧ x + 1 < 3) :
      ((enc x h).val : ℤ) - 1 = x := by
    simp [enc, Int.toNat_of_nonneg h.1]
  refine Nat.card_congr
    { toFun := fun ⟨⟨x,y,z⟩, h⟩ =>
        ⟨(enc x (bound x y z h),
          enc y (bound y x z (by linarith only [h])),
          enc z (bound z x y (by linarith only [h]))), by
          dsimp
          simpa only [enc_val] using h⟩
      invFun := fun ⟨⟨x,y,z⟩, h⟩ => ⟨((x.val : ℤ)-1, (y.val : ℤ)-1, (z.val : ℤ)-1), h⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨x,y,z⟩, h⟩
    apply Subtype.ext
    dsimp
    simp only [enc_val]
  · rintro ⟨⟨x,y,z⟩, h⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      simp [enc]
    · apply Prod.ext <;> apply Fin.ext <;> simp [enc]

private theorem square_mod_eight (x : ℤ) :
    x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  have lo : 0 ≤ x % 8 := Int.emod_nonneg _ (by norm_num)
  have hi : x % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have hm : x^2 % 8 = (x % 8)^2 % 8 := by
    simpa only [pow_two] using Int.mul_emod x x 8
  rw [hm]
  interval_cases (x % 8) <;> norm_num

private theorem square_mod_four (x : ℤ) :
    x^2 % 4 = 1 ∨ (x^2 % 4 = 0 ∧ x % 2 = 0) := by
  have lo : 0 ≤ x % 4 := Int.emod_nonneg _ (by norm_num)
  have hi : x % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have hm : x^2 % 4 = (x % 4)^2 % 4 := by
    simpa only [pow_two] using Int.mul_emod x x 4
  have hp : x % 2 = (x % 4) % 2 := by omega
  rw [hm, hp]
  interval_cases (x % 4) <;> norm_num

private theorem obstruction (x y z : ℤ) :
    (x^2 + y^2 + z^2) % 8 ≠ 7 := by
  rcases square_mod_eight x with h | h | h <;>
    rcases square_mod_eight y with i | i | i <;>
    rcases square_mod_eight z with j | j | j <;> omega

private theorem descent (a b : ℕ) (x y z : ℤ) :
    x^2 + y^2 + z^2 ≠ (4 : ℤ)^a * (8 * (b : ℤ) + 7) := by
  induction a generalizing x y z with
  | zero =>
      intro h
      norm_num at h
      have hh := obstruction x y z
      omega
  | succ a ih =>
      intro h
      rw [pow_succ (4 : ℤ) a] at h
      have hm : (x^2 + y^2 + z^2) % 4 = 0 := by
        rw [h, mul_right_comm, Int.mul_emod]
        simp
      have he : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
        rcases square_mod_four x with hx | ⟨hx, ex⟩ <;>
          rcases square_mod_four y with hy | ⟨hy, ey⟩ <;>
          rcases square_mod_four z with hz | ⟨hz, ez⟩ <;> omega
      apply ih (x / 2) (y / 2) (z / 2)
      have hx : x = 2 * (x / 2) := by omega
      have hy : y = 2 * (y / 2) := by omega
      have hz : z = 2 * (z / 2) := by omega
      rw [hx, hy, hz] at h
      linarith only [show 4 * ((x / 2)^2 + (y / 2)^2 + (z / 2)^2) =
        4 * ((4 : ℤ)^a * (8 * (b : ℤ) + 7)) by linear_combination h]

theorem OMA.solution : type_of% @OMA.S_mo_255011.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro α
    simpa [neg_div] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α (Real.pi / 2)
      (show 0 < Real.pi / 2 by positivity)
  · rw [small_card 0 (by norm_num)]
    decide
  · rw [small_card 1 (by norm_num)]
    decide
  · rw [small_card 3 (by norm_num)]
    decide
  · apply Nat.card_eq_zero.mpr
    apply Or.inl
    exact ⟨fun ⟨⟨x,y,z⟩,h⟩ => obstruction x y z (by rw [h]; norm_num)⟩
  · exact fun a b x y z => ⟨obstruction x y z, descent a b x y z⟩
  · intro z hz
    have hn (n : ℤ) :
        ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)^2 * z)‖ =
          Real.exp (-2 * Real.pi * (n : ℝ)^2 * z.im) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.mul_im, pow_two]
    refine ⟨hn, Summable.of_norm ?_⟩
    simp only [hn]
    let c : ℝ := -2 * Real.pi * z.im
    have hc : c < 0 := by dsimp [c]; nlinarith [mul_pos Real.pi_pos hz]
    have hs : Summable (fun n : ℕ => Real.exp (c * (n : ℝ)^2)) := by
      apply Real.summable_exp_nat_mul_of_ge hc
      intro n
      by_cases h : n = 0
      · simp [h]
      have h₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h₁)]
    have hsZ : Summable (fun n : ℤ => Real.exp (c * (n : ℝ)^2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · simpa using hs
      · simpa [neg_sq] using hs
    have harg (n : ℤ) : c * (n : ℝ)^2 = -2 * Real.pi * (n : ℝ)^2 * z.im := by
      dsimp [c]
      ring
    simpa only [harg] using hsZ
