import OMAReductions.R_oeis_a000705_R1

-- Credit: @harvitronix
namespace OMA.R_oeis_a000705_R1_H2_R1

theorem score_series {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => ((1 / (2 * a + 1)) ^ 2) ^ k / (2 * k + 1 : ℝ)) (((2*a+1)/2 * Real.log (1+a⁻¹))) := by
  apply ((Real.hasSum_log_one_add_inv ha).mul_left ((2 * a + 1) / 2)).congr_fun
  intro k
  rw [pow_add, pow_mul]
  field_simp

theorem score_bounds {a : ℝ} (ha : 0 < a) :
    let x := (1 / (2 * a + 1)) ^ 2
    1 + x / 3 ≤ ((2*a+1)/2 * Real.log (1+a⁻¹)) ∧ ((2*a+1)/2 * Real.log (1+a⁻¹)) ≤ 1 + x / (3 * (1 - x)) := by
  let x := (1 / (2 * a + 1)) ^ 2
  change 1 + x / 3 ≤ _ ∧ _ ≤ 1 + x / (3 * (1 - x))
  have hx : 0 ≤ x := sq_nonneg _
  have hx' : x < 1 := by
    have h : 1 / (2 * a + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    dsimp [x]
    nlinarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ 2*a+1)]
  have ht := (hasSum_nat_add_iff' 1).2 (score_series ha)
  change HasSum (fun k : ℕ => x ^ (k+1) / (2 * ((k+1 : ℕ) : ℝ) + 1)) _ at ht
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, mul_zero, zero_add, div_one] at ht
  constructor
  · have h := ht.summable.le_tsum 0 (fun j _ => by positivity)
    rw [ht.tsum_eq] at h
    norm_num at h
    linarith
  · have hg := (hasSum_geometric_of_lt_one hx hx').mul_left (x / 3)
    have h := hasSum_le (fun k => show x^(k+1) / (2 * ((k+1 : ℕ) : ℝ) + 1) ≤ x/3 * x^k by
      rw [pow_succ]
      calc
        _ ≤ x^k * x / 3 := by gcongr; push_cast; linarith
        _ = _ := by ring) ht hg
    simpa [add_comm, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using (sub_le_iff_le_add.mp h)


theorem score_strict {a b : ℝ} (hb : 0 < b) (h : b < a) : ((2*a+1)/2 * Real.log (1+a⁻¹)) < ((2*b+1)/2 * Real.log (1+b⁻¹)) := by
  have ha := hb.trans h
  have hbase : 1 / (2*a+1) < 1 / (2*b+1) := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  apply hasSum_lt (i := 1) _ _ (score_series ha) (score_series hb)
  · intro k
    dsimp
    gcongr
  · norm_num
    gcongr

/-- A collision at levels a > b forces an odd-over-odd approximation to the log ratio. -/
theorem approximation {a b k : ℝ} (hb : 1 ≤ b) (hab : b < a)
    (ht : Real.log (1+b⁻¹) = k * Real.log (1+a⁻¹)) :
    let A := 2*a+1
    let B := 2*b+1
    0 < k - A/B ∧ B^2 * (k - A/B) ≤ 3*(A/B)/8 ∧ (k < 8/5 → B^2 * (k - A/B) < 2/5) := by
  let A := 2*a+1
  let B := 2*b+1
  let R := A/B
  change 0 < k-R ∧ B^2*(k-R) ≤ 3*R/8 ∧ (k < 8/5 → B^2*(k-R) < 2/5)
  have hb0 : 0 < b := by linarith
  have ha := hb0.trans hab
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hB3 : 3 ≤ B := by dsimp [B]; linarith
  have hR : 0 < R := div_pos hA hB
  have eq : k * ((2*a+1)/2 * Real.log (1+a⁻¹)) = R * ((2*b+1)/2 * Real.log (1+b⁻¹)) := by
    dsimp [R,A,B]; rw [ht]; field_simp
  have hsa : 0 < ((2*a+1)/2 * Real.log (1+a⁻¹)) := by
    exact mul_pos (by positivity) (Real.log_pos (by simp [ha]))
  have hRk : R < k := by
    apply (mul_lt_mul_iff_left₀ hsa).mp
    rw [eq]
    exact mul_lt_mul_of_pos_left (score_strict hb0 hab) hR
  have h1 := (score_bounds ha).1
  change 1 + (1/A)^2/3 ≤ _ at h1
  have h2 := (score_bounds hb0).2
  change _ ≤ 1 + (1/B)^2/(3*(1-(1/B)^2)) at h2
  have hsB : B^2*(((2*b+1)/2 * Real.log (1+b⁻¹))-1) ≤ 3/8 := by
    have hb2 : 1 < B^2 := by nlinarith [sq_nonneg (B-3)]
    have hf : (1/B)^2/(3*(1-(1/B)^2)) = 1/(3*(B^2-1)) := by
      field_simp
    rw [hf] at h2
    have h9 : 9 ≤ B^2 := by nlinarith [sq_nonneg (B-3)]
    have hub : B^2 / (3*(B^2-1)) ≤ 3/8 := by
      apply (div_le_iff₀ (by positivity)).mpr; linarith
    calc
      _ ≤ B^2 * (1 / (3*(B^2-1))) := by gcongr; linarith
      _ = _ := by ring
      _ ≤ _ := hub
  have hbase : B^2*(k-R) ≤ 3*R/8 := by
    have hsa1 : 1 ≤ ((2*a+1)/2 * Real.log (1+a⁻¹)) := le_trans (by nlinarith [sq_nonneg (1/A)] : 1 ≤ 1+(1/A)^2/3) h1
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hsB),
      mul_nonneg (mul_nonneg (sq_nonneg B) (hR.trans hRk).le) (sub_nonneg.mpr hsa1),
      congrArg (fun z : ℝ => B^2*z) eq]
  refine ⟨sub_pos.mpr hRk, hbase, ?_⟩
  intro hk
  have hAub : A < (8/5)*B := (div_lt_iff₀ hB).mp (hRk.trans hk)
  have hsA : 25/192 ≤ B^2*(((2*a+1)/2 * Real.log (1+a⁻¹))-1) := by
    have hh : 25 / 192 ≤ B^2 * ((1/A)^2 / 3) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hAub.le) (show 0 ≤ (8/5)*B+A by positivity)]
    nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr h1)]
  nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hsB),
    mul_nonneg (hR.trans hRk).le (sub_nonneg.mpr hsA),
    congrArg (fun z : ℝ => B^2*z) eq]

/-- For close primes only convergents below their log ratio within the stated error need testing. -/
def H1 : Prop := ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
  let k := Real.log q / Real.log p
  let B := 2*(b:ℝ)+1
  let err := k - (2*(a:ℝ)+1)/B
  k < 8/5 → 0 < err → B^2 * err < 2/5 →
  (∃ j : ℕ, ((2*a+1 : ℕ) : ℚ) / (2*b+1 : ℕ) = k.convergent j) →
  Real.log (1+(b:ℝ)⁻¹) ≠ k * Real.log (1+(a:ℝ)⁻¹)

/-- For separated primes the odd numerator must lie in a one-sided interval. -/
def H2 : Prop := ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < b → b < a →
  let k := Real.log q / Real.log p
  let B := (2*(b:ℝ)+1)
  let err := k - (2*(a:ℝ)+1)/B
  8/5 ≤ k → 0 < err → B^2 * err ≤ 3*((2*(a:ℝ)+1)/B)/8 →
  Real.log (1+(b:ℝ)⁻¹) ≠ k * Real.log (1+(a:ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_oeis_a000705_R1.H2 := by
  intro close far p q a b hp hq hpq ha hb ε he hpa hqb
  wlog hlt : p < q generalizing p q a b
  · exact this q p b a hq hp hpq.symm hb ha hqb hpa (by omega)
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have hab : b < a := by
    have h := Real.rpow_lt_rpow (Nat.cast_nonneg p) (show (p:ℝ) < q by exact_mod_cast hlt) he
    rw [hpa,hqb,div_lt_div_iff₀ ha0 hb0] at h
    exact_mod_cast (show (b:ℝ) < a by linarith)
  let k := Real.log q / Real.log p
  have ht : Real.log (1+(b:ℝ)⁻¹) = k * Real.log (1+(a:ℝ)⁻¹) := by
    have hf (x : ℝ) (hx : 0 < x) : (x+1)/x = 1+x⁻¹ := by field_simp
    rw [← hf a ha0, ← hf b hb0, ← hpa, ← hqb,
      Real.log_rpow (by exact_mod_cast hq.pos), Real.log_rpow (by exact_mod_cast hp.pos)]
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    dsimp [k]; field_simp
  obtain ⟨hpos,hwide,hclose⟩ := approximation (by exact_mod_cast hb : 1 ≤ (b:ℝ))
    (by exact_mod_cast hab : (b:ℝ) < a) ht
  by_cases hk : k < 8/5
  · apply close p q a b hp hq hlt hb hab hk hpos (hclose hk) _ ht
    let r := ((2*a+1 : ℕ) : ℚ) / (2*b+1 : ℕ)
    have hd : r.den ∣ 2*b+1 := by
      have hd' := Rat.den_dvd ((2*a+1:ℕ):ℤ) ((2*b+1:ℕ):ℤ)
      rw [Rat.divInt_eq_div] at hd'
      dsimp [r]
      simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using hd'
    have hden : (r.den:ℝ) ≤ 2*(b:ℝ)+1 := by exact_mod_cast Nat.le_of_dvd (by omega) hd
    have hr : (r:ℝ) = (2*(a:ℝ)+1)/(2*(b:ℝ)+1) := by dsimp [r]; push_cast; rfl
    apply Real.exists_rat_eq_convergent (q := r)
    rw [hr, abs_of_pos hpos]
    apply (lt_div_iff₀ (by positivity)).mpr
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg r.den) hden 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) hpos.le, hclose hk]
  · exact far p q a b hp hq hlt hb hab (le_of_not_gt hk) hpos hwide ht

end OMA.R_oeis_a000705_R1_H2_R1
