import OMAReductions.R_oeis_a397150_R1

private theorem grid (x y z : ℝ) (xy : x < y) (small : |x-y| ≤ 1)
    (seg : z ∈ Set.uIcc x y) :
    let k := sInf {j : ℕ | ⌊(10 : ℝ)^j*x⌋ ≠ ⌊(10 : ℝ)^j*y⌋}
    (k : ℝ) ≤ -Real.log |x-y| / Real.log 10 + 1 ∧
    ∃ j : ℤ, |z - (j : ℝ) / 10^k| ≤ |x-y| := by
  rw [Set.uIcc_of_le xy.le] at seg
  rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr xy)] at small ⊢
  let S := {j : ℕ | ⌊(10 : ℝ)^j*x⌋ ≠ ⌊(10 : ℝ)^j*y⌋}
  let k := sInf S
  have pos := sub_pos.mpr xy
  have short (m : ℕ) (hm : m ∉ S) : (10:ℝ)^m * (y-x) < 1 := by
    have e : ⌊(10:ℝ)^m*x⌋ = ⌊(10:ℝ)^m*y⌋ := not_ne_iff.mp hm
    have h := Int.lt_floor_add_one ((10:ℝ)^m*y)
    rw [← e] at h
    linarith [Int.floor_le ((10:ℝ)^m*x)]
  have non : S.Nonempty := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/(y-x)) (show (1:ℝ) < 10 by norm_num)
    exact ⟨m, fun h => (short m (fun hn => hn h)).not_gt ((div_lt_iff₀ pos).mp hm)⟩
  have lg : 0 < Real.log 10 := Real.log_pos (by norm_num)
  constructor
  · change (k:ℝ) ≤ _
    cases h : k with
    | zero =>
      have u := div_nonneg (neg_nonneg.mpr (Real.log_nonpos pos.le small)) lg.le
      simp only [Nat.cast_zero]
      linarith
    | succ m =>
      have hm : m ∉ S := fun hmem => by
        have : k ≤ m := Nat.sInf_le hmem
        omega
      have u := Real.log_nonpos (by positivity) (short m hm).le
      rw [Real.log_mul (by positivity) pos.ne', Real.log_pow] at u
      rw [Nat.cast_succ]
      exact add_le_add_left ((le_div_iff₀ lg).mpr (by linarith)) _
  · have ne : ⌊(10:ℝ)^k*x⌋ ≠ ⌊(10:ℝ)^k*y⌋ := Nat.sInf_mem non
    have step : ⌊(10:ℝ)^k*x⌋ + 1 ≤ ⌊(10:ℝ)^k*y⌋ := by
      have hh := Int.floor_mono (mul_le_mul_of_nonneg_left xy.le
        (show (0:ℝ) ≤ 10^k by positivity))
      omega
    let j := ⌊(10:ℝ)^k*y⌋
    have hp : (0:ℝ) < 10^k := by positivity
    have low : x ≤ (j:ℝ) / 10^k := by
      rw [le_div_iff₀ hp, mul_comm]
      apply le_trans (Int.lt_floor_add_one _).le
      unfold j
      exact_mod_cast step
    have high : (j:ℝ) / 10^k ≤ y := by
      rw [div_le_iff₀ hp, mul_comm]
      exact Int.floor_le _
    exact ⟨j, abs_le.mpr ⟨by linarith [seg.1], by linarith [seg.2]⟩⟩

theorem OMA.solution : OMA.R_oeis_a397150_R1.H1 := by
  intro x y z ne small seg
  have e (j : ℕ) (a : ℚ) : ⌊(10 : ℚ)^j*a⌋ = ⌊(10 : ℝ)^j*a⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast
    rfl
  simp only [e]
  have h : (x:ℝ) ≠ y := by exact_mod_cast ne
  rcases h.lt_or_gt with lt|lt
  · exact grid _ _ z lt small seg
  · rw [Set.uIcc_comm] at seg
    rw [abs_sub_comm] at small
    have ans := grid _ _ z lt small seg
    simp only [abs_sub_comm (y:ℝ) (x:ℝ),
      ne_comm (a := ⌊(10:ℝ)^_*(y:ℝ)⌋)] at ans
    exact ans
