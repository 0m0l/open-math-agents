import OMAStatements.S_oeis_a189786

/-!
Harvey P. Dale's conjecture for A189786. R. J. Mathar identified exceptional
terms in the OEIS entry. The original statement is PR #24712. The first
formal disproof is PR #24941, followed by the proof revision in PR #62609.
The upstream proof used index 350.
Here the triple-angle identity shows that the forbidden values are unbounded.
-/

open Real OMA.S_oeis_a189786

private theorem forbidden (j : ℕ) :
    ∃ n x : ℕ, 1 ≤ n ∧ j ≤ x ∧ a n = 8 * (x : ℤ) + 6 := by
  let s := arcsin (5/13)
  let t := arcsin (12/13)
  have hs : 0 < s := arcsin_pos.mpr (by norm_num)
  have ht : 0 < t := arcsin_pos.mpr (by norm_num)
  have sum : π / 2 = s + t := by
    have h := arccos_eq_arcsin (show (0:ℝ) ≤ 5/13 by norm_num)
    rw [arccos_eq_pi_div_two_sub_arcsin] at h
    norm_num [show (1:ℝ)-(5/13)^2 = (12/13)^2 by norm_num, sqrt_sq] at h
    dsimp [s,t]
    linarith
  have small : s < π / 6 := by
    apply (arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).2
    rw [sin_pi_div_six]
    norm_num
  have triple : t < 3*s := by
    apply (arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith⟩).2
    rw [sin_three_mul, show sin s = 5/13 from sin_arcsin (by norm_num) (by norm_num)]
    norm_num
  let d := 3*s-t
  have hd : 0 < d := sub_pos.mpr triple
  let b := 4*j+3
  let k := ⌈(b:ℝ)*t/d⌉₊
  have low : (b:ℝ)*t ≤ k*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have high : (k:ℝ)*d < (b:ℝ)*t+d := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (b:ℝ)*t/d by positivity)
    calc
      _ < ((b:ℝ)*t/d+1)*d := mul_lt_mul_of_pos_right h hd
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul]
  have hk : 0 < k := Nat.ceil_pos.mpr (by dsimp [b]; positivity)
  refine ⟨3*k,k+j,by omega,by omega,?_⟩
  have floorAt (u : ℝ) (v : ℤ) (h : (v:ℝ)*t ≤ u ∧ u < ((v:ℝ)+1)*t) :
      ⌊u/t⌋ = v := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ ht).2 h.1,(div_lt_iff₀ ht).2 h.2⟩
  change ((3*k:ℕ):ℤ) + ⌊((3*k:ℕ):ℝ)*(π/2)/t⌋ + ⌊((3*k:ℕ):ℝ)*s/t⌋ = _
  push_cast
  dsimp [d] at low high
  rw [floorAt _ (4*k+b) (by push_cast; constructor <;> nlinarith [congrArg (fun z => (k:ℝ)*z) sum]),
      floorAt _ (k+b) (by push_cast; constructor <;> nlinarith)]
  dsimp [b]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a189786.main) := by
  intro h
  obtain ⟨n,x,hn,_,hx⟩ := forbidden 0
  exact ((h _).mp ⟨n,hn,hx⟩).2.2 ⟨x,rfl⟩
