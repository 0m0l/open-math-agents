import OMAStatements.S_oeis_a189457

/-! Clark Kimberling's rank identity, OEIS A189457 and A186222.
First Lean proof: PR #40958. Writing x = n√2, the two floors u,v in c
satisfy u+2v = 2n-1 or 2n-2. Either case locates the last triangular
number strictly below the square without computing any further floors. -/

open OMA.S_oeis_a189457

theorem OMA.solution : type_of% @OMA.S_oeis_a189457.main := by
  intro n hn
  let x : ℝ := n * Real.sqrt 2
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hx : x ^ 2 = 2 * (n : ℝ) ^ 2 := by dsimp [x]; linear_combination (n : ℝ)^2 * hs
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  let a := (n : ℝ) * 2 / (1 + Real.sqrt 2)
  let b := (n : ℝ) * Real.sqrt 2 / (1 + Real.sqrt 2)
  let u := ⌊a⌋₊
  let v := ⌊b⌋₊
  have ha : a = 2*x - 2*n := by
    dsimp [a,x]; rw [div_eq_iff (by positivity)]; linear_combination -(2*(n:ℝ))*hs
  have hb : b = 2*n - x := by
    dsimp [b,x]; rw [div_eq_iff (by positivity)]; linear_combination (n:ℝ)*hs
  have hu : (u : ℝ) ≤ a := Nat.floor_le (by dsimp [a]; positivity)
  have hv : (v : ℝ) < b := by
    apply lt_of_le_of_ne (Nat.floor_le (by dsimp [b]; positivity))
    intro h
    have hi := (irrational_sqrt_two.natCast_mul (show n ≠ 0 by omega)).ne_int (2*(n:ℤ)-v)
    apply hi
    push_cast
    change x = _
    linarith
  have hu' : a < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv' : b < (v : ℝ) + 1 := Nat.lt_floor_add_one _
  have lo : u + 2*v < 2*n := by exact_mod_cast (show (u:ℝ)+2*v < 2*n by linarith)
  have hi : 2*n < u+2*v+3 := by exact_mod_cast (show 2*(n:ℝ) < u+2*v+3 by linarith)
  have bounds : (u:ℝ)+v+1/2 ≤ x ∧ x < (u:ℝ)+v+3/2 := by
    rcases (show u+2*v+1=2*n ∨ u+2*v+2=2*n by omega) with h|h
    · have : (u:ℝ)+2*v+1=2*n := by exact_mod_cast h
      constructor <;> linarith
    · have : (u:ℝ)+2*v+2=2*n := by exact_mod_cast h
      constructor <;> linarith
  have hset : {i : ℕ | 1 ≤ i ∧ i * (i+1) / 2 < n^2} = ↑(Finset.Icc 1 (u+v)) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
    apply and_congr_right
    intro _
    constructor
    · intro h
      have hh : (i:ℝ)*((i:ℝ)+1)+1 ≤ (n:ℝ)^2*2 := by exact_mod_cast Nat.succ_le_of_lt h
      by_contra! bad
      have : (u:ℝ)+v+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt bad
      nlinarith only [hx, hh, mul_pos (show 0 < (i:ℝ)+1/2-x by linarith) (show 0 < (i:ℝ)+1/2+x by positivity)]
    · intro h
      have : (i:ℝ) ≤ u+v := by exact_mod_cast h
      have hp := mul_nonneg (show 0 ≤ x-((i:ℝ)+1/2) by linarith)
        (show 0 ≤ x+((i:ℝ)+1/2) by positivity)
      exact_mod_cast (show (i:ℝ)*(i+1) < (n:ℝ)^2*2 by nlinarith)
  change n+u+v = n + Set.ncard _
  rw [hset, Set.ncard_coe_finset, Nat.card_Icc]
  omega
