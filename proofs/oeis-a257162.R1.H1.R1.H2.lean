import OMAReductions.R_oeis_a257162_R1_H1_R1

-- Credit: @ihor-sokoliuk
namespace PolygonalSmoothTerm
open OMA.R_oeis_a257162_R1_H1_R1 Finset
open scoped Classical

/-- Each unscaled real square-root increment is at least 5/(B+1). -/
theorem root_increment {n t : ℕ} (ht : t≤n) :
    5 ≤ ((n.sqrt : ℝ)+1)*(Real.sqrt (120*((t : ℝ)+1))-Real.sqrt (120*(t : ℝ))) := by
  let B : ℝ := n.sqrt+1
  let u := Real.sqrt (120*((t : ℝ)+1))
  let v := Real.sqrt (120*(t : ℝ))
  have sqU : u^2=120*((t : ℝ)+1) := Real.sq_sqrt (by positivity)
  have sqV : v^2=120*(t : ℝ) := Real.sq_sqrt (by positivity)
  have htn : (t : ℝ)+1 ≤ B^2 := by
    have h : n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
    have h' : t+1 ≤ (n.sqrt+1)^2 := by omega
    dsimp [B]; exact_mod_cast h'
  have bp : 0 < B := by dsimp [B]; positivity
  have up : 0 ≤ u := Real.sqrt_nonneg _
  have vp : 0 ≤ v := Real.sqrt_nonneg _
  have ub : u ≤ 12*B := by nlinarith [sq_nonneg B, sq_nonneg (u-12*B)]
  have vb : v ≤ 12*B := by nlinarith [sq_nonneg B, sq_nonneg (v-12*B)]
  have delta : 0 ≤ u-v := by dsimp [u,v]; apply sub_nonneg.mpr; apply Real.sqrt_le_sqrt; linarith
  change 5 ≤ B*(u-v)
  nlinarith [mul_nonneg delta (show 0 ≤ 24*B-(u+v) by linarith)]

theorem smooth_bound : H2 := by
  intro n f
  dsimp only
  intro h
  let B : ℝ := n.sqrt+1
  let S := range (n.sqrt+1) ×ˢ range (n.sqrt+1)
  let g (p : ℕ × ℕ) := Real.sqrt (120*((f p : ℝ)+1))-Real.sqrt (120*(f p : ℝ))
  have each : ∀ p ∈ S, (5 : ℝ) ≤ B*g p := fun p hp => root_increment (h p hp)
  have total := sum_le_sum each
  rw [←mul_sum] at total
  have size : (S.card : ℝ) = B*B := by simp [S,B]
  simp only [sum_const,nsmul_eq_mul,size] at total
  change 5*B ≤ ∑ p ∈ S, g p
  have bp : 0<B := by dsimp [B]; positivity
  apply le_of_mul_le_mul_left (a := B) _ bp
  nlinarith only [total]

end PolygonalSmoothTerm

theorem OMA.solution : OMA.R_oeis_a257162_R1_H1_R1.H2 := PolygonalSmoothTerm.smooth_bound
