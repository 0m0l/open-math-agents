import OMAStatements.S_mse_4265952

/-!
A symmetric counterexample to the pentagon inequality. The unchanged statement
is due to @Dugongue in https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14938 .
Vengy previously gave a different counterexample in
https://math.stackexchange.com/questions/4265952#comment11107381_4265952 .
The coordinates below give diameter √65, perimeter 2√65 + 2√10 + 2,
and distance sums 30 and 4√65 for the vertex farthest from the origin.
-/

namespace OMA.S_mse_4265952
open Real

private noncomputable def v (x y : ℝ) : Point2 := WithLp.toLp 2 ![x,y]
private noncomputable def P : Fin 5 → Point2 := ![v 6 0,v (-1) 4,v (-2) 1,v (-2) (-1),v (-1) (-4)]

private theorem point_dist (x y z w : ℝ) : dist (v x y) (v z w) = √((x-z)^2+(y-w)^2) := by
  simp [v,EuclideanSpace.dist_eq,Fin.sum_univ_succ,Real.dist_eq]
private theorem point_norm (x y : ℝ) : ‖v x y‖ = √(x^2+y^2) := by
  simp [v,EuclideanSpace.norm_eq,Fin.sum_univ_succ]
private theorem point_proj (x y : ℝ) : projOnto (v 6 0) (v x y) = v x 0 := by
  simp only [projOnto,point_norm]
  ext i
  fin_cases i <;> norm_num [v,PiLp.inner_apply,Fin.sum_univ_succ,real_inner_comm]; ring

private lemma next_point (i : Fin 5) : P (i+1) =
    ![v (-1) 4,v (-2) 1,v (-2) (-1),v (-1) (-4),v 6 0] i := by fin_cases i <;> rfl

private lemma strict_convex : IsConvexPentagon P := by
  left
  intro i j hi hj
  rw [next_point]
  fin_cases i <;> fin_cases j <;> first | exact (hi (by decide)).elim | exact (hj (by decide)).elim | norm_num [P,cross2,v]

private lemma centroid : ∑ i,P i=0 := by
  ext i
  fin_cases i <;> norm_num [Fin.sum_univ_succ,P,v]

private lemma feasible : ∀ i j, dist (P i) (P j) < perimeter P/3 := by
  have per : perimeter P = 2*√65+2*√10+2 := by
    unfold perimeter
    simp only [next_point]
    norm_num [Fin.sum_univ_succ,P,point_dist]; ring
  have h65u : √65 < 81/10 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h10l : 31/10 < √10 := lt_sqrt_of_sq_lt (by norm_num)
  have h8 : (8:ℝ) < √65 := lt_sqrt_of_sq_lt (by norm_num)
  have hp : √65 < perimeter P/3 := by rw [per]; linarith
  intro i j
  apply lt_of_le_of_lt _ hp
  fin_cases i <;> fin_cases j <;> norm_num [P,point_dist] <;> first | gcongr <;> norm_num | nlinarith

private lemma apex : ∀ i, ‖P i‖ ≤ ‖P 0‖ := by
  intro i
  fin_cases i <;> norm_num [P,point_norm,Real.sqrt_le_iff]

private lemma failure : ¬ (∑ i,dist (P 0) (projOnto (P 0) (P i)) ≤
    (1/(2*sin (π/5)))*∑ i,dist (P 0) (P i)) := by
  have hs : 0 < sin (π/5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsq := Real.sin_sq_add_cos_sq (π/5)
  rw [cos_pi_div_five] at hsq
  have h5 := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have h65 := Real.sq_sqrt (show (0:ℝ)≤65 by norm_num)
  have h5u : √5 < 9/4 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hf : 9/16 < sin (π/5) := (abs_lt_of_sq_lt_sq' (by nlinarith : (9/16:ℝ)^2 < sin (π/5)^2) hs.le).2
  have hbad : 30 > (1/(2*sin (π/5)))*(4*√65) := by
    rw [div_mul_eq_mul_div,gt_iff_lt,div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (65:ℝ)]
  intro hh
  have L : ∑ i,dist (P 0) (projOnto (P 0) (P i)) = 30 := by
    norm_num [Fin.sum_univ_succ,P,point_proj,point_dist]
  have R : ∑ i,dist (P 0) (P i) = 4*√65 := by
    norm_num [Fin.sum_univ_succ,P,point_dist]; ring
  rw [L,R] at hh
  exact hbad.not_ge hh

end OMA.S_mse_4265952
open OMA.S_mse_4265952

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4265952.main) := by
  intro h
  exact failure (h P 0 strict_convex centroid feasible apex)
