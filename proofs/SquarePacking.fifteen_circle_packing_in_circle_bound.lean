import FormalConjectures.Wikipedia.SquarePacking

/-!
An explicit fifteen-disk packing, using a central regular pentagon of side two
and ten outer centers in five pairs. Put t = sqrt(5) and a = sqrt(1 + 2/t).
The central pentagon has vertices (1,a), (-1,a), (-(t+1)/2,a*(t-3)/2),
(0,a*(1-t)), and ((t+1)/2,a*(t-3)/2). Each outer pair is obtained by moving
both endpoints of an edge outward by two units along its unit normal.

All coordinates are polynomial in t and a with rational coefficients.
The identities t^2 = 5 and a^2 = 1 + 2*t/5 reduce the distance checks to
polynomial inequalities. The resulting centers have norm at most
sqrt(6 + 2/t + 4*a), so translating the open unit disk gives the target.

Construction: Graham, Lubachevsky, Nurmela, and Ostergard,
Dense packings of congruent circles in a circle (1998), Figure 2.
Credit: @rleshner.
-/

namespace OMA.Packing15
open SquarePacking

noncomputable def cx (t a : ℝ) : Fin 15 → ℝ :=
  ![1, -1, -(t+1)/2, 0, (t+1)/2,
    1, a*(t-5)/2-1, a*(5-3*t)/2-(t+1)/2,
    a*(3*t-5)/2, a*(5-t)/2+(t+1)/2,
    -1, a*(t-5)/2-(t+1)/2, a*(5-3*t)/2,
    a*(3*t-5)/2+(t+1)/2, a*(5-t)/2+1]

noncomputable def cy (t a : ℝ) : Fin 15 → ℝ :=
  ![a, a, a*(t-3)/2, a*(1-t), a*(t-3)/2,
    a+2, a+(t-1)/2, a*(t-3)/2-(t+1)/2,
    a*(1-t)-(t+1)/2, a*(t-3)/2+(t-1)/2,
    a+2, a*(t-3)/2+(t-1)/2, a*(1-t)-(t+1)/2,
    a*(t-3)/2-(t+1)/2, a+(t-1)/2]

set_option maxHeartbeats 10000000 in
lemma center_bounds (t a : ℝ) (ht : t^2 = 5) (ha : a^2 = 1+2*t/5)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3) (ha0 : 0 ≤ a) :
    (∀ i j : Fin 15, i ≠ j → 4 ≤ (cx t a i-cx t a j)^2+(cy t a i-cy t a j)^2) ∧
      ∀ i : Fin 15, (cx t a i)^2+(cy t a i)^2 ≤ 6+2*t/5+4*a := by
  have hat : a*t ≤ 3*a := by nlinarith
  constructor
  all_goals
    first
    | intro i j hij
      fin_cases i <;> fin_cases j <;> try { norm_num at hij }
    | intro i
      fin_cases i
  all_goals norm_num [cx, cy]
  all_goals ring_nf
  all_goals try simp only [ht, ha]
  all_goals ring_nf
  all_goals try simp only [ht]
  all_goals nlinarith only [ht0, ht3, ha0, hat]

lemma mc (p : EuclideanSpace ℝ (Fin 2)) (r : NNReal) : p ∈ SquarePacking.Circle r ↔ ‖p‖ < r := by
  simp [SquarePacking.Circle, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [← Real.sqrt_lt_sqrt_iff (by positivity), Real.sqrt_sq r.coe_nonneg]

lemma L (t a r : NNReal) (ht : t^2 = 5) (ha : a^2 = 1+2/t) (hr : r^2 = 6+2/t+4*a) :
    Nonempty (Packing 15 UnitCircle (SquarePacking.Circle (1+r))) := by
  have ht' : (t:ℝ)^2 = 5 := by exact_mod_cast ht
  have h5 : (2:ℝ)/t = 2*t/5 := by grind
  have ha' : (a:ℝ)^2 = 1+2*t/5 := by linarith
  obtain ⟨s, b⟩ := center_bounds t a ht' ha' t.2 (by nlinarith [t.2]) a.2
  let c (i : Fin 15) : EuclideanSpace ℝ (Fin 2) := !₂[cx t a i, cy t a i]
  refine ⟨⟨fun i => IsometryEquiv.addRight (c i), ?_, ?_⟩⟩
  · intro i j hij
    have hu : UnitCircle = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      ext x
      simpa only [UnitCircle, Metric.mem_ball, dist_zero_right, NNReal.coe_one] using mc x 1
    rw [hu, IsometryEquiv.image_ball, IsometryEquiv.image_ball]
    apply Metric.ball_disjoint_ball
    simp only [IsometryEquiv.addRight_apply, zero_add, dist_eq_norm]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    apply Real.le_sqrt_of_sq_le
    convert s i j hij using 1 <;> norm_num [c, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  · rintro i y ⟨p, hp, rfl⟩
    refine (mc _ _).2 ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ((mc _ 1).1 hp) ?_))
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    simp [c, Fin.sum_univ_two]
    nlinarith [b i]

end OMA.Packing15

open OMA.Packing15

theorem OMA.solution : type_of% @SquarePacking.fifteen_circle_packing_in_circle_bound :=
  L _ _ _ (NNReal.sq_sqrt _) (NNReal.sq_sqrt _) (NNReal.sq_sqrt _)
