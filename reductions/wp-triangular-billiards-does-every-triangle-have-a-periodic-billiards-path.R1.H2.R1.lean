import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1

-- Reduction wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R1 of step wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2
-- Credit: @lettucrisp

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R1

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

private theorem inner_coords (u w : Plane) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem coords_congr {a b c d : ℝ} (h₁ : a = c) (h₂ : b = d) :
    (!₂[a, b] : Plane) = !₂[c, d] := by
  rw [h₁, h₂]

private theorem reflect_coords (a b c d : ℝ) :
    reflectDir (!₂[a, b] : Plane) (!₂[c, d] : Plane) =
      (!₂[2 * (c*a + d*b) / (a*a + b*b) * a - c,
        2 * (c*a + d*b) / (a*a + b*b) * b - d] : Plane) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp only [reflectDir, inner_coords, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul] <;> rfl

private theorem reflect_scale (u w : Plane) (r : ℝ) :
    reflectDir u (r • w) = r • reflectDir u w := by
  simp only [reflectDir, real_inner_smul_left, smul_sub, smul_smul]
  congr 1
  congr 1
  rw [mul_left_comm, mul_div_assoc]

private theorem segment_point {a b c d t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (!₂[(1-t)*a + t*c, (1-t)*b + t*d] : Plane) ∈ openSegment ℝ (!₂[a, b] : Plane) (!₂[c, d] : Plane) := by
  refine ⟨1-t, t, by linarith, ht, by ring, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem reflect_step (a b c u w z : Plane) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (hin : b-a = s • w) (hout : c-b = t • z) (hr : reflectDir u w = z) :
    ∃ r : ℝ, 0 < r ∧ c-b = r • reflectDir u (b-a) := by
  refine ⟨t/s, div_pos ht hs, ?_⟩
  rw [hin, hout, reflect_scale, hr, smul_smul, div_mul_cancel₀ _ hs.ne']

private theorem finite_orbit {k : ℕ} [NeZero k] (hk : 0 < k) (v : Fin 3 → Plane)
    (p : Fin k → Plane) (s : Fin k → Fin 3)
    (hm : ∀ i, p i ∈ openSegment ℝ (sideEnds v (s i)).1 (sideEnds v (s i)).2)
    (hn : ∀ i, s (i + 1) ≠ s i)
    (hr : ∀ i, ∃ t : ℝ, 0 < t ∧
      p (i + 2) - p (i + 1) = t • reflectDir
        ((sideEnds v (s (i + 1))).2 - (sideEnds v (s (i + 1))).1)
        (p (i + 1) - p i)) : HasPeriodicBilliardPath v := by
  let index : ℕ → Fin k := fun i => ⟨i % k, Nat.mod_lt _ hk⟩
  have shift (i j : ℕ) : index (i+j) = index i + index j := by
    apply Fin.ext
    exact Nat.add_mod i j k
  have one : index 1 = 1 := rfl
  have two : index 2 = 2 := rfl
  have period (i : ℕ) : index (i+k) = index i := by
    apply Fin.ext
    simp [index]
  refine ⟨k, p ∘ index, s ∘ index, hk, ?_, fun i => hm _, ?_, ?_⟩
  · intro i
    simp [period]
  · intro i
    simpa only [Function.comp_apply, shift i 1, one] using hn (index i)
  · intro i
    simpa only [Function.comp_apply, shift i 1, shift i 2, one, two] using hr (index i)

private theorem side_zero (x y : ℝ) :
    let v : Fin 3 → Plane := ![!₂[0, 0], !₂[1, 0], !₂[x, y]]
    (sideEnds v 0).2 - (sideEnds v 0).1 = (!₂[x-1, y] : Plane) := by
  dsimp only
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [sideEnds, PiLp.sub_apply]

private theorem side_one (x y : ℝ) :
    let v : Fin 3 → Plane := ![!₂[0, 0], !₂[1, 0], !₂[x, y]]
    (sideEnds v 1).2 - (sideEnds v 1).1 = (!₂[-x, -y] : Plane) := by
  dsimp only
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [sideEnds, PiLp.sub_apply]

private theorem side_two (x y : ℝ) :
    let v : Fin 3 → Plane := ![!₂[0, 0], !₂[1, 0], !₂[x, y]]
    (sideEnds v 2).2 - (sideEnds v 2).1 = (!₂[1, 0] : Plane) := by
  dsimp only
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [sideEnds, PiLp.sub_apply]

private theorem base_reflect (a b : ℝ) :
    reflectDir (!₂[1, 0] : Plane) (!₂[a, b] : Plane) = (!₂[a, -b] : Plane) := by
  rw [reflect_coords]
  apply coords_congr <;> ring

private theorem negate_reflection (u : Plane) (a b c d : ℝ)
    (h : reflectDir u (!₂[a, b] : Plane) = (!₂[c, d] : Plane)) :
    reflectDir u (!₂[-a, -b] : Plane) = (!₂[-c, -d] : Plane) := by
  have neg_point (e f : ℝ) : (!₂[-e, -f] : Plane) = (-1 : ℝ) • (!₂[e, f] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  rw [neg_point a b, reflect_scale, h, neg_point]

private theorem reverse_leg (a b c d e f : ℝ) (hs : a*a + b*b ≠ 0)
    (h : reflectDir (!₂[a, b] : Plane) (!₂[c, d] : Plane) = (!₂[e, f] : Plane)) :
    reflectDir (!₂[a, b] : Plane) (!₂[e, f] : Plane) = (!₂[c, d] : Plane) := by
  have dot :
      (2 * (c*a + d*b) / (a*a + b*b) * a - c) * a +
        (2 * (c*a + d*b) / (a*a + b*b) * b - d) * b = c*a + d*b := by
    calc
      _ = (2 * (c*a + d*b) / (a*a + b*b)) * (a*a + b*b) - (c*a + d*b) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hs]; ring
  rw [← h, reflect_coords, reflect_coords, dot]
  apply coords_congr <;> ring

set_option maxHeartbeats 1000000 in
/-- Start perpendicular to the hypotenuse, cross both legs, and retrace the route. -/
private theorem right_orbit (x y : ℝ) (hx : 0 < x) (hx2 : x ≤ 1/2)
    (hy : 0 < y) (hr : x^2 + y^2 = x) :
    HasPeriodicBilliardPath (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) := by
  have hk : 0 < 1-x := by linarith
  have hy2 : y*y = x*(1-x) := by nlinarith
  let b : ℝ := x/(2*(1-x))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b < 1 := by
    dsimp [b]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  let h : ℝ := (1-b)*y
  have hh : 0 < h := by dsimp [h]; positivity
  let m : ℝ := y/(2*(1-x))
  have hm : 0 < m := by dsimp [m]; positivity
  let P := (!₂[x/2, 0] : Plane)
  let Q := (!₂[x/2, y/2] : Plane)
  let R := (!₂[3*x/2, h] : Plane)
  let S := (!₂[3*x/2, 0] : Plane)
  let U := (!₂[0, 1] : Plane)
  let D := (!₂[2*y, 1-2*x] : Plane)
  let p : Fin 6 → Plane := ![P,Q,R,S,R,Q]
  let s : Fin 6 → Fin 3 := ![2,1,0,2,0,1]
  have hP : P ∈ openSegment ℝ (!₂[0, 0] : Plane) (!₂[1, 0] : Plane) := by
    simpa [P] using segment_point (a := 0) (b := 0) (c := 1) (d := 0)
      (t := x/2) (by positivity) (by linarith)
  have hQ : Q ∈ openSegment ℝ (!₂[x, y] : Plane) (!₂[0, 0] : Plane) := by
    have half : 1 - (2 : ℝ)⁻¹ = 2⁻¹ := by norm_num
    simpa [Q, half, div_eq_mul_inv, mul_comm] using
      segment_point (a := x) (b := y) (c := 0) (d := 0)
        (t := 1/2) (by norm_num) (by norm_num)
  have hR : R ∈ openSegment ℝ (!₂[1, 0] : Plane) (!₂[x, y] : Plane) := by
    have bx : b*(1-x) = x/2 := by dsimp [b]; field_simp [hk.ne']
    have eq : b + (1-b)*x = 3*x/2 := by nlinarith only [bx]
    simpa [R, h, eq] using segment_point (a := 1) (b := 0) (c := x) (d := y)
      (t := 1-b) (by linarith only [hb1]) (by linarith only [hb])
  have hS : S ∈ openSegment ℝ (!₂[0, 0] : Plane) (!₂[1, 0] : Plane) := by
    simpa [S] using segment_point (a := 0) (b := 0) (c := 1) (d := 0)
      (t := 3*x/2) (by positivity) (by linarith)
  have legL : reflectDir (!₂[-x, -y] : Plane) U = D := by
    have len : (-x)*(-x) + (-y)*(-y) = x := by nlinarith
    dsimp only [U, D]
    rw [reflect_coords, len]
    apply coords_congr <;> field_simp [hx.ne'] <;> nlinarith only [hy2]
  have legR : reflectDir (!₂[x-1, y] : Plane) D = (!₂[0, -1] : Plane) := by
    have len : (x-1)*(x-1) + y*y = 1-x := by nlinarith
    have dot : 2*y*(x-1) + (1-2*x)*y = -y := by ring
    dsimp only [D]
    rw [reflect_coords, len, dot]
    apply coords_congr <;> field_simp [hk.ne'] <;> nlinarith only [hy2]
  have legR_back : reflectDir (!₂[x-1, y] : Plane) U = (!₂[- (2*y), -(1-2*x)] : Plane) := by
    have rev := reverse_leg (x-1) y (2*y) (1-2*x) 0 (-1) (by nlinarith) legR
    simpa [U] using negate_reflection (!₂[x-1, y] : Plane) 0 (-1) (2*y) (1-2*x) rev
  have legL_back : reflectDir (!₂[-x, -y] : Plane) (!₂[-(2*y), -(1-2*x)] : Plane) =
      (!₂[0, -1] : Plane) := by
    have rev := reverse_leg (-x) (-y) 0 1 (2*y) (1-2*x) (by nlinarith) legL
    simpa using negate_reflection (!₂[-x, -y] : Plane) (2*y) (1-2*x) 0 1 rev
  have pq : Q-P = (y/2) • U := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [P,Q,U,PiLp.sub_apply,PiLp.smul_apply]
  have qr : R-Q = m • D := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Q,R,m,D,h,b,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] <;>
      field_simp [hk.ne'] <;> nlinarith only [hy2]
  have rs : S-R = h • (!₂[0, -1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [R,S,PiLp.sub_apply,PiLp.smul_apply]
  have sr : R-S = h • U := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [R,S,U,PiLp.sub_apply,PiLp.smul_apply]
  have rq : Q-R = m • (!₂[-(2*y), -(1-2*x)] : Plane) := by
    have eq := congrArg Neg.neg qr
    rw [neg_sub] at eq
    rw [eq]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [D, PiLp.smul_apply, smul_eq_mul]
    ring
  have qp : P-Q = (y/2) • (!₂[0, -1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [P,Q,PiLp.sub_apply,PiLp.smul_apply]
  refine finite_orbit (by decide) (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) p s ?_ (by decide) ?_
  · intro i
    fin_cases i
    · exact hP
    · exact hQ
    · exact hR
    · exact hS
    · exact hR
    · exact hQ
  · intro i
    fin_cases i
    · exact reflect_step P Q R _ U D (y/2) m (by positivity) hm pq qr (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 1).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 1).1) _ = _
      rw [side_one]
      exact legL)
    · exact reflect_step Q R S _ D _ m h hm hh qr rs (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 0).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 0).1) _ = _
      rw [side_zero]
      exact legR)
    · exact reflect_step R S R _ _ _ h h hh hh rs sr (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 2).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 2).1) _ = _
      rw [side_two]
      simpa [U] using base_reflect 0 (-1))
    · exact reflect_step S R Q _ U _ h m hh hm sr rq (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 0).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 0).1) _ = _
      rw [side_zero]
      exact legR_back)
    · exact reflect_step R Q P _ _ _ m (y/2) hm (by positivity) rq qp
        (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 1).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 1).1) _ = _
      rw [side_one]
      exact legL_back)
    · exact reflect_step Q P Q _ _ _ (y/2) (y/2) (by positivity) (by positivity) qp pq
        (by
          change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 2).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane) 2).1) _ = _
          rw [side_two]
          simpa [U] using base_reflect 0 (-1))

/-- The perpendicular projections of the base midpoint onto the equal sides give a four-bounce orbit. -/
private theorem isosceles_orbit (y : ℝ) (hy : 0 < y) :
    HasPeriodicBilliardPath (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) := by
  let t : ℝ := 1/(1+4*y^2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  have tid : t * (1+4*y^2) = 1 := by
    dsimp [t]
    exact div_mul_cancel₀ _ (by positivity)
  let a : ℝ := t*y
  have ha : 0 < a := mul_pos ht hy
  let L := (!₂[t/2, a] : Plane)
  let M := (!₂[1/2, 0] : Plane)
  let R := (!₂[1-t/2, a] : Plane)
  let p : Fin 4 → Plane := ![L,M,R,M]
  let s : Fin 4 → Fin 3 := ![1,2,0,2]
  have hL : L ∈ openSegment ℝ (!₂[1/2, y] : Plane) (!₂[0, 0] : Plane) := by
    convert segment_point (a := 1/2) (b := y) (c := 0) (d := 0)
      (t := 1-t) (by linarith) (by linarith) using 1
    simp [L, a]
    ring
  have hM : M ∈ openSegment ℝ (!₂[0, 0] : Plane) (!₂[1, 0] : Plane) := by
    simpa [M] using segment_point (a := 0) (b := 0) (c := 1) (d := 0)
      (t := 1/2) (by norm_num) (by norm_num)
  have hR : R ∈ openSegment ℝ (!₂[1, 0] : Plane) (!₂[1/2, y] : Plane) := by
    convert segment_point (a := 1) (b := 0) (c := 1/2) (d := y)
      (t := t) ht ht1 using 1
    simp [R, a]
    ring
  have lm : M-L = a • (!₂[2*y, -1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [L,M,a,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    nlinarith [tid]
  have mr : R-M = a • (!₂[2*y, 1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [R,M,a,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    nlinarith [tid]
  have rm : M-R = a • (!₂[-(2*y), -1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [R,M,a,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    nlinarith [tid]
  have ml : L-M = a • (!₂[-(2*y), 1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [L,M,a,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    nlinarith [tid]
  have left_normal :
      reflectDir (!₂[-(1/2), -y] : Plane) (!₂[-(2*y), 1] : Plane) = (!₂[2*y, -1] : Plane) := by
    rw [reflect_coords, show -(2*y)*(-(1/2)) + 1*(-y) = 0 by ring]
    simp
  have right_normal :
      reflectDir (!₂[1/2-1, y] : Plane) (!₂[2*y, 1] : Plane) = (!₂[-(2*y), -1] : Plane) := by
    rw [reflect_coords, show 2*y*(1/2-1) + 1*y = 0 by ring]
    simp
  refine finite_orbit (by decide) (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) p s ?_ (by decide) ?_
  · intro i
    fin_cases i
    · exact hL
    · exact hM
    · exact hR
    · exact hM
  · intro i
    fin_cases i
    · exact reflect_step L M R _ _ _ a a ha ha lm mr (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) 2).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) 2).1) _ = _
      rw [side_two]
      simpa using base_reflect (2*y) (-1))
    · exact reflect_step M R M _ _ _ a a ha ha mr rm (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) 0).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) 0).1) _ = _
      rw [side_zero]
      exact right_normal)
    · exact reflect_step R M L _ _ _ a a ha ha rm ml (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) 2).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) 2).1) _ = _
      rw [side_two]
      simpa using base_reflect (-(2*y)) (-1))
    · exact reflect_step M L M _ _ _ a a ha ha ml lm (by
      change reflectDir ((sideEnds (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) 1).2 - (sideEnds (![!₂[0, 0], !₂[1, 0], !₂[1/2, y]] : Fin 3 → Plane) 1).1) _ = _
      rw [side_one]
      exact left_normal)

/-- Strictly obtuse scalene triangles with apex angle at most 100 degrees. -/
def H1 : Prop := ∀ x y : ℝ, 0 < x → x < 1/2 → 0 < y → x^2 + y^2 < x →
    EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane) ≤ 5*Real.pi/9 →
    HasPeriodicBilliardPath (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane)

/-- Strictly obtuse scalene triangles with apex angle greater than 100 degrees. -/
def H2 : Prop := ∀ x y : ℝ, 0 < x → x < 1/2 → 0 < y → x^2 + y^2 < x →
    5*Real.pi/9 < EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane) →
    HasPeriodicBilliardPath (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane)

theorem main : H1 → H2 →
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1.H2 := by
  intro h₁ h₂ x y hx hx2 hy hxy
  change HasPeriodicBilliardPath (![!₂[0, 0], !₂[1, 0], !₂[x, y]] : Fin 3 → Plane)
  rcases eq_or_lt_of_le hx2 with rfl | hs
  · exact isosceles_orbit y hy
  rcases eq_or_lt_of_le hxy with hr | ho
  · exact right_orbit x y hx hx2 hy hr
  rcases le_or_gt (EuclideanGeometry.angle (!₂[0, 0] : Plane) (!₂[x, y] : Plane) (!₂[1, 0] : Plane))
      (5*Real.pi/9) with ha | ha
  · exact h₁ x y hx hs hy ho ha
  · exact h₂ x y hx hs hy ho ha

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R1
