import OMAStatements.S_mo_518504_convex_bound

open OMA.S_mo_518504_convex_bound

namespace OMA.TangentialPartition

open scoped Affine

/-- Twice the signed area of the triangle `p q x`. -/
def cr (p q x : Plane) : ℝ := (q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0)

lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

lemma comb3_mem {K : Set Plane} (hK : Convex ℝ K) {A B C x : Plane} (hA : A ∈ K) (hB : B ∈ K)
    (hC : C ∈ K) {α β γ : ℝ} (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : 0 ≤ γ) (hs : α + β + γ = 1)
    (hx0 : x 0 = α * A 0 + β * B 0 + γ * C 0) (hx1 : x 1 = α * A 1 + β * B 1 + γ * C 1) :
    x ∈ K := by
  have h := hK.sum_mem (t := Finset.univ) (w := ![α, β, γ]) (z := ![A, B, C])
    (by intro i _; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_three] using hs)
    (by intro i _; fin_cases i <;> simpa)
  have e : x = ∑ i, (![α, β, γ] i) • (![A, B, C] i) := by
    apply plane_ext
    · simp [Fin.sum_univ_three, hx0]
    · simp [Fin.sum_univ_three, hx1]
  rw [e]; exact h

lemma tri_mem {K : Set Plane} (hK : Convex ℝ K) {A B C x : Plane} (hA : A ∈ K) (hB : B ∈ K)
    (hC : C ∈ K) (hD : 0 < cr A B C) (h1 : 0 ≤ cr A B x) (h2 : 0 ≤ cr B C x)
    (h3 : 0 ≤ cr C A x) : x ∈ K := by
  refine comb3_mem hK hA hB hC (α := cr B C x / cr A B C) (β := cr C A x / cr A B C)
    (γ := cr A B x / cr A B C) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_
  · field_simp; simp only [cr]; ring
  · field_simp; simp only [cr]; ring
  · field_simp; simp only [cr]; ring

lemma quad_mem {K : Set Plane} (hK : Convex ℝ K) {A B C D x : Plane} (hA : A ∈ K) (hB : B ∈ K)
    (hC : C ∈ K) (hD : D ∈ K) (h1 : 0 < cr A B C) (h2 : 0 < cr C D A)
    (hab : 0 ≤ cr A B x) (hbc : 0 ≤ cr B C x) (hcd : 0 ≤ cr C D x) (hda : 0 ≤ cr D A x) :
    x ∈ K := by
  rcases le_total 0 (cr C A x) with h | h
  · exact tri_mem hK hA hB hC h1 hab hbc h
  · refine tri_mem hK hC hD hA h2 hcd hda ?_
    simp only [cr] at *; linarith

lemma convex_half (p q : Plane) : Convex ℝ {x | 0 ≤ cr p q x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have h1 := mul_nonneg ha hx
  have h2 := mul_nonneg hb hy
  have : a = 1 - b := by linarith
  subst this
  linarith

lemma convex_half' (p q : Plane) : Convex ℝ {x | cr p q x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have h1 := mul_nonneg ha (neg_nonneg.2 hx)
  have h2 := mul_nonneg hb (neg_nonneg.2 hy)
  have : a = 1 - b := by linarith
  subst this
  linarith

lemma ne_of_cr {p q x : Plane} (h : cr p q x ≠ 0) : p ≠ q := by
  rintro rfl; apply h; simp [cr]

lemma sq_pos_of_ne {p q : Plane} (h : p ≠ q) : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  by_contra hc
  have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  have h1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  exact h (plane_ext (by linarith) (by linarith))

lemma interior_half {p q : Plane} (hpq : p ≠ q) {T : Set Plane} (hT : T ⊆ {x | 0 ≤ cr p q x})
    {x : Plane} (hx : x ∈ interior T) : 0 < cr p q x := by
  have hL := sq_pos_of_ne hpq
  let n : Plane := !₂[q 1 - p 1, -(q 0 - p 0)]
  have hc : Filter.Tendsto (fun ε : ℝ => x + ε • n) (nhds 0) (nhds x) := by
    have : Continuous (fun ε : ℝ => x + ε • n) := by fun_prop
    simpa using this.tendsto 0
  have hev := hc.eventually (mem_interior_iff_mem_nhds.1 hx)
  have hev' : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + ε • n ∈ T :=
    hev.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hpos⟩ := (hev'.and self_mem_nhdsWithin).exists
  have h := hT hε
  have hpos : 0 < ε := hpos
  have hn0 : n 0 = q 1 - p 1 := by simp [n]
  have hn1 : n 1 = -(q 0 - p 0) := by simp [n]
  simp only [Set.mem_ofPred_eq, cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn0, hn1] at h ⊢
  have := mul_pos hpos hL
  nlinarith

lemma disjoint_interior {p q : Plane} (hpq : p ≠ q) {S T : Set Plane}
    (hS : S ⊆ {x | 0 ≤ cr p q x}) (hT : T ⊆ {x | cr p q x ≤ 0}) :
    Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have a := interior_half hpq hS h1
  have b := interior_half (p := q) (q := p) hpq.symm (T := T) (by
    intro y hy
    have := hT hy
    simp only [Set.mem_ofPred_eq, cr] at *; linarith) h2
  simp only [cr] at *; linarith

lemma segment_frontier {P Q : Plane} (hPQ : P ≠ Q) {T : Set Plane} (hT : T ⊆ {x | 0 ≤ cr P Q x})
    (hc : Convex ℝ T) (hP : P ∈ T) (hQ : Q ∈ T) : segment ℝ P Q ⊆ frontier T := by
  intro x hx
  refine ⟨subset_closure (hc.segment_subset hP hQ hx), fun hi => ?_⟩
  have := interior_half hPQ hT hi
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have : a = 1 - b := by linarith
  subst this
  simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  linarith

lemma convexIndependent_quad {A B C D : Plane} (h1 : 0 < cr A B C) (h2 : 0 < cr B C D)
    (h3 : 0 < cr C D A) (h4 : 0 < cr D A B) : ConvexIndependent ℝ ![A, B, C, D] := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  have key : ∀ (i : Fin 4) (s : Set (Fin 4)) (p q : Plane),
      0 < cr p q (![A, B, C, D] i) → (∀ j, j ≠ i → cr p q (![A, B, C, D] j) ≤ 0) →
      ![A, B, C, D] i ∉ convexHull ℝ (![A, B, C, D] '' (s \ {i})) := by
    intro i s p q hi hj hmem
    have : ![A, B, C, D] i ∈ {x | cr p q x ≤ 0} := by
      refine convexHull_min ?_ (convex_half' p q) hmem
      rintro _ ⟨j, hjs, rfl⟩
      exact hj j hjs.2
    simp only [Set.mem_ofPred_eq] at this
    linarith
  intro i s
  fin_cases i
  · refine key 0 s B D ?_ ?_
    · simp [cr] at *; linarith
    · intro j hj; fin_cases j <;> simp [cr] at * <;> linarith
  · refine key 1 s C A ?_ ?_
    · simp [cr] at *; linarith
    · intro j hj; fin_cases j <;> simp [cr] at * <;> linarith
  · refine key 2 s D B ?_ ?_
    · simp [cr] at *; linarith
    · intro j hj; fin_cases j <;> simp [cr] at * <;> linarith
  · refine key 3 s A C ?_ ?_
    · simp [cr] at *; linarith
    · intro j hj; fin_cases j <;> simp [cr] at * <;> linarith

/-- Reflection of a tangent direction at a corner. -/
lemma corner {u v u' v' r w0 w1 : ℝ} (h : u ^ 2 + v ^ 2 = 1) (h' : u' ^ 2 + v' ^ 2 = 1)
    (hK : 0 < u * v' - v * u') (hr : 0 < r) (hw : w0 * (u + u') + w1 * (v + v') = 0)
    (hc : u * w1 - v * w0 = r) :
    u' * w1 - v' * w0 = r ∧ 0 < w0 * u' + w1 * v' := by
  have hd : (u * u' + v * v') ^ 2 + (u * v' - v * u') ^ 2 = 1 := by
    have : (u * u' + v * v') ^ 2 + (u * v' - v * u') ^ 2
      = (u ^ 2 + v ^ 2) * (u' ^ 2 + v' ^ 2) := by ring
    rw [this, h, h']; norm_num
  have hd1 : 0 < 1 + (u * u' + v * v') := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = w0 * u' + w1 * v' := ⟨_, rfl⟩
  have e0 : w0 = -t * u - r * v := by
    rw [ht, ← hc]; linear_combination (-w0) * h + u * hw
  have e1 : w1 = -t * v + r * u := by
    rw [ht, ← hc]; linear_combination (-w1) * h + v * hw
  have e2 : t * (1 + (u * u' + v * v')) = r * (u * v' - v * u') := by
    linear_combination ht + u' * e0 + v' * e1
  have tpos : 0 < t := by
    have := mul_pos hr hK
    rw [← e2] at this
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hd1.le
    linarith
  refine ⟨?_, ht ▸ tpos⟩
  have : (1 + (u * u' + v * v')) * (u' * w1 - v' * w0 - r) = 0 := by
    rw [e0, e1]
    linear_combination (u * v' - v * u') * e2 + r * hd
  rcases mul_eq_zero.1 this with h0 | h0 <;> linarith

lemma one_add_dot_pos {u v u' v' : ℝ} (h : u ^ 2 + v ^ 2 = 1) (h' : u' ^ 2 + v' ^ 2 = 1)
    (hK : 0 < u * v' - v * u') : 0 < 1 + (u * u' + v * v') := by
  have hd : (u * u' + v * v') ^ 2 + (u * v' - v * u') ^ 2 = 1 := by
    have : (u * u' + v * v') ^ 2 + (u * v' - v * u') ^ 2
      = (u ^ 2 + v ^ 2) * (u' ^ 2 + v' ^ 2) := by ring
    rw [this, h, h']; norm_num
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Converse Pitot theorem in coordinates: `e i = (u i, v i)` are the unit side directions. -/
lemma pitot_real {l1 l2 l3 l4 u1 v1 u2 v2 u3 v3 u4 v4 : ℝ}
    (h1 : u1 ^ 2 + v1 ^ 2 = 1) (h2 : u2 ^ 2 + v2 ^ 2 = 1) (h3 : u3 ^ 2 + v3 ^ 2 = 1)
    (h4 : u4 ^ 2 + v4 ^ 2 = 1) (p1 : 0 < l1) (p3 : 0 < l3)
    (cu : l1 * u1 + l2 * u2 + l3 * u3 + l4 * u4 = 0)
    (cv : l1 * v1 + l2 * v2 + l3 * v3 + l4 * v4 = 0)
    (k12 : 0 < u1 * v2 - v1 * u2) (k23 : 0 < u2 * v3 - v2 * u3)
    (k34 : 0 < u3 * v4 - v3 * u4) (k41 : 0 < u4 * v1 - v4 * u1)
    (hp : l1 + l3 = l2 + l4) :
    ∃ x y r t1 t2 t3 t4 : ℝ, 0 < r ∧ (0 ≤ t1 ∧ t1 ≤ l1) ∧ (0 ≤ t2 ∧ t2 ≤ l2) ∧
      (0 ≤ t3 ∧ t3 ≤ l3) ∧ (0 ≤ t4 ∧ t4 ≤ l4) ∧
      (x = t1 * u1 - r * v1 ∧ y = t1 * v1 + r * u1) ∧
      (x - l1 * u1 = t2 * u2 - r * v2 ∧ y - l1 * v1 = t2 * v2 + r * u2) ∧
      (x - l1 * u1 - l2 * u2 = t3 * u3 - r * v3 ∧ y - l1 * v1 - l2 * v2 = t3 * v3 + r * u3) ∧
      (x + l4 * u4 = t4 * u4 - r * v4 ∧ y + l4 * v4 = t4 * v4 + r * u4) := by
  have q12 := one_add_dot_pos h1 h2 k12
  have q41 := one_add_dot_pos h4 h1 k41
  obtain ⟨α, hα, eα⟩ : ∃ α, 0 < α ∧ α * (1 + (u4 * u1 + v4 * v1)) = u4 * v1 - v4 * u1 :=
    ⟨_, div_pos k41 q41, div_mul_cancel₀ _ q41.ne'⟩
  obtain ⟨β, hβ, eβ⟩ : ∃ β, 0 < β ∧ β * (1 + (u1 * u2 + v1 * v2)) = u1 * v2 - v1 * u2 :=
    ⟨_, div_pos k12 q12, div_mul_cancel₀ _ q12.ne'⟩
  obtain ⟨r, hr, er⟩ : ∃ r, 0 < r ∧ r * (α + β) = l1 :=
    ⟨l1 / (α + β), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨x, hx⟩ : ∃ x, x = r * α * u1 - r * v1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r * α * v1 + r * u1 := ⟨_, rfl⟩
  -- corner between sides 4 and 1
  have a1 : u1 * y - v1 * x = r := by rw [hx, hy]; linear_combination r * h1
  have aA : x * (u4 + u1) + y * (v4 + v1) = 0 := by
    rw [hx, hy]; linear_combination r * eα + r * α * h1
  obtain ⟨a4, a4'⟩ := corner (u := -u1) (v := v1) (u' := -u4) (v' := v4) (r := r) (w0 := x)
    (w1 := -y) (by linarith only [h1]) (by linarith only [h4]) (by linarith only [k41]) hr
    (by linarith only [aA]) (by linarith only [a1])
  -- corner between sides 1 and 2
  obtain ⟨b2, b2'⟩ := corner (u := u1) (v := v1) (u' := u2) (v' := v2) (r := r)
    (w0 := x - l1 * u1) (w1 := y - l1 * v1) h1 h2 k12 hr
    (by rw [hx, hy, ← er]; linear_combination (-r) * eβ - r * β * h1) (by linear_combination a1)
  have aB : (x - l1 * u1) * (u1 + u2) + (y - l1 * v1) * (v1 + v2) = 0 := by
    rw [hx, hy, ← er]; linear_combination (-r) * eβ - r * β * h1
  -- the third corner condition, from equality of distances
  have aC : (x - l1 * u1 - l2 * u2) * (u2 + u3) + (y - l1 * v1 - l2 * v2) * (v2 + v3) = 0 := by
    have s1 : (x + l4 * u4) ^ 2 + (y + l4 * v4) ^ 2 = (x - l4 * u1) ^ 2 + (y - l4 * v1) ^ 2 := by
      linear_combination 2 * l4 * aA + l4 ^ 2 * h4 - l4 ^ 2 * h1
    have s2 : (x - l4 * u1) ^ 2 + (y - l4 * v1) ^ 2
        = (x - l1 * u1 - (l1 - l4) * u2) ^ 2 + (y - l1 * v1 - (l1 - l4) * v2) ^ 2 := by
      linear_combination 2 * (l1 - l4) * aB + (l1 - l4) ^ 2 * h1 - (l1 - l4) ^ 2 * h2
    have e : l1 - l4 = l2 - l3 := by linarith only [hp]
    rw [e] at s2
    have eu : x + l4 * u4 = x - l1 * u1 - l2 * u2 - l3 * u3 := by linarith only [cu]
    have ev : y + l4 * v4 = y - l1 * v1 - l2 * v2 - l3 * v3 := by linarith only [cv]
    rw [eu, ev, s2] at s1
    have : 2 * l3 * ((x - l1 * u1 - l2 * u2) * (u2 + u3)
        + (y - l1 * v1 - l2 * v2) * (v2 + v3)) = 0 := by
      linear_combination (-1) * s1 + l3 ^ 2 * h3 - l3 ^ 2 * h2
    rcases mul_eq_zero.1 this with h | h
    · linarith only [h, p3]
    · exact h
  obtain ⟨c3, c3'⟩ := corner (u := u2) (v := v2) (u' := u3) (v' := v3) (r := r)
    (w0 := x - l1 * u1 - l2 * u2) (w1 := y - l1 * v1 - l2 * v2) h2 h3 k23 hr aC
    (by linear_combination b2)
  have eu : x + l4 * u4 = x - l1 * u1 - l2 * u2 - l3 * u3 := by linarith only [cu]
  have ev : y + l4 * v4 = y - l1 * v1 - l2 * v2 - l3 * v3 := by linarith only [cv]
  have aD : (x + l4 * u4) * (u3 + u4) + (y + l4 * v4) * (v3 + v4) = 0 := by
    have z3 : (x + l4 * u4) * u3 + (y + l4 * v4) * v3
      = (x - l1 * u1 - l2 * u2) * u3 + (y - l1 * v1 - l2 * v2) * v3 - l3 := by
      rw [eu, ev]; linear_combination (-l3) * h3
    linear_combination z3 + aC - aB + aA + l4 * h4 + l2 * h2 - l1 * h1 - hp
  obtain ⟨d4, d4'⟩ := corner (u := u3) (v := v3) (u' := u4) (v' := v4) (r := r)
    (w0 := x + l4 * u4) (w1 := y + l4 * v4) h3 h4 k34 hr aD
    (by rw [eu, ev]; linear_combination c3)
  refine ⟨x, y, r, x * u1 + y * v1, (x - l1 * u1) * u2 + (y - l1 * v1) * v2,
    (x - l1 * u1 - l2 * u2) * u3 + (y - l1 * v1 - l2 * v2) * v3,
    (x + l4 * u4) * u4 + (y + l4 * v4) * v4, hr, ⟨by linarith only [a4', aA], ?_⟩, ⟨b2'.le, ?_⟩,
    ⟨c3'.le, ?_⟩, ⟨d4'.le, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : l1 - (x * u1 + y * v1) = (x - l1 * u1) * u2 + (y - l1 * v1) * v2 := by
      linear_combination (-l1) * h1 - aB
    linarith only [this, b2']
  · have : l2 - ((x - l1 * u1) * u2 + (y - l1 * v1) * v2)
      = (x - l1 * u1 - l2 * u2) * u3 + (y - l1 * v1 - l2 * v2) * v3 := by
      linear_combination (-l2) * h2 - aC
    linarith only [this, c3']
  · have : l3 - ((x - l1 * u1 - l2 * u2) * u3 + (y - l1 * v1 - l2 * v2) * v3)
      = (x + l4 * u4) * u4 + (y + l4 * v4) * v4 := by
      rw [eu, ev] at aD ⊢
      linear_combination (-l3) * h3 - aD
    linarith only [this, d4']
  · have : l4 - ((x + l4 * u4) * u4 + (y + l4 * v4) * v4) = -(x * u4 + y * v4) := by
      linear_combination (-l4) * h4
    linarith only [this, a4']
  · linear_combination (-x) * h1 - v1 * a1
  · linear_combination (-y) * h1 + u1 * a1
  · linear_combination (-(x - l1 * u1)) * h2 - v2 * b2
  · linear_combination (-(y - l1 * v1)) * h2 + u2 * b2
  · linear_combination (-(x - l1 * u1 - l2 * u2)) * h3 - v3 * c3
  · linear_combination (-(y - l1 * v1 - l2 * v2)) * h3 + u3 * c3
  · linear_combination (-(x + l4 * u4)) * h4 - v4 * d4
  · linear_combination (-(y + l4 * v4)) * h4 + u4 * d4

lemma dist_sq_eq (P Q : Plane) : dist P Q ^ 2 = (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

lemma side_frame {P Q : Plane} (h : P ≠ Q) : ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧
    Q 0 - P 0 = dist P Q * u ∧ Q 1 - P 1 = dist P Q * v := by
  have hd : 0 < dist P Q := dist_pos.2 h
  refine ⟨(Q 0 - P 0) / dist P Q, (Q 1 - P 1) / dist P Q, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← dist_sq_eq]
    exact div_self (by positivity)
  · field_simp
  · field_simp

lemma side_tangent {P Q O : Plane} {l u v r t : ℝ} (hl : 0 < l) (h : u ^ 2 + v ^ 2 = 1)
    (hr : 0 < r) (e0 : Q 0 - P 0 = l * u) (e1 : Q 1 - P 1 = l * v) (ht : 0 ≤ t ∧ t ≤ l)
    (o0 : O 0 - P 0 = t * u - r * v) (o1 : O 1 - P 1 = t * v + r * u) :
    (∃ p ∈ segment ℝ P Q, (⟨O, r⟩ : EuclideanGeometry.Sphere Plane).IsTangentAt p line[ℝ, P, Q]) ∧
      Metric.closedBall O r ⊆ {x | 0 ≤ cr P Q x} := by
  constructor
  · obtain ⟨p, hp⟩ : ∃ p : Plane, p = (1 - t / l) • P + (t / l) • Q := ⟨_, rfl⟩
    have hs : t / l * l = t := div_mul_cancel₀ _ hl.ne'
    have p0 : p 0 = P 0 + t * u := by
      rw [hp]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (t / l) * e0 + u * hs
    have p1 : p 1 = P 1 + t * v := by
      rw [hp]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (t / l) * e1 + v * hs
    have a : O 0 = P 0 + t * u - r * v := by linarith
    have b : O 1 = P 1 + t * v + r * u := by linarith
    have a' : Q 0 = P 0 + l * u := by linarith
    have b' : Q 1 = P 1 + l * v := by linarith
    refine ⟨p, ⟨1 - t / l, t / l, ?_, div_nonneg ht.1 hl.le, by ring, hp.symm⟩, ?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one hl]; exact ht.2
    · rw [EuclideanGeometry.mem_sphere]
      have : dist p O ^ 2 = r ^ 2 := by
        rw [dist_sq_eq, p0, p1, a, b]; linear_combination r ^ 2 * h
      exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 this
    · have : p = AffineMap.lineMap P Q (t / l) := by
        rw [hp, AffineMap.lineMap_apply_module]
      rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · refine affineSpan_pair_le_of_mem_of_mem ?_ ?_
      · rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left]
        simp only [vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, p0, p1, a, b]
        simp
        ring
      · rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left]
        simp only [vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, p0, p1, a, b,
          a', b']
        simp
        ring
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    have hx2 : (O 0 - x 0) ^ 2 + (O 1 - x 1) ^ 2 ≤ r ^ 2 := by
      rw [← dist_sq_eq]; exact pow_le_pow_left₀ dist_nonneg hx 2
    simp only [Set.mem_ofPred_eq, cr]
    rw [e0, e1]
    have key : (u * (x 1 - O 1) - v * (x 0 - O 0)) ^ 2 ≤ r ^ 2 := by
      have : (u * (x 1 - O 1) - v * (x 0 - O 0)) ^ 2 + (u * (x 0 - O 0) + v * (x 1 - O 1)) ^ 2
        = (O 0 - x 0) ^ 2 + (O 1 - x 1) ^ 2 := by
        linear_combination ((O 0 - x 0) ^ 2 + (O 1 - x 1) ^ 2) * h
      nlinarith [sq_nonneg (u * (x 0 - O 0) + v * (x 1 - O 1))]
    have := (abs_le_of_sq_le_sq' key hr.le).1
    have e : l * u * (x 1 - P 1) - l * v * (x 0 - P 0)
      = l * (r + (u * (x 1 - O 1) - v * (x 0 - O 0))) := by
      linear_combination l * u * o1 - l * v * o0 + l * r * h
    rw [e]
    exact mul_nonneg hl.le (by linarith)

lemma hull_quad_subset {A B C D p q : Plane} (hA : 0 ≤ cr p q A) (hB : 0 ≤ cr p q B)
    (hC : 0 ≤ cr p q C) (hD : 0 ≤ cr p q D) :
    convexHull ℝ {A, B, C, D} ⊆ {x | 0 ≤ cr p q x} := by
  refine convexHull_min ?_ (convex_half p q)
  rintro x (rfl | rfl | rfl | rfl) <;> assumption

lemma cr_self (p q : Plane) : cr p q p = 0 := by simp [cr]
lemma cr_self' (p q : Plane) : cr p q q = 0 := by simp only [cr]; ring

/-- Converse Pitot theorem: a strictly convex quadrilateral whose opposite sides have equal sums
is tangential. -/
lemma pitot {A B C D : Plane} (h1 : 0 < cr A B C) (h2 : 0 < cr B C D)
    (h3 : 0 < cr C D A) (h4 : 0 < cr D A B)
    (hp : dist A B + dist C D = dist B C + dist D A) :
    IsTangentialQuadrilateral (convexHull ℝ {A, B, C, D}) := by
  have nAB := ne_of_cr h1.ne'
  have nBC := ne_of_cr h2.ne'
  have nCD := ne_of_cr h3.ne'
  have nDA := ne_of_cr h4.ne'
  have hr : Set.range ![A, B, C, D] = {A, B, C, D} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have mA : A ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have mB : B ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have mC : C ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have mD : D ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have hc : Convex ℝ (convexHull ℝ {A, B, C, D}) := convex_convexHull ℝ _
  have cABD : 0 < cr A B D := by simp only [cr] at h4 ⊢; linarith only [h4]
  have cBCA : 0 < cr B C A := by simp only [cr] at h1 ⊢; linarith only [h1]
  have cCDB : 0 < cr C D B := by simp only [cr] at h2 ⊢; linarith only [h2]
  have cDAC : 0 < cr D A C := by simp only [cr] at h3 ⊢; linarith only [h3]
  have f1 : convexHull ℝ {A, B, C, D} ⊆ {x | 0 ≤ cr A B x} :=
    hull_quad_subset (cr_self _ _).ge (cr_self' _ _).ge h1.le cABD.le
  have f2 : convexHull ℝ {A, B, C, D} ⊆ {x | 0 ≤ cr B C x} :=
    hull_quad_subset cBCA.le (cr_self _ _).ge (cr_self' _ _).ge h2.le
  have f3 : convexHull ℝ {A, B, C, D} ⊆ {x | 0 ≤ cr C D x} :=
    hull_quad_subset h3.le cCDB.le (cr_self _ _).ge (cr_self' _ _).ge
  have f4 : convexHull ℝ {A, B, C, D} ⊆ {x | 0 ≤ cr D A x} :=
    hull_quad_subset (cr_self' _ _).ge h4.le cDAC.le (cr_self _ _).ge
  obtain ⟨u1, v1, n1, a1, b1⟩ := side_frame nAB
  obtain ⟨u2, v2, n2, a2, b2⟩ := side_frame nBC
  obtain ⟨u3, v3, n3, a3, b3⟩ := side_frame nCD
  obtain ⟨u4, v4, n4, a4, b4⟩ := side_frame nDA
  have l1 := dist_pos.2 nAB
  have l2 := dist_pos.2 nBC
  have l3 := dist_pos.2 nCD
  have l4 := dist_pos.2 nDA
  have kk : ∀ {P Q R : Plane} {l l' u v u' v' : ℝ}, 0 < l → 0 < l' → Q 0 - P 0 = l * u →
      Q 1 - P 1 = l * v → R 0 - Q 0 = l' * u' → R 1 - Q 1 = l' * v' → 0 < cr P Q R →
      0 < u * v' - v * u' := by
    intro P Q R l l' u v u' v' hl hl' e0 e1 e0' e1' h
    have : cr P Q R = (l * l') * (u * v' - v * u') := by
      have a : R 0 - P 0 = l * u + l' * u' := by linarith
      have b : R 1 - P 1 = l * v + l' * v' := by linarith
      simp only [cr]; rw [a, b, e0, e1]; ring
    rw [this] at h
    exact (mul_pos_iff_of_pos_left (mul_pos hl hl')).1 h
  obtain ⟨x, y, r, t1, t2, t3, t4, hr0, ht1, ht2, ht3, ht4, ⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩,
    ⟨x4, y4⟩⟩ := pitot_real n1 n2 n3 n4 l1 l3 (l2 := dist B C) (l4 := dist D A)
      (by linarith only [a1, a2, a3, a4]) (by linarith only [b1, b2, b3, b4]) (kk l1 l2 a1 b1 a2 b2 h1) (kk l2 l3 a2 b2 a3 b3 h2)
      (kk l3 l4 a3 b3 a4 b4 h3) (kk l4 l1 a4 b4 a1 b1 h4) hp
  obtain ⟨O, hO0, hO1⟩ : ∃ O : Plane, O 0 = A 0 + x ∧ O 1 = A 1 + y :=
    ⟨!₂[A 0 + x, A 1 + y], by simp, by simp⟩
  obtain ⟨T1, S1⟩ := side_tangent (O := O) l1 n1 hr0 a1 b1 ht1 (by linarith only [hO0, x1]) (by linarith only [hO1, y1])
  obtain ⟨T2, S2⟩ := side_tangent (O := O) l2 n2 hr0 a2 b2 ht2 (by linarith only [hO0, x2, a1]) (by linarith only [hO1, y2, b1])
  obtain ⟨T3, S3⟩ := side_tangent (O := O) l3 n3 hr0 a3 b3 ht3 (by linarith only [hO0, x3, a1, a2]) (by linarith only [hO1, y3, b1, b2])
  obtain ⟨T4, S4⟩ := side_tangent (O := O) l4 n4 hr0 a4 b4 ht4 (by linarith only [hO0, x4, a4]) (by linarith only [hO1, y4, b4])
  refine ⟨![A, B, C, D], ⟨by norm_num, convexIndependent_quad h1 h2 h3 h4, ?_⟩, by rw [hr],
    ⟨O, r⟩, hr0, ?_, ?_⟩
  · rw [hr]
    intro i
    fin_cases i
    · exact segment_frontier nAB f1 hc mA mB
    · exact segment_frontier nBC f2 hc mB mC
    · exact segment_frontier nCD f3 hc mC mD
    · exact segment_frontier nDA f4 hc mD mA
  · intro z hz
    exact quad_mem hc mA mB mC mD h1 h3 (S1 hz) (S2 hz) (S3 hz) (S4 hz)
  · intro i
    fin_cases i
    · exact T1
    · exact T2
    · exact T3
    · exact T4

/-- `P` can be partitioned into at most `m` tangential quadrilaterals. -/
def Good (m : ℕ) (P : Set Plane) : Prop :=
  ∃ F : Finset (Set Plane), F.card ≤ m ∧ (∀ T ∈ F, IsTangentialQuadrilateral T) ∧
    (F : Set (Set Plane)).PairwiseDisjoint interior ∧ ⋃₀ (F : Set (Set Plane)) = P

lemma Good.mono {m k : ℕ} {P : Set Plane} (h : Good m P) (hmk : m ≤ k) : Good k P := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1.trans hmk, h2⟩

lemma good_one {T : Set Plane} (h : IsTangentialQuadrilateral T) : Good 1 T :=
  ⟨{T}, by simp, by simpa using h, by simp, by simp⟩

lemma good_union {m k : ℕ} {P Q : Set Plane} {p q : Plane} (hpq : p ≠ q)
    (hP : P ⊆ {x | 0 ≤ cr p q x}) (hQ : Q ⊆ {x | cr p q x ≤ 0}) (h1 : Good m P)
    (h2 : Good k Q) : Good (m + k) (P ∪ Q) := by
  classical
  obtain ⟨F, cF, tF, dF, uF⟩ := h1
  obtain ⟨G, cG, tG, dG, uG⟩ := h2
  refine ⟨F ∪ G, (Finset.card_union_le _ _).trans (add_le_add cF cG), ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_union.1 hT with h | h
    · exact tF T h
    · exact tG T h
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨dF, dG, fun S hS T hT _ => ?_⟩
    refine disjoint_interior hpq (fun x hx => hP ?_) (fun x hx => hQ ?_)
    · rw [← uF]; exact ⟨S, hS, hx⟩
    · rw [← uG]; exact ⟨T, hT, hx⟩
  · rw [Finset.coe_union, Set.sUnion_union, uF, uG]

lemma good_three {T1 T2 T3 : Set Plane} (h1 : IsTangentialQuadrilateral T1)
    (h2 : IsTangentialQuadrilateral T2) (h3 : IsTangentialQuadrilateral T3)
    (d12 : Disjoint (interior T1) (interior T2)) (d13 : Disjoint (interior T1) (interior T3))
    (d23 : Disjoint (interior T2) (interior T3)) : Good 3 (T1 ∪ T2 ∪ T3) := by
  classical
  refine ⟨{T1, T2, T3}, Finset.card_le_three, ?_, ?_, ?_⟩
  · intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> assumption
  · intro S hS T hT hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hS hT
    rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | assumption
        | exact d12.symm
        | exact d13.symm
        | exact d23.symm
  · ext x
    simp [or_assoc]

lemma hull_quad_subset' {A B C D p q : Plane} (hA : cr p q A ≤ 0) (hB : cr p q B ≤ 0)
    (hC : cr p q C ≤ 0) (hD : cr p q D ≤ 0) :
    convexHull ℝ {A, B, C, D} ⊆ {x | cr p q x ≤ 0} := by
  refine convexHull_min ?_ (convex_half' p q)
  rintro x (rfl | rfl | rfl | rfl) <;> assumption

lemma strict_tri {A B C : Plane} (h : cr A B C ≠ 0) : dist A C < dist A B + dist B C := by
  refine lt_of_le_of_ne (dist_triangle _ _ _) (fun e => h ?_)
  obtain ⟨t, -, ht⟩ := dist_add_dist_eq_iff.1 e.symm
  rw [AffineMap.lineMap_apply_module] at ht
  rw [← ht]
  simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The kite with apex `A` cut off by a point `I` of the bisector of the angle at `A`. -/
lemma kite {A F I E : Plane} {u v u' v' μ k : ℝ} (h : u ^ 2 + v ^ 2 = 1)
    (h' : u' ^ 2 + v' ^ 2 = 1) (hK : 0 < u * v' - v * u') (hμ : 0 < μ) (hk : μ < 2 * k)
    (F0 : F 0 = A 0 + μ * u) (F1 : F 1 = A 1 + μ * v)
    (E0 : E 0 = A 0 + μ * u') (E1 : E 1 = A 1 + μ * v')
    (I0 : I 0 = A 0 + k * (u + u')) (I1 : I 1 = A 1 + k * (v + v')) :
    IsTangentialQuadrilateral (convexHull ℝ {A, F, I, E}) ∧
      (∀ x, 0 ≤ cr A F x → cr I F x ≤ 0 → 0 ≤ cr I E x → 0 ≤ cr E A x →
        x ∈ convexHull ℝ {A, F, I, E}) ∧
      convexHull ℝ {A, F, I, E} ⊆ {x | cr I F x ≤ 0} ∧
      convexHull ℝ {A, F, I, E} ⊆ {x | 0 ≤ cr I E x} := by
  have k0 : 0 < k := by linarith only [hμ, hk]
  have e1 : cr A F I = μ * k * (u * v' - v * u') := by
    simp only [cr, F0, F1, I0, I1]; ring
  have e2 : cr F I E = μ * (2 * k - μ) * (u * v' - v * u') := by
    simp only [cr, F0, F1, I0, I1, E0, E1]; ring
  have e3 : cr I E A = μ * k * (u * v' - v * u') := by
    simp only [cr, I0, I1, E0, E1]; ring
  have e4 : cr E A F = μ * μ * (u * v' - v * u') := by
    simp only [cr, F0, F1, E0, E1]; ring
  have g : 0 < 2 * k - μ := by linarith only [hk]
  have p1 : 0 < cr A F I := by rw [e1]; positivity
  have p2 : 0 < cr F I E := by rw [e2]; exact mul_pos (mul_pos hμ g) hK
  have p3 : 0 < cr I E A := by rw [e3]; positivity
  have p4 : 0 < cr E A F := by rw [e4]; positivity
  have mA : A ∈ convexHull ℝ {A, F, I, E} := subset_convexHull ℝ _ (by simp)
  have mF : F ∈ convexHull ℝ {A, F, I, E} := subset_convexHull ℝ _ (by simp)
  have mI : I ∈ convexHull ℝ {A, F, I, E} := subset_convexHull ℝ _ (by simp)
  have mE : E ∈ convexHull ℝ {A, F, I, E} := subset_convexHull ℝ _ (by simp)
  refine ⟨pitot p1 p2 p3 p4 ?_, ?_, ?_, ?_⟩
  · have d1 : dist A F = μ := by
      refine (pow_left_inj₀ dist_nonneg hμ.le two_ne_zero).1 ?_
      rw [dist_sq_eq, F0, F1]; linear_combination μ ^ 2 * h
    have d2 : dist E A = μ := by
      refine (pow_left_inj₀ dist_nonneg hμ.le two_ne_zero).1 ?_
      rw [dist_sq_eq, E0, E1]; linear_combination μ ^ 2 * h'
    have d3 : dist I E = dist F I := by
      refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [dist_sq_eq, dist_sq_eq, E0, E1, F0, F1, I0, I1]
      linear_combination (2 * k * μ - μ ^ 2) * (h - h')
    rw [d1, d2, d3]; ring
  · intro x x1 x2 x3 x4
    refine quad_mem (convex_convexHull ℝ _) mA mF mI mE p1 p3 x1 ?_ x3 x4
    simp only [cr] at x2 ⊢; linarith only [x2]
  · refine hull_quad_subset' ?_ (cr_self' _ _).le (cr_self _ _).le ?_
    · simp only [cr] at p1 ⊢; linarith only [p1]
    · simp only [cr] at p2 ⊢; linarith only [p2]
  · refine hull_quad_subset p3.le ?_ (cr_self _ _).ge (cr_self' _ _).ge
    simp only [cr] at p2 ⊢; linarith only [p2]

lemma mu_lt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : b < a + c) (h2 : c < a + b) :
    (b + c - a) / 2 < 2 * (b * c / (a + b + c)) := by
  have hp : 0 < a + b + c := by positivity
  rw [← mul_div_assoc, div_lt_div_iff₀ two_pos hp]
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

/-- A triangle is cut into three kites by its incentre and the three points of tangency. -/
lemma good_tri {A B C : Plane} (h : 0 < cr A B C) : Good 3 (convexHull ℝ {A, B, C}) := by
  have hB : 0 < cr B C A := by simp only [cr] at h ⊢; linarith only [h]
  have hC : 0 < cr C A B := by simp only [cr] at h ⊢; linarith only [h]
  have nAB := ne_of_cr h.ne'
  have nBC := ne_of_cr hB.ne'
  have nCA := ne_of_cr hC.ne'
  have t3 := strict_tri h.ne'
  have t1 := strict_tri hB.ne'
  have t2 := strict_tri hC.ne'
  rw [dist_comm A C] at t3
  rw [dist_comm B A] at t1
  rw [dist_comm C B] at t2
  obtain ⟨u1, v1, n1, a1, b1⟩ := side_frame nAB
  obtain ⟨u2, v2, n2, a2, b2⟩ := side_frame nBC
  obtain ⟨u3, v3, n3, a3, b3⟩ := side_frame nCA
  have hc := dist_pos.2 nAB
  have ha := dist_pos.2 nBC
  have hb := dist_pos.2 nCA
  generalize dist A B = c at *
  generalize dist B C = a at *
  generalize dist C A = b at *
  have kk : ∀ {P Q R : Plane} {l l' u v u' v' : ℝ}, 0 < l → 0 < l' → Q 0 - P 0 = l * u →
      Q 1 - P 1 = l * v → R 0 - Q 0 = l' * u' → R 1 - Q 1 = l' * v' → 0 < cr P Q R →
      0 < u * v' - v * u' := by
    intro P Q R l l' u v u' v' hl hl' e0 e1 e0' e1' h
    have : cr P Q R = (l * l') * (u * v' - v * u') := by
      have a : R 0 - P 0 = l * u + l' * u' := by linarith only [e0, e0']
      have b : R 1 - P 1 = l * v + l' * v' := by linarith only [e1, e1']
      simp only [cr]; rw [a, b, e0, e1]; ring
    rw [this] at h
    exact (mul_pos_iff_of_pos_left (mul_pos hl hl')).1 h
  have k12 := kk hc ha a1 b1 a2 b2 h
  have k23 := kk ha hb a2 b2 a3 b3 hB
  have k31 := kk hb hc a3 b3 a1 b1 hC
  have cu : c * u1 + a * u2 + b * u3 = 0 := by linarith only [a1, a2, a3]
  have cv : c * v1 + a * v2 + b * v3 = 0 := by linarith only [b1, b2, b3]
  have hp : 0 < a + b + c := by positivity
  obtain ⟨q, hq⟩ : ∃ q, q = (a + b + c)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqp : q * (a + b + c) = 1 := by rw [hq]; exact inv_mul_cancel₀ hp.ne'
  obtain ⟨F, F0, F1⟩ : ∃ F : Plane, F 0 = A 0 + (b + c - a) / 2 * u1 ∧
      F 1 = A 1 + (b + c - a) / 2 * v1 := ⟨!₂[_, _], by simp; rfl, by simp; rfl⟩
  obtain ⟨D, D0, D1⟩ : ∃ F : Plane, F 0 = B 0 + (c + a - b) / 2 * u2 ∧
      F 1 = B 1 + (c + a - b) / 2 * v2 := ⟨!₂[_, _], by simp; rfl, by simp; rfl⟩
  obtain ⟨E, E0, E1⟩ : ∃ F : Plane, F 0 = C 0 + (a + b - c) / 2 * u3 ∧
      F 1 = C 1 + (a + b - c) / 2 * v3 := ⟨!₂[_, _], by simp; rfl, by simp; rfl⟩
  obtain ⟨I, I0, I1⟩ : ∃ F : Plane, F 0 = A 0 + b * c * q * (u1 + -u3) ∧
      F 1 = A 1 + b * c * q * (v1 + -v3) := ⟨!₂[_, _], by simp; rfl, by simp; rfl⟩
  have mA := mu_lt ha hb hc (by linarith only [t3]) (by linarith only [t1])
  have mB := mu_lt hb hc ha (by linarith only [t1]) (by linarith only [t2])
  have mC := mu_lt hc ha hb (by linarith only [t2]) (by linarith only [t3])
  rw [show b * c / (a + b + c) = b * c * q by rw [hq]; rfl] at mA
  rw [show c * a / (b + c + a) = c * a * q by rw [hq, div_eq_mul_inv]; congr 2; ring] at mB
  rw [show a * b / (c + a + b) = a * b * q by rw [hq, div_eq_mul_inv]; congr 2; ring] at mC
  obtain ⟨TA, sA, lA, rA⟩ := kite (A := A) (F := F) (I := I) (E := E) (u := u1) (v := v1)
    (u' := -u3) (v' := -v3) n1 (by linarith only [n3]) (by linarith only [k31])
    (by linarith only [t2]) mA F0 F1 (by linarith only [E0, a3]) (by linarith only [E1, b3]) I0 I1
  obtain ⟨TB, sB, lB, rB⟩ := kite (A := B) (F := D) (I := I) (E := F) (u := u2) (v := v2)
    (u' := -u1) (v' := -v1) n2 (by linarith only [n1]) (by linarith only [k12])
    (by linarith only [t3]) mB D0 D1 (by linarith only [F0, a1]) (by linarith only [F1, b1])
    (by linear_combination I0 - a1 - c * q * cu + c * u1 * hqp)
    (by linear_combination I1 - b1 - c * q * cv + c * v1 * hqp)
  obtain ⟨TC, sC, lC, rC⟩ := kite (A := C) (F := E) (I := I) (E := D) (u := u3) (v := v3)
    (u' := -u2) (v' := -v2) n3 (by linarith only [n2]) (by linarith only [k23])
    (by linarith only [t1]) mC E0 E1 (by linarith only [D0, a2]) (by linarith only [D1, b2])
    (by linear_combination I0 + a3 + b * q * cu - b * u3 * hqp)
    (by linear_combination I1 + b3 + b * q * cv - b * v3 * hqp)
  have mmA : A ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
  have mmB : B ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
  have mmC : C ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
  have hcv : Convex ℝ (convexHull ℝ {A, B, C}) := convex_convexHull ℝ _
  have hull3 : ∀ {p q' : Plane}, 0 ≤ cr p q' A → 0 ≤ cr p q' B → 0 ≤ cr p q' C →
      convexHull ℝ {A, B, C} ⊆ {x | 0 ≤ cr p q' x} := by
    intro p q' hA hB hC
    refine convexHull_min ?_ (convex_half p q')
    rintro x (rfl | rfl | rfl) <;> assumption
  -- scaled barycentric identities
  have sF0 : c * (F 0 - A 0) = (b + c - a) / 2 * (B 0 - A 0) := by rw [F0, a1]; ring
  have sF1 : c * (F 1 - A 1) = (b + c - a) / 2 * (B 1 - A 1) := by rw [F1, b1]; ring
  have sD0 : a * (D 0 - B 0) = (c + a - b) / 2 * (C 0 - B 0) := by rw [D0, a2]; ring
  have sD1 : a * (D 1 - B 1) = (c + a - b) / 2 * (C 1 - B 1) := by rw [D1, b2]; ring
  have sE0 : b * (E 0 - C 0) = (a + b - c) / 2 * (A 0 - C 0) := by rw [E0, a3]; ring
  have sE1 : b * (E 1 - C 1) = (a + b - c) / 2 * (A 1 - C 1) := by rw [E1, b3]; ring
  have sI0 : I 0 = a * q * A 0 + b * q * B 0 + c * q * C 0 := by
    linear_combination I0 - b * q * a1 + c * q * a3 - A 0 * hqp
  have sI1 : I 1 = a * q * A 1 + b * q * B 1 + c * q * C 1 := by
    linear_combination I1 - b * q * b1 + c * q * b3 - A 1 * hqp
  have mF : F ∈ convexHull ℝ {A, B, C} := by
    refine comb3_mem hcv mmA mmB mmC (α := (c + a - b) / 2 / c) (β := (b + c - a) / 2 / c)
      (γ := 0) (div_nonneg (by linarith only [t3]) hc.le) (div_nonneg (by linarith only [t2]) hc.le)
      le_rfl (by field_simp; ring) ?_ ?_
    · field_simp; linear_combination 2 * sF0
    · field_simp; linear_combination 2 * sF1
  have mD : D ∈ convexHull ℝ {A, B, C} := by
    refine comb3_mem hcv mmB mmC mmA (α := (a + b - c) / 2 / a) (β := (c + a - b) / 2 / a)
      (γ := 0) (div_nonneg (by linarith only [t1]) ha.le) (div_nonneg (by linarith only [t3]) ha.le)
      le_rfl (by field_simp; ring) ?_ ?_
    · field_simp; linear_combination 2 * sD0
    · field_simp; linear_combination 2 * sD1
  have mE : E ∈ convexHull ℝ {A, B, C} := by
    refine comb3_mem hcv mmC mmA mmB (α := (b + c - a) / 2 / b) (β := (a + b - c) / 2 / b)
      (γ := 0) (div_nonneg (by linarith only [t2]) hb.le) (div_nonneg (by linarith only [t1]) hb.le)
      le_rfl (by field_simp; ring) ?_ ?_
    · field_simp; linear_combination 2 * sE0
    · field_simp; linear_combination 2 * sE1
  have mI : I ∈ convexHull ℝ {A, B, C} :=
    comb3_mem hcv mmA mmB mmC (α := a * q) (β := b * q) (γ := c * q) (by positivity)
      (by positivity) (by positivity) (by linear_combination hqp) sI0 sI1
  have hU : convexHull ℝ {A, B, C} = convexHull ℝ {A, F, I, E} ∪ convexHull ℝ {B, D, I, F} ∪
      convexHull ℝ {C, E, I, D} := by
    apply Set.Subset.antisymm
    · intro x hx
      have x1 : 0 ≤ cr A B x := hull3 (cr_self _ _).ge (cr_self' _ _).ge h.le hx
      have x2 : 0 ≤ cr B C x := hull3 hB.le (cr_self _ _).ge (cr_self' _ _).ge hx
      have x3 : 0 ≤ cr C A x := hull3 (cr_self' _ _).ge hC.le (cr_self _ _).ge hx
      simp only [cr] at x1 x2 x3
      rw [a1, b1] at x1
      rw [a2, b2] at x2
      rw [a3, b3] at x3
      have y1 : 0 ≤ u1 * (x 1 - A 1) - v1 * (x 0 - A 0) := by
        have : 0 ≤ c * (u1 * (x 1 - A 1) - v1 * (x 0 - A 0)) := by linarith only [x1]
        exact nonneg_of_mul_nonneg_right this hc
      have y2 : 0 ≤ u2 * (x 1 - B 1) - v2 * (x 0 - B 0) := by
        have : 0 ≤ a * (u2 * (x 1 - B 1) - v2 * (x 0 - B 0)) := by linarith only [x2]
        exact nonneg_of_mul_nonneg_right this ha
      have y3 : 0 ≤ u3 * (x 1 - C 1) - v3 * (x 0 - C 0) := by
        have : 0 ≤ b * (u3 * (x 1 - C 1) - v3 * (x 0 - C 0)) := by linarith only [x3]
        exact nonneg_of_mul_nonneg_right this hb
      have mA0 : 0 ≤ (b + c - a) / 2 := by linarith only [t2]
      have mB0 : 0 ≤ (c + a - b) / 2 := by linarith only [t3]
      have mC0 : 0 ≤ (a + b - c) / 2 := by linarith only [t1]
      have zAF : 0 ≤ cr A F x := by
        have : cr A F x = (b + c - a) / 2 * (u1 * (x 1 - A 1) - v1 * (x 0 - A 0)) := by
          simp only [cr, F0, F1]; ring
        rw [this]; exact mul_nonneg mA0 y1
      have zBD : 0 ≤ cr B D x := by
        have : cr B D x = (c + a - b) / 2 * (u2 * (x 1 - B 1) - v2 * (x 0 - B 0)) := by
          simp only [cr, D0, D1]; ring
        rw [this]; exact mul_nonneg mB0 y2
      have zCE : 0 ≤ cr C E x := by
        have : cr C E x = (a + b - c) / 2 * (u3 * (x 1 - C 1) - v3 * (x 0 - C 0)) := by
          simp only [cr, E0, E1]; ring
        rw [this]; exact mul_nonneg mC0 y3
      have zEA : 0 ≤ cr E A x := by
        have a3' : A 0 = C 0 + b * u3 := by linarith only [a3]
        have b3' : A 1 = C 1 + b * v3 := by linarith only [b3]
        have : cr E A x = (b + c - a) / 2 * (u3 * (x 1 - C 1) - v3 * (x 0 - C 0)) := by
          simp only [cr, E0, E1, a3', b3']; ring
        rw [this]; exact mul_nonneg mA0 y3
      have zFB : 0 ≤ cr F B x := by
        have a3' : B 0 = A 0 + c * u1 := by linarith only [a1]
        have b3' : B 1 = A 1 + c * v1 := by linarith only [b1]
        have : cr F B x = (c + a - b) / 2 * (u1 * (x 1 - A 1) - v1 * (x 0 - A 0)) := by
          simp only [cr, F0, F1, a3', b3']; ring
        rw [this]; exact mul_nonneg mB0 y1
      have zDC : 0 ≤ cr D C x := by
        have a3' : C 0 = B 0 + a * u2 := by linarith only [a2]
        have b3' : C 1 = B 1 + a * v2 := by linarith only [b2]
        have : cr D C x = (a + b - c) / 2 * (u2 * (x 1 - B 1) - v2 * (x 0 - B 0)) := by
          simp only [cr, D0, D1, a3', b3']; ring
        rw [this]; exact mul_nonneg mC0 y2
      have w0 : c * (F 0 - I 0) + a * (D 0 - I 0) + b * (E 0 - I 0) = 0 := by
        linear_combination sF0 + sD0 + sE0 - (a + b + c) * sI0
          - (a * A 0 + b * B 0 + c * C 0) * hqp
      have w1 : c * (F 1 - I 1) + a * (D 1 - I 1) + b * (E 1 - I 1) = 0 := by
        linear_combination sF1 + sD1 + sE1 - (a + b + c) * sI1
          - (a * A 1 + b * B 1 + c * C 1) * hqp
      have hsum : c * cr I F x + a * cr I D x + b * cr I E x = 0 := by
        simp only [cr]
        linear_combination (x 1 - I 1) * w0 - (x 0 - I 0) * w1
      rcases le_total 0 (cr I F x) with f | f <;> rcases le_total 0 (cr I D x) with d | d <;>
        rcases le_total 0 (cr I E x) with e | e
      · have g1 := mul_nonneg hc.le f
        have g2 := mul_nonneg ha.le d
        have g3 := mul_nonneg hb.le e
        have : cr I F x = 0 := by
          have : c * cr I F x = 0 := by linarith only [g1, g2, g3, hsum]
          exact (mul_eq_zero.1 this).resolve_left hc.ne'
        exact Or.inl (Or.inl (sA x zAF this.le e zEA))
      · exact Or.inr (sC x zCE e d zDC)
      · exact Or.inl (Or.inr (sB x zBD d f zFB))
      · exact Or.inl (Or.inr (sB x zBD d f zFB))
      · exact Or.inl (Or.inl (sA x zAF f e zEA))
      · exact Or.inr (sC x zCE e d zDC)
      · exact Or.inl (Or.inl (sA x zAF f e zEA))
      · have g1 := mul_nonneg hc.le (neg_nonneg.2 f)
        have g2 := mul_nonneg ha.le (neg_nonneg.2 d)
        have g3 := mul_nonneg hb.le (neg_nonneg.2 e)
        have : cr I F x = 0 := by
          have : c * cr I F x = 0 := by linarith only [g1, g2, g3, hsum]
          exact (mul_eq_zero.1 this).resolve_left hc.ne'
        exact Or.inl (Or.inr (sB x zBD d this.ge zFB))
    · refine Set.union_subset (Set.union_subset ?_ ?_) ?_ <;> refine convexHull_min ?_ hcv <;>
        rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have nIF : I ≠ F := by
    rintro rfl
    have := mul_pos (show (0:ℝ) < b * c * q by positivity) k31
    have z1 : (b + c - a) / 2 * u1 = b * c * q * (u1 + -u3) := by linarith only [F0, I0]
    have z2 : (b + c - a) / 2 * v1 = b * c * q * (v1 + -v3) := by linarith only [F1, I1]
    have : b * c * q * (u3 * v1 - v3 * u1) = 0 := by linear_combination v1 * z1 - u1 * z2
    linarith
  have nIE : I ≠ E := by
    rintro rfl
    have := mul_pos (show (0:ℝ) < b * c * q by positivity) k31
    have z1 : -((b + c - a) / 2) * u3 = b * c * q * (u1 + -u3) := by linarith only [E0, I0, a3]
    have z2 : -((b + c - a) / 2) * v3 = b * c * q * (v1 + -v3) := by linarith only [E1, I1, b3]
    have : b * c * q * (u3 * v1 - v3 * u1) = 0 := by linear_combination v3 * z1 - u3 * z2
    linarith
  have nID : I ≠ D := by
    rintro rfl
    have := mul_pos (show (0:ℝ) < c * a * q by positivity) k12
    have z1 : (c + a - b) / 2 * u2 = c * a * q * (u2 + -u1) := by
      linear_combination I0 - a1 - c * q * cu + c * u1 * hqp - D0
    have z2 : (c + a - b) / 2 * v2 = c * a * q * (v2 + -v1) := by
      linear_combination I1 - b1 - c * q * cv + c * v1 * hqp - D1
    have : c * a * q * (u1 * v2 - v1 * u2) = 0 := by linear_combination v2 * z1 - u2 * z2
    linarith
  rw [hU]
  exact good_three TA TB TC (disjoint_interior nIF rB lA).symm
    (disjoint_interior nIE rA lC) (disjoint_interior nID rC lB).symm

/-- If `AB + CD > BC + DA`, some point `Y` of `CD` makes `ABCY` tangential. -/
lemma good_quad_cut {A B C D : Plane} (h1 : 0 < cr A B C) (h2 : 0 < cr B C D)
    (h3 : 0 < cr C D A) (h4 : 0 < cr D A B)
    (hp : dist B C + dist D A < dist A B + dist C D) :
    Good 4 (convexHull ℝ {A, B, C, D}) := by
  have hB : cr B C A ≠ 0 := by
    have : cr B C A = cr A B C := by simp only [cr]; ring
    rw [this]; exact h1.ne'
  have htri := strict_tri hB
  have hf : Continuous (fun t : ℝ => dist A B + dist C ((1 - t) • D + t • C)
      - dist B C - dist ((1 - t) • D + t • C) A) := by fun_prop
  have hivt := intermediate_value_Icc' (zero_le_one' ℝ) hf.continuousOn
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ := hivt (show (0 : ℝ) ∈ _ from by
    constructor
    · simp only [sub_self, zero_smul, one_smul, zero_add, dist_self]
      rw [dist_comm B A] at htri
      linarith
    · simp only [sub_zero, zero_smul, one_smul, add_zero]
      linarith)
  obtain ⟨Y, hY⟩ : ∃ Y : Plane, Y = (1 - t) • D + t • C := ⟨_, rfl⟩
  simp only [← hY] at ht
  have t0' : 0 < t := by
    refine lt_of_le_of_ne t0 (fun h => ?_)
    rw [← h] at hY
    simp only [sub_zero, zero_smul, one_smul, add_zero] at hY
    rw [hY] at ht; linarith
  have t1' : t < 1 := by
    refine lt_of_le_of_ne t1 (fun h => ?_)
    rw [h] at hY
    simp only [sub_self, zero_smul, one_smul, zero_add] at hY
    rw [hY, dist_self] at ht
    rw [dist_comm B A] at htri
    linarith
  have s0 : 0 < 1 - t := by linarith
  have Y0 : Y 0 = (1 - t) * D 0 + t * C 0 := by rw [hY]; simp
  have Y1 : Y 1 = (1 - t) * D 1 + t * C 1 := by rw [hY]; simp
  clear hY hf hivt
  have c2 : 0 < cr B C Y := by
    have : cr B C Y = (1 - t) * cr B C D := by simp only [cr, Y0, Y1]; ring
    rw [this]; positivity
  have c3 : 0 < cr C Y A := by
    have : cr C Y A = (1 - t) * cr C D A := by simp only [cr, Y0, Y1]; ring
    rw [this]; positivity
  have c4 : 0 < cr Y A B := by
    have : cr Y A B = (1 - t) * cr D A B + t * cr A B C := by simp only [cr, Y0, Y1]; ring
    rw [this]; positivity
  have c5 : 0 < cr A Y D := by
    have : cr A Y D = t * cr C D A := by simp only [cr, Y0, Y1]; ring
    rw [this]; positivity
  have T1 := pitot h1 c2 c3 c4 (by linarith)
  have T2 := good_tri c5
  have mA : A ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have mB : B ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have mC : C ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have mD : D ∈ convexHull ℝ {A, B, C, D} := subset_convexHull ℝ _ (by simp)
  have hc : Convex ℝ (convexHull ℝ {A, B, C, D}) := convex_convexHull ℝ _
  have mY : Y ∈ convexHull ℝ {A, B, C, D} :=
    comb3_mem hc mD mC mA (α := 1 - t) (β := t) (γ := 0) s0.le t0 le_rfl (by ring)
      (by rw [Y0]; ring) (by rw [Y1]; ring)
  have hU : convexHull ℝ {A, Y, D} ∪ convexHull ℝ {A, B, C, Y} = convexHull ℝ {A, B, C, D} := by
    apply Set.Subset.antisymm
    · refine Set.union_subset ?_ ?_ <;> refine convexHull_min ?_ hc
      · rintro x (rfl | rfl | rfl) <;> assumption
      · rintro x (rfl | rfl | rfl | rfl) <;> assumption
    · intro x hx
      have x1 : 0 ≤ cr A B x := hull_quad_subset (cr_self _ _).ge (cr_self' _ _).ge h1.le
        (by simp only [cr] at h4 ⊢; linarith only [h4]) hx
      have x2 : 0 ≤ cr B C x := hull_quad_subset
        (by simp only [cr] at h1 ⊢; linarith only [h1]) (cr_self _ _).ge (cr_self' _ _).ge h2.le hx
      have x3 : 0 ≤ cr C D x := hull_quad_subset h3.le
        (by simp only [cr] at h2 ⊢; linarith only [h2]) (cr_self _ _).ge (cr_self' _ _).ge hx
      have x4 : 0 ≤ cr D A x := hull_quad_subset (cr_self' _ _).ge h4.le
        (by simp only [cr] at h3 ⊢; linarith only [h3]) (cr_self _ _).ge hx
      rcases le_total 0 (cr A Y x) with h | h
      · refine Or.inl (tri_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) c5 h ?_ x4)
        have : cr Y D x = t * cr C D x := by simp only [cr, Y0, Y1]; ring
        rw [this]; positivity
      · refine Or.inr (quad_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) h1 c3 x1 x2 ?_ ?_)
        · have : cr C Y x = (1 - t) * cr C D x := by simp only [cr, Y0, Y1]; ring
          rw [this]; positivity
        · simp only [cr] at h ⊢; linarith only [h]
  rw [← hU]
  refine good_union (m := 3) (k := 1) (ne_of_cr c5.ne') ?_ ?_ T2 (good_one T1)
  · refine convexHull_min ?_ (convex_half _ _)
    rintro x (rfl | rfl | rfl)
    · exact (cr_self _ _).ge
    · exact (cr_self' _ _).ge
    · exact c5.le
  · refine hull_quad_subset' (cr_self _ _).le ?_ ?_ (cr_self' _ _).le
    · simp only [cr] at c4 ⊢; linarith only [c4]
    · simp only [cr] at c3 ⊢; linarith only [c3]

lemma good_quad {A B C D : Plane} (h1 : 0 < cr A B C) (h2 : 0 < cr B C D)
    (h3 : 0 < cr C D A) (h4 : 0 < cr D A B) : Good 4 (convexHull ℝ {A, B, C, D}) := by
  rcases lt_trichotomy (dist B C + dist D A) (dist A B + dist C D) with h | h | h
  · exact good_quad_cut h1 h2 h3 h4 h
  · exact (good_one (pitot h1 h2 h3 h4 h.symm)).mono (by norm_num)
  · have := good_quad_cut h2 h3 h4 h1 (by linarith)
    have e : ({B, C, D, A} : Set Plane) = {A, B, C, D} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [e] at this

/-- No point of `S` lies in the convex hull of the others. -/
def CI (S : Set Plane) : Prop := ∀ x ∈ S, x ∉ convexHull ℝ (S \ {x})

lemma CI.mono {S T : Set Plane} (h : CI S) (hT : T ⊆ S) : CI T := fun x hx hm =>
  h x (hT hx) (convexHull_mono (Set.sdiff_subset_sdiff_left hT) hm)

lemma CI.notMem {S T : Set Plane} (h : CI S) (hT : T ⊆ S) {x : Plane} (hx : x ∈ S)
    (hxT : x ∉ T) : x ∉ convexHull ℝ T := fun hm =>
  h x hx (convexHull_mono
    (Set.subset_sdiff_singleton hT hxT) hm)

lemma CI.extreme {S : Set Plane} (h : CI S) {a d w : Plane} (ha : a ∈ S) (hd : d ∈ S)
    (had : a ≠ d) (hw : w ∈ convexHull ℝ S) {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1)
    (e0 : d 0 = (1 - s) * a 0 + s * w 0) (e1 : d 1 = (1 - s) * a 1 + s * w 1) : False := by
  have ha' : a ∈ S \ {d} := ⟨ha, had⟩
  have e : S = insert d (S \ {d}) := by
    ext x; by_cases hx : x = d <;> simp [hx, hd]
  rw [e, convexHull_insert (⟨a, ha'⟩ : (S \ {d}).Nonempty), mem_convexJoin] at hw
  obtain ⟨d', hd', y, hy, α, β, hα, hβ, hab, rfl⟩ := hw
  rw [Set.mem_singleton_iff.1 hd'] at e0 e1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  have hα1 : α ≤ 1 := by linarith
  have hpos : 0 < 1 - s * α := by nlinarith
  apply h d hd
  refine comb3_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ ha') hy hy
    (α := (1 - s) / (1 - s * α)) (β := s * β / (1 - s * α)) (γ := 0)
    (div_nonneg (by linarith) hpos.le) (div_nonneg (by positivity) hpos.le) le_rfl ?_ ?_ ?_
  · field_simp
    linear_combination s * hab
  · field_simp
    linear_combination e0
  · field_simp
    linear_combination e1

lemma CI.line {S : Set Plane} (h : CI S) {a d w : Plane} (ha : a ∈ S) (hd : d ∈ S)
    (had : a ≠ d) (hw : w ∈ convexHull ℝ S) (hc : cr a d w = 0) : w ∈ segment ℝ a d := by
  have hL := sq_pos_of_ne had
  obtain ⟨L, hLe⟩ : ∃ L, L = (d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2 := ⟨_, rfl⟩
  rw [← hLe] at hL
  obtain ⟨t, ht⟩ : ∃ t, t * L = (w 0 - a 0) * (d 0 - a 0) + (w 1 - a 1) * (d 1 - a 1) :=
    ⟨_, div_mul_cancel₀ _ hL.ne'⟩
  have w0 : w 0 = (1 - t) * a 0 + t * d 0 := by
    have : L * (w 0 - ((1 - t) * a 0 + t * d 0)) = 0 := by
      simp only [cr] at hc
      linear_combination (w 0 - a 0) * hLe - (d 0 - a 0) * ht - (d 1 - a 1) * hc
    linarith [(mul_eq_zero.1 this).resolve_left hL.ne']
  have w1 : w 1 = (1 - t) * a 1 + t * d 1 := by
    have : L * (w 1 - ((1 - t) * a 1 + t * d 1)) = 0 := by
      simp only [cr] at hc
      linear_combination (w 1 - a 1) * hLe - (d 1 - a 1) * ht + (d 0 - a 0) * hc
    linarith [(mul_eq_zero.1 this).resolve_left hL.ne']
  rcases lt_or_ge t 0 with t0 | t0
  · exfalso
    have hp : 0 < 1 - t := by linarith
    refine h.extreme hd ha had.symm hw (s := 1 / (1 - t)) (by positivity)
      (by rw [div_lt_one hp]; linarith) ?_ ?_
    · rw [w0]; field_simp; ring
    · rw [w1]; field_simp; ring
  · rcases lt_or_ge 1 t with t1 | t1
    · exfalso
      have hp : 0 < t := by linarith
      refine h.extreme ha hd had hw (s := 1 / t) (by positivity)
        (by rw [div_lt_one hp]; linarith) ?_ ?_
      · rw [w0]; field_simp; ring
      · rw [w1]; field_simp; ring
    · refine ⟨1 - t, t, by linarith, t0, by ring, plane_ext ?_ ?_⟩
      · simp [w0]
      · simp [w1]

lemma CI.half_split {S S₁ S₂ : Set Plane} (h : CI S) {a d : Plane} (ha : a ∈ S) (hd : d ∈ S)
    (had : a ≠ d) (h1 : S₁ ⊆ S) (h2 : S₂ ⊆ S) (hS : S ⊆ S₁ ∪ S₂) (a1 : a ∈ S₁) (d1 : d ∈ S₁)
    (a2 : a ∈ S₂) (c2 : S₂ ⊆ {x | cr a d x ≤ 0}) {x : Plane} (hx : x ∈ convexHull ℝ S)
    (hpos : 0 ≤ cr a d x) : x ∈ convexHull ℝ S₁ := by
  have hK := convex_convexHull ℝ S₁
  have hseg : segment ℝ a d ⊆ convexHull ℝ S₁ :=
    hK.segment_subset (subset_convexHull ℝ _ a1) (subset_convexHull ℝ _ d1)
  rcases hpos.eq_or_lt with h0 | hpos
  · exact hseg (h.line ha hd had hx h0.symm)
  have hx' := convexHull_mono hS hx
  rw [convexHull_union ⟨a, a1⟩ ⟨a, a2⟩, mem_convexJoin] at hx'
  obtain ⟨y, hy, z, hz, hxyz⟩ := hx'
  have hzc : cr a d z ≤ 0 := convexHull_min c2 (convex_half' a d) hz
  have hyS := convexHull_mono h1 hy
  have hzS := convexHull_mono h2 hz
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hxyz
  have hα' : α = 1 - β := by linarith
  subst hα'
  have e : cr a d ((1 - β) • y + β • z) = (1 - β) * cr a d y + β * cr a d z := by
    simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e] at hpos
  have hyc : 0 < cr a d y := by
    by_contra hn
    have := mul_nonneg hα (neg_nonneg.2 (not_lt.1 hn))
    have := mul_nonneg hβ (neg_nonneg.2 hzc)
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = cr a d y := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = cr a d z := ⟨_, rfl⟩
  rw [← hm] at hyc hpos
  rw [← hk] at hzc hpos
  have hmk : 0 < m - k := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s * (m - k) = m := ⟨_, div_mul_cancel₀ _ hmk.ne'⟩
  have s0 : 0 < s := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hmk.le
    linarith
  have s1 : s ≤ 1 := by
    by_contra hn
    have := mul_pos (sub_pos.2 (not_le.1 hn)) hmk
    linarith
  have hβs : β ≤ s := by
    by_contra hn
    have := mul_pos (sub_pos.2 (not_le.1 hn)) hmk
    linarith
  have hw : (1 - s) • y + s • z ∈ convexHull ℝ S :=
    convex_convexHull ℝ S hyS hzS (by linarith) s0.le (by ring)
  have hw' : (1 - s) • y + s • z ∈ convexHull ℝ S₁ := by
    refine hseg (h.line ha hd had hw ?_)
    have e : cr a d ((1 - s) • y + s • z) = (1 - s) * cr a d y + s * cr a d z := by
      simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, ← hm, ← hk]; linarith
  refine comb3_mem hK hy hw' hw' (α := 1 - β / s) (β := β / s) (γ := 0) ?_ (by positivity) le_rfl
    (by ring) ?_ ?_
  · rw [sub_nonneg, div_le_one s0]; exact hβs
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring

/-- Angular sorting key around a vertex. -/
lemma CI.key {S : Set Plane} (h : CI S) (hf : S.Finite) {a : Plane} (ha : a ∈ S) :
    ∃ key : Plane → ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ a → y ≠ a → x ≠ y → key x ≤ key y →
      0 < cr a x y := by
  have hcl : IsClosed (convexHull ℝ (S \ {a})) :=
    ((hf.subset Set.sdiff_subset).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hfa, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl (h a ha)
  obtain ⟨p, hp⟩ : ∃ p, p = f (EuclideanSpace.single 0 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = f (EuclideanSpace.single 1 1) := ⟨_, rfl⟩
  have hfx : ∀ x : Plane, f x = x 0 * p + x 1 * q := by
    intro x
    have : x = x 0 • (EuclideanSpace.single 0 1 : Plane) + x 1 • EuclideanSpace.single 1 1 := by
      apply plane_ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, hp, hq, smul_eq_mul, smul_eq_mul]
  obtain ⟨g, hg⟩ : ∃ g : Plane → ℝ, ∀ x, g x = (x 0 - a 0) * p + (x 1 - a 1) * q :=
    ⟨_, fun _ => rfl⟩
  have gpos : ∀ x ∈ S, x ≠ a → 0 < g x := by
    intro x hx hxa
    have h1 := hfb x (subset_convexHull ℝ _ ⟨hx, hxa⟩)
    rw [hfx] at h1 hfa
    rw [hg]; linarith
  refine ⟨fun x => (p * (x 1 - a 1) - q * (x 0 - a 0)) / g x, ?_⟩
  intro x hx y hy hxa hya hxy hkey
  have gx := gpos x hx hxa
  have gy := gpos y hy hya
  simp only at hkey
  rw [div_le_div_iff₀ gx gy] at hkey
  have hid : (p * (y 1 - a 1) - q * (y 0 - a 0)) * g x - (p * (x 1 - a 1) - q * (x 0 - a 0)) * g y
      = (p ^ 2 + q ^ 2) * cr a x y := by
    rw [hg, hg]; simp only [cr]; ring
  have hpq : 0 < p ^ 2 + q ^ 2 := by
    by_contra hn
    have hp0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    rw [hg, hp0, hq0] at gx
    linarith
  have hge : 0 ≤ cr a x y := by
    have : 0 ≤ (p ^ 2 + q ^ 2) * cr a x y := by linarith
    exact nonneg_of_mul_nonneg_right this hpq
  refine lt_of_le_of_ne hge (fun h0 => ?_)
  have r0 : g y * (x 0 - a 0) = g x * (y 0 - a 0) := by
    rw [hg, hg]; simp only [cr] at h0; linear_combination (-q) * h0
  have r1 : g y * (x 1 - a 1) = g x * (y 1 - a 1) := by
    rw [hg, hg]; simp only [cr] at h0; linear_combination p * h0
  rcases le_total (g x) (g y) with hle | hle
  · refine h.notMem (T := {a, y}) ?_ hx ?_ ?_
    · rintro z (rfl | rfl) <;> assumption
    · rintro (h | h)
      · exact hxa h
      · exact hxy h
    · refine comb3_mem (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp : a ∈ ({a, y} : Set Plane)))
        (subset_convexHull ℝ _ (by simp : y ∈ ({a, y} : Set Plane)))
        (subset_convexHull ℝ _ (by simp : y ∈ ({a, y} : Set Plane)))
        (α := 1 - g x / g y) (β := g x / g y) (γ := 0)
        (by rw [sub_nonneg, div_le_one gy]; exact hle) (by positivity) le_rfl (by ring) ?_ ?_
      · field_simp; linear_combination r0
      · field_simp; linear_combination r1
  · refine h.notMem (T := {a, x}) ?_ hy ?_ ?_
    · rintro z (rfl | rfl) <;> assumption
    · rintro (h | h)
      · exact hya h
      · exact hxy h.symm
    · refine comb3_mem (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp : a ∈ ({a, x} : Set Plane)))
        (subset_convexHull ℝ _ (by simp : x ∈ ({a, x} : Set Plane)))
        (subset_convexHull ℝ _ (by simp : x ∈ ({a, x} : Set Plane)))
        (α := 1 - g y / g x) (β := g y / g x) (γ := 0)
        (by rw [sub_nonneg, div_le_one gx]; exact hle) (by positivity) le_rfl (by ring) ?_ ?_
      · field_simp; linear_combination (-1) * r0
      · field_simp; linear_combination (-1) * r1

/-- Four consecutive vertices. -/
lemma CI.four {S : Finset Plane} (h : CI (S : Set Plane)) (hS : 4 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, 0 < cr a b c ∧ 0 < cr b c d ∧ 0 < cr c d a ∧
      0 < cr d a b ∧ ∀ x ∈ S, x ≠ b → x ≠ c → 0 ≤ cr a d x := by
  classical
  obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨key, hkey⟩ := h.key S.finite_toSet (Finset.mem_coe.2 ha)
  have k1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
  obtain ⟨b, hb, mb⟩ := Finset.exists_min_image (S.erase a) key (Finset.card_pos.1 (by omega))
  have k2 : ((S.erase a).erase b).card = S.card - 1 - 1 := by
    rw [Finset.card_erase_of_mem hb, k1]
  obtain ⟨c, hc, mc⟩ := Finset.exists_min_image ((S.erase a).erase b) key
    (Finset.card_pos.1 (by omega))
  have k3 : (((S.erase a).erase b).erase c).card = S.card - 1 - 1 - 1 := by
    rw [Finset.card_erase_of_mem hc, k2]
  obtain ⟨d, hd, md⟩ := Finset.exists_min_image (((S.erase a).erase b).erase c) key
    (Finset.card_pos.1 (by omega))
  simp only [Finset.mem_erase] at hb mb hc mc hd md
  obtain ⟨hba, hbS⟩ := hb
  obtain ⟨hcb, hca, hcS⟩ := hc
  obtain ⟨hdc, hdb, hda, hdS⟩ := hd
  have abc : 0 < cr a b c := hkey b hbS c hcS hba hca hcb.symm (mb c ⟨hca, hcS⟩)
  have abd : 0 < cr a b d := hkey b hbS d hdS hba hda hdb.symm (mb d ⟨hda, hdS⟩)
  have acd : 0 < cr a c d := hkey c hcS d hdS hca hda hdc.symm (mc d ⟨hdb, hda, hdS⟩)
  refine ⟨a, ha, b, hbS, c, hcS, d, hdS, abc, ?_, ?_, ?_, ?_⟩
  · by_contra hn
    refine h.notMem (T := {a, b, d}) ?_ (Finset.mem_coe.2 hcS) ?_
      (tri_mem (A := a) (B := b) (C := d) (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) abd abc.le ?_ ?_)
    · rintro z (rfl | rfl | rfl) <;> simpa
    · rintro (h | h | h)
      · exact hca h
      · exact hcb h
      · exact hdc h.symm
    · simp only [cr] at hn ⊢; linarith only [hn]
    · simp only [cr] at acd ⊢; linarith only [acd]
  · simp only [cr] at acd ⊢; linarith only [acd]
  · simp only [cr] at abd ⊢; linarith only [abd]
  · intro x hx hxb hxc
    by_cases hxa : x = a
    · rw [hxa]; exact (cr_self _ _).ge
    by_cases hxd : x = d
    · rw [hxd]; exact (cr_self' _ _).ge
    exact (hkey d hdS x hx hda hxa (Ne.symm hxd) (md x ⟨hxc, hxb, hxa, hx⟩)).le

theorem good_fin (n : ℕ) : ∀ S : Finset Plane, S.card = n → 3 ≤ n → CI (S : Set Plane) →
    Good (if Even n then 2 * n - 4 else 2 * n - 3) (convexHull ℝ (S : Set Plane)) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hn hCI
  obtain rfl | hn4 : n = 3 ∨ 4 ≤ n := by omega
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hS
    obtain ⟨key, hkey⟩ := hCI.key (Finset.finite_toSet _) (a := x) (by simp)
    have e : (if Even 3 then 2 * 3 - 4 else 2 * 3 - 3) = 3 := by decide
    rw [e]
    simp only [Finset.coe_insert, Finset.coe_singleton] at hkey ⊢
    rcases le_total (key y) (key z) with hk | hk
    · exact good_tri (hkey y (by simp) z (by simp) hxy.symm hxz.symm hyz hk)
    · rw [Set.pair_comm y z]
      exact good_tri (hkey z (by simp) y (by simp) hxz.symm hxy.symm hyz.symm hk)
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, hrest⟩ := hCI.four (by omega)
    have hbc : b ≠ c := ne_of_cr h2.ne'
    have hab : a ≠ b := ne_of_cr h1.ne'
    have hcd : c ≠ d := ne_of_cr h3.ne'
    have hda : d ≠ a := ne_of_cr h4.ne'
    have hac : a ≠ c := by rintro rfl; rw [cr_self] at h1; exact lt_irrefl _ h1
    have hbd : b ≠ d := by rintro rfl; rw [cr_self] at h2; exact lt_irrefl _ h2
    have hG := good_quad h1 h2 h3 h4
    have hsub : ({a, b, c, d} : Finset Plane) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, c, d} : Finset Plane).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    obtain rfl | hn5 : n = 4 ∨ 5 ≤ n := by omega
    · have hE : ({a, b, c, d} : Finset Plane) = S :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have e : (if Even 4 then 2 * 4 - 4 else 2 * 4 - 3) = 4 := by decide
      rw [e, ← hE]
      simpa only [Finset.coe_insert, Finset.coe_singleton] using hG
    · obtain ⟨S', hS'⟩ : ∃ S', S' = (S.erase b).erase c := ⟨_, rfl⟩
      have hS'mem : ∀ x, x ∈ S' ↔ x ≠ c ∧ x ≠ b ∧ x ∈ S := by
        intro x; rw [hS', Finset.mem_erase, Finset.mem_erase]
      have hS'c : S'.card = n - 2 := by
        rw [hS', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hbc.symm, hc⟩),
          Finset.card_erase_of_mem hb, hS]; omega
      have hS'S : (S' : Set Plane) ⊆ (S : Set Plane) := fun x hx =>
        ((hS'mem x).1 hx).2.2
      have hsub' : ({a, b, c, d} : Set Plane) ⊆ (S : Set Plane) := by
        rintro x (rfl | rfl | rfl | rfl) <;> assumption
      have G' := ih (n - 2) (by omega) S' hS'c (by omega) (hCI.mono hS'S)
      have aS' : a ∈ (S' : Set Plane) := (hS'mem a).2 ⟨hac, hab, ha⟩
      have dS' : d ∈ (S' : Set Plane) := (hS'mem d).2 ⟨hcd.symm, hbd.symm, hd⟩
      have side1 : (S' : Set Plane) ⊆ {x | 0 ≤ cr a d x} := fun x hx =>
        hrest x ((hS'mem x).1 hx).2.2 ((hS'mem x).1 hx).2.1 ((hS'mem x).1 hx).1
      have sb : cr a d b ≤ 0 := by simp only [cr] at h4 ⊢; linarith only [h4]
      have sc : cr a d c ≤ 0 := by simp only [cr] at h3 ⊢; linarith only [h3]
      have side2 : ({a, b, c, d} : Set Plane) ⊆ {x | cr a d x ≤ 0} := by
        rintro x (rfl | rfl | rfl | rfl)
        · exact (cr_self _ _).le
        · exact sb
        · exact sc
        · exact (cr_self' _ _).le
      have cover : (S : Set Plane) ⊆ (S' : Set Plane) ∪ {a, b, c, d} := by
        intro x hx
        by_cases hxb : x = b
        · right; simp [hxb]
        by_cases hxc : x = c
        · right; simp [hxc]
        exact Or.inl ((hS'mem x).2 ⟨hxc, hxb, hx⟩)
      have hU : convexHull ℝ (S : Set Plane)
          = convexHull ℝ (S' : Set Plane) ∪ convexHull ℝ {a, b, c, d} := by
        apply Set.Subset.antisymm
        · intro x hx
          rcases le_total 0 (cr a d x) with hp | hp
          · exact Or.inl (hCI.half_split ha hd hda.symm hS'S hsub' cover aS' dS' (by simp) side2
              hx hp)
          · refine Or.inr (hCI.half_split hd ha hda hsub' hS'S (by rwa [Set.union_comm])
              (by simp) (by simp) dS' ?_ hx ?_)
            · intro y hy
              have := side1 hy
              simp only [Set.mem_ofPred_eq, cr] at this ⊢; linarith only [this]
            · simp only [cr] at hp ⊢; linarith only [hp]
        · exact Set.union_subset (convexHull_mono hS'S) (convexHull_mono hsub')
      rw [hU]
      refine (good_union hda.symm (convexHull_min side1 (convex_half _ _))
        (convexHull_min side2 (convex_half' _ _)) G' hG).mono ?_
      have hpar : Even (n - 2) ↔ Even n := by
        rw [Nat.even_sub (by omega)]; simp
      by_cases he : Even n
      · rw [if_pos he, if_pos (hpar.2 he)]; omega
      · rw [if_neg he, if_neg (fun h => he (hpar.1 h))]; omega

end OMA.TangentialPartition

open OMA.TangentialPartition in
theorem OMA.solution : type_of% @OMA.S_mo_518504_convex_bound.main := by
  intro n hn P hP
  obtain ⟨v, ⟨-, hv, -⟩, rfl⟩ := hP
  classical
  have hcoe : ((Finset.univ.image v : Finset Plane) : Set Plane) = Set.range v := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have h := good_fin n (Finset.univ.image v)
    (by rw [Finset.card_image_of_injective _ hv.injective, Finset.card_univ, Fintype.card_fin]) hn
    (by rw [hcoe]; exact convexIndependent_set_iff_notMem_convexHull_sdiff.1 hv.range)
  rw [hcoe] at h
  exact h
