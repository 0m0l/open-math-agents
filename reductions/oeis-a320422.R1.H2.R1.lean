import OMAReductions.R_oeis_a320422_R1
import Mathlib

-- Credit: @treybeathard-jpg
-- Projective patterns and the reverse-equilateral obstruction are due to @i-qedaudit.
-- Source: https://github.com/i-qedaudit/open-math-agents/tree/a4c0b17aff435998dd01f63637a4e9a76a5eff03/research/YoungMedians
-- The signed crossing criterion reuses A320422.R1.H1, PR #261743.

namespace OMA.R_oeis_a320422_R1_H2_R1

open OMA.S_oeis_a320422 Set Topology
open scoped Classical ComplexConjugate BigOperators

/-- When three does not divide the odd order, the non-axis determinant is nonzero. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ¬ 3 ∣ (2*k+1) →
  let n := 2*k+1
  let C := {p : Fin n × Fin n // p.1.val ≠ p.2.val ∧ p.1.val ≠ (p.2.val+1)%n}
  let ax (c : C) : Prop := c.val.2 = ⟨k,by dsimp [n]; omega⟩ + c.val.1
  let row (c : C) : ℂ × ℂ × ℂ :=
    let p := vertex n c.val.1.val
    let q := edgeMidpoint n c.val.2.val
    (conj p-conj q,q-p,p*conj q-conj p*q)
  let det (u v w : ℂ × ℂ × ℂ) : ℂ :=
    u.1*(v.2.1*w.2.2-v.2.2*w.2.1) +
    u.2.1*(v.2.2*w.1-v.1*w.2.2) +
    u.2.2*(v.1*w.2.1-v.2.1*w.1)
  ∀ c e f : C, ¬ax c → ¬ax e → ¬ax f →
    c.val.1≠e.val.1 → c.val.1≠f.val.1 → e.val.1≠f.val.1 →
    c.val.2≠e.val.2 → c.val.2≠f.val.2 → e.val.2≠f.val.2 →
    det (row c) (row e) (row f) ≠ 0

/-- At odd orders divisible by three, non-axis determinant zeros have reverse equilateral endpoints. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → 3 ∣ (2*k+1) →
  let n := 2*k+1
  let C := {p : Fin n × Fin n // p.1.val ≠ p.2.val ∧ p.1.val ≠ (p.2.val+1)%n}
  let ax (c : C) : Prop := c.val.2 = ⟨k,by dsimp [n]; omega⟩ + c.val.1
  let row (c : C) : ℂ × ℂ × ℂ :=
    let p := vertex n c.val.1.val
    let q := edgeMidpoint n c.val.2.val
    (conj p-conj q,q-p,p*conj q-conj p*q)
  let det (u v w : ℂ × ℂ × ℂ) : ℂ :=
    u.1*(v.2.1*w.2.2-v.2.2*w.2.1) +
    u.2.1*(v.2.2*w.1-v.1*w.2.2) +
    u.2.2*(v.1*w.2.1-v.2.1*w.1)
  ∀ c e f : C, ¬ax c → ¬ax e → ¬ax f →
    c.val.1≠e.val.1 → c.val.1≠f.val.1 → e.val.1≠f.val.1 →
    c.val.2≠e.val.2 → c.val.2≠f.val.2 → e.val.2≠f.val.2 →
    det (row c) (row e) (row f) = 0 →
    ∃ m : ℕ, 0 < m ∧ n=3*m ∧
      (((e.val.1-c.val.1).val=m ∧ (f.val.1-c.val.1).val=2*m) ∨
        ((f.val.1-c.val.1).val=m ∧ (e.val.1-c.val.1).val=2*m)) ∧
      c.val.1+c.val.2=e.val.1+e.val.2 ∧ c.val.1+c.val.2=f.val.1+f.val.2

section

set_option maxHeartbeats 4500000 in
theorem main : H1 → H2 → OMA.R_oeis_a320422_R1.H2 := by
  intro h₁ h₂
  let cut (f : ℂ → ℝ) : Set ℂ := {z | f z=0}

  let wedge (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re

  let orient (p q r : ℂ) : ℝ := wedge (q-p) (r-p)

  let polar (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

  have polar_re (t : ℝ) : (polar t).re = Real.cos t :=
    Complex.exp_ofReal_mul_I_re t

  have polar_im (t : ℝ) : (polar t).im = Real.sin t :=
    Complex.exp_ofReal_mul_I_im t

  have polar_add (t u : ℝ) : polar (t+u) = polar t * polar u := by
    simp only [polar,Complex.ofReal_add,add_mul,Complex.exp_add]

  have polar_zero : polar 0 = 1 := by simp [polar]

  have polar_period (t : ℝ) : polar (t+2*Real.pi) = polar t := by
    rw [polar_add]
    simp [polar,Complex.exp_two_pi_mul_I]

  have polar_diff (t : ℝ) : polar (2*t) - 1 = ((2*Real.sin t : ℝ) : ℂ) * Complex.I * polar t := by
    apply Complex.ext
    · simp only [Complex.sub_re,polar_re,Complex.one_re,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
        sub_zero,zero_sub,zero_add,add_zero,polar_im,Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq t]
    · simp only [Complex.sub_im,polar_im,Complex.one_im,sub_zero,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
        sub_zero,zero_sub,zero_add,add_zero,polar_re,Real.sin_two_mul]

  have wedge_mul (u a b : ℂ) :
      wedge (u*a) (u*b) = (u.re^2+u.im^2)*wedge a b := by
    simp only [wedge,Complex.mul_re,Complex.mul_im]
    ring

  have wedge_scale (t u : ℝ) (a b : ℂ) :
      wedge ((t:ℂ)*a) ((u:ℂ)*b) = t*u*wedge a b := by
    simp only [wedge,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

  have wedge_polar (t u : ℝ) : wedge (polar t) (polar u) = Real.sin (u-t) := by
    simp only [wedge,polar_re,polar_im,Real.sin_sub]
    ring

  have orient_shift (p q r : ℂ) : orient p q r = orient q r p := by
    simp only [orient,wedge,Complex.sub_re,Complex.sub_im]
    ring

  have orient_swap (p q r : ℂ) : orient p q r = -orient p r q := by
    simp only [orient,wedge]
    ring

  have orient_rotate (t : ℝ) (p q r : ℂ) :
      orient (polar t*p) (polar t*q) (polar t*r) = orient p q r := by
    unfold orient
    rw [← mul_sub,← mul_sub,wedge_mul]
    rw [polar_re,polar_im,Real.cos_sq_add_sin_sq,one_mul]

  have orient_polar (t u : ℝ) :
      orient 1 (polar (2*t)) (polar (2*u)) =
        4 * Real.sin t * Real.sin u * Real.sin (u-t) := by
    unfold orient
    rw [polar_diff,polar_diff,mul_comm (((2 * Real.sin t : ℝ) : ℂ)) Complex.I,
      mul_comm (((2 * Real.sin u : ℝ) : ℂ)) Complex.I, mul_assoc, mul_assoc,
      wedge_mul]
    have hi : Complex.I.re ^ 2 + Complex.I.im ^ 2 = 1 := by norm_num
    rw [hi,one_mul,wedge_scale,wedge_polar]
    ring

  let angular (n i : ℕ) : ℝ := Real.pi * (i:ℝ) / n

  have vertex_polar (n i : ℕ) :
      OMA.S_oeis_a320422.vertex n i = polar (2 * angular n i) := by
    unfold OMA.S_oeis_a320422.vertex polar angular
    congr 1
    push_cast
    ring

  have vertex_add (n i j : ℕ) :
      OMA.S_oeis_a320422.vertex n (i+j) =
        OMA.S_oeis_a320422.vertex n i * OMA.S_oeis_a320422.vertex n j := by
    rw [vertex_polar,vertex_polar,vertex_polar,←polar_add]
    congr 1
    push_cast [angular]
    ring

  have vertex_period {n : ℕ} (hn : 0 < n) (i : ℕ) :
      OMA.S_oeis_a320422.vertex n (i+n) = OMA.S_oeis_a320422.vertex n i := by
    rw [vertex_add,vertex_polar n n]
    have h : angular n n = Real.pi := by
      unfold angular
      exact mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')
    rw [h,← add_zero (2*Real.pi)]
    have hp := polar_period 0
    rw [zero_add,polar_zero] at hp
    simpa [hp]

  have vertex_orient {n a b c : ℕ} (ab : a < b) (bc : b < c) (hc : c < a+n) :
      0 < orient (OMA.S_oeis_a320422.vertex n a) (OMA.S_oeis_a320422.vertex n b)
        (OMA.S_oeis_a320422.vertex n c) := by
    have hn : 0 < n := by omega
    obtain ⟨j,rfl⟩ : ∃ j, b=a+j := ⟨b-a,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ k, c=a+k := ⟨c-a,by omega⟩
    rw [vertex_add,vertex_add,vertex_polar n a, ← mul_one (polar (2*angular n a)),
      mul_one] -- The shared phase is removed using orient_rotate below.
    have eq := orient_rotate (2*angular n a) 1
      (OMA.S_oeis_a320422.vertex n j) (OMA.S_oeis_a320422.vertex n k)
    rw [mul_one] at eq
    rw [eq,vertex_polar,vertex_polar,orient_polar]
    have pos (r : ℕ) (hr : 0 < r) : 0 < angular n r := by
      unfold angular
      positivity
    have diff : angular n k - angular n j = angular n (k-j) := by
      unfold angular
      push_cast [Nat.cast_sub (show j ≤ k by omega)]
      ring
    have lt (r : ℕ) (hr : r < n) : angular n r < Real.pi := by
      unfold angular
      rw [div_lt_iff₀ (by exact_mod_cast hn)]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hr) Real.pi_pos
    rw [diff]
    exact mul_pos (mul_pos (mul_pos (by norm_num)
      (Real.sin_pos_of_pos_of_lt_pi (pos _ (by omega)) (lt _ (by omega))))
      (Real.sin_pos_of_pos_of_lt_pi (pos _ (by omega)) (lt _ (by omega))))
      (Real.sin_pos_of_pos_of_lt_pi (pos _ (by omega)) (lt _ (by omega)))

  have orient_combo (p q x y : ℂ) (a b : ℝ) (hab : a+b=1) :
      orient p q (a • x+b • y) = a*orient p q x+b*orient p q y := by
    simp only [orient,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im]
    linear_combination ((q.re-p.re)*p.im - (q.im-p.im)*p.re)*hab

  have orient_mid (p q x y : ℂ) :
      orient p q ((x+y)/2) = (orient p q x + orient p q y) / 2 := by
    have eq : (x+y)/2 = (1/2:ℝ) • x + (1/2:ℝ) • y := by
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
    rw [eq,orient_combo _ _ _ _ _ _ (by norm_num)]
    ring

  have orient_left_mid (p x y z : ℂ) :
      orient p ((x+y)/2) z = (orient p x z + orient p y z) / 2 := by
    rw [orient_swap,orient_mid,orient_swap p z x,orient_swap p z y]
    ring

  have orient_self_left (p q : ℂ) : orient p p q = 0 := by simp [orient,wedge]

  have orient_self_right (p q : ℂ) : orient p q p = 0 := by simp [orient,wedge]

  have orient_self (p q : ℂ) : orient p q q = 0 := by unfold orient wedge; ring

  have orient_displace (p q z : ℂ) (t : ℝ) :
      orient p q (z + (t : ℂ) * (Complex.I * (q-p))) =
        orient p q z + t * (((q-p).re)^2 + ((q-p).im)^2) := by
    simp only [orient,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    ring

  have line_crosses (p q : ℂ) (hne : p ≠ q) (D : Set ℂ) (op : IsOpen D)
      (hz : ∃ z ∈ D, orient p q z = 0) :
      (D ∩ {z | orient p q z < 0}).Nonempty ∧ (D ∩ {z | 0 < orient p q z}).Nonempty := by
    obtain ⟨z,hz,zero⟩ := hz
    obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp op z hz
    let t := e / (2 * (‖q-p‖+1))
    have hpos : 0 < t := by positivity
    have hnorm (s : ℝ) (hs : |s| = t) : z + (s:ℂ)*(Complex.I*(q-p)) ∈ Metric.ball z e := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_I,
        one_mul,Complex.norm_real,Real.norm_eq_abs,hs]
      dsimp [t]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (q-p)]
    have hlength : 0 < (q-p).re^2+(q-p).im^2 := by
      rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
    refine ⟨⟨z+((-t:ℝ):ℂ)*(Complex.I*(q-p)),hball (hnorm _ (by simp [abs_of_pos hpos])),?_⟩,
      ⟨z+(t:ℂ)*(Complex.I*(q-p)),hball (hnorm _ (abs_of_pos hpos)),?_⟩⟩
    · change orient _ _ _ < 0
      rw [orient_displace,zero,zero_add]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) hlength
    · change 0 < orient _ _ _
      rw [orient_displace,zero,zero_add]
      exact mul_pos hpos hlength

  let linePoint (p q : ℂ) (x : ℝ) : ℂ := p+(x:ℂ)*(q-p)

  have linePoint_orient (p q : ℂ) (t : ℝ) : orient p q (linePoint p q t) = 0 := by
    simp only [orient,linePoint,add_sub_cancel_left,wedge,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring

  have linePoint_exists {p q z : ℂ} (hne : p ≠ q) (hz : orient p q z = 0) :
      ∃ t, linePoint p q t = z := by
    have one (t : ℝ) : (linePoint p q t).re = p.re + t*(q.re-p.re) := by simp [linePoint,Complex.mul_re]
    have two (t : ℝ) : (linePoint p q t).im = p.im + t*(q.im-p.im) := by simp [linePoint,Complex.mul_im]
    simp only [orient,wedge,Complex.sub_re,Complex.sub_im] at hz
    by_cases h : q.re-p.re=0
    · have h' : q.im-p.im ≠ 0 := by
        intro z
        exact hne (Complex.ext (by linarith) (by linarith))
      refine ⟨(z.im-p.im)/(q.im-p.im), Complex.ext ?_ ?_⟩
      · rw [one,h,mul_zero,add_zero]
        have hzero : (q.im-p.im)*(z.re-p.re)=0 := by rwa [h,zero_mul,zero_sub,neg_eq_zero] at hz
        linarith [ (mul_eq_zero.mp hzero).resolve_left h' ]
      · rw [two,div_mul_cancel₀ _ h']
        ring
    · refine ⟨(z.re-p.re)/(q.re-p.re), Complex.ext ?_ ?_⟩
      · rw [one,div_mul_cancel₀ _ h]
        ring
      · rw [two]
        apply (eq_of_sub_eq_zero)
        field_simp
        linear_combination -hz

  have orient_param (p q a b : ℂ) (t : ℝ) :
      orient p q (linePoint a b t) = (1-t)*orient p q a + t*orient p q b := by
    unfold linePoint orient wedge
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

  have vertex_ne {n i j : ℕ} (hi : i<n) (hj : j<n) (hij : i ≠ j) :
      vertex n i ≠ vertex n j := by
    intro e
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have xlo : 0 ≤ (i:ℝ)/n := by positivity
    have ylo : 0 ≤ (j:ℝ)/n := by positivity
    have xhi : (i:ℝ)/n < 1 := (div_lt_iff₀ hn).mpr (by simpa using (show (i:ℝ)<n by exact_mod_cast hi))
    have yhi : (j:ℝ)/n < 1 := (div_lt_iff₀ hn).mpr (by simpa using (show (j:ℝ)<n by exact_mod_cast hj))
    rw [vertex_polar,vertex_polar] at e
    unfold polar angular at e
    obtain ⟨z,hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    have y := congrArg Complex.im hz
    simp [Complex.mul_im] at y
    have frac : (i:ℝ)/n=(j:ℝ)/n+z := by
      apply mul_left_cancel₀ (a:=2*Real.pi) (by positivity)
      linear_combination y
    have zlo : (-1:ℝ) < z := by linarith
    have zhi : (z:ℝ) < 1 := by linarith
    norm_cast at zlo zhi
    have hz0 : z=0 := by omega
    rw [hz0,Int.cast_zero,add_zero] at frac
    exact hij (by exact_mod_cast ((div_eq_div_iff hn.ne' hn.ne').mp frac |> fun eq => mul_right_cancel₀ hn.ne' eq))

  have vertex_mod (n i : ℕ) (hn : 0<n) : vertex n (i%n) = vertex n i := by
    have hp (a : ℕ) : ∀ k, vertex n (a+k*n) = vertex n a := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul,←add_assoc,vertex_period hn,ih]
    conv_rhs => rw [← Nat.mod_add_div i n, mul_comm n]
    exact (hp (i%n) (i/n)).symm

  have side_strict {n i j : ℕ} (hi : i<n) (hj : j<n)
      (h0 : j≠i) (h1 : j≠(i+1)%n) :
      0 < orient (vertex n i) (vertex n ((i+1)%n)) (vertex n j) := by
    have hn : 0<n := by omega
    rw [vertex_mod n _ hn]
    by_cases h : i ≤ j
    · have hj' : i+1 < j := by
        by_contra! b
        have e : j=i ∨ j=i+1 := by omega
        rcases e with e|e
        · exact h0 e
        · exact h1 (e.trans (Nat.mod_eq_of_lt (e ▸ hj)).symm)
      exact vertex_orient (by omega) hj' (by omega)
    · rw [← vertex_period hn j]
      apply vertex_orient (by omega)
      · by_contra! h'
        have eq : i+1=j+n := by omega
        have e : (i+1)%n=j := by rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
        exact h1 e.symm
      · omega

  let hull (n : ℕ) : Set ℂ := convexHull ℝ (range (fun k : Fin n => vertex n k.val))

  have vertex_hull {n i : ℕ} (hi : i<n) : vertex n i ∈ hull n :=
    subset_convexHull ℝ _ ⟨⟨i,hi⟩,rfl⟩

  have midpoint_hull {n i : ℕ} (hi : i<n) : edgeMidpoint n i ∈ hull n := by
    have eq : edgeMidpoint n i = (1/2:ℝ) • vertex n i + (1/2:ℝ) • vertex n ((i+1)%n) := by
      unfold edgeMidpoint
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
    rw [eq]
    exact (convex_convexHull ℝ _) (vertex_hull hi) (vertex_hull (Nat.mod_lt _ (by omega)))
      (by norm_num) (by norm_num) (by norm_num)

  have side_nonneg {n i : ℕ} (hi : i<n) :
      hull n ⊆ {z | 0 ≤ orient (vertex n i) (vertex n ((i+1)%n)) z} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      change 0 ≤ orient (vertex n i) (vertex n ((i+1)%n)) (vertex n j.val)
      by_cases h0 : j.val=i
      · rw [h0,orient_self_right]
      · by_cases h1 : j.val=(i+1)%n
        · rw [h1,orient_self]
        · exact (side_strict hi j.isLt h0 h1).le
    · intro x hx y hy a b ha hb hab
      change 0 ≤ orient _ _ _
      rw [orient_combo _ _ _ _ _ _ hab]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

  have side_ne {n i : ℕ} (hn : 3 ≤ n) (hi : i<n) :
      vertex n i ≠ vertex n ((i+1)%n) := by
    apply vertex_ne hi (Nat.mod_lt _ (by omega))
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · change i+1=n at h
      rw [h,Nat.mod_self]
      omega

  have interior_side {n i : ℕ} (hn : 3 ≤ n) (hi : i<n) {z : ℂ} (hz : z ∈ gonInterior n) :
      0 < orient (vertex n i) (vertex n ((i+1)%n)) z := by
    have hz' : 0 ≤ orient (vertex n i) (vertex n ((i+1)%n)) z :=
      side_nonneg hi (show z ∈ hull n from interior_subset hz)
    rcases hz'.eq_or_lt with h | h
    · obtain ⟨w,hw,hw'⟩ := (line_crosses _ _ (side_ne hn hi) (gonInterior n)
          isOpen_interior ⟨z,hz,h.symm⟩).1
      change orient _ _ _ < 0 at hw'
      exact False.elim ((not_lt_of_ge (side_nonneg hi (interior_subset hw))) hw')
    · exact h

  have midpoint_on_side (n i : ℕ) :
      orient (vertex n i) (vertex n ((i+1)%n)) (edgeMidpoint n i) = 0 := by
    rw [edgeMidpoint,orient_mid,orient_self,orient_self_right]
    ring

  have triangle_open_median {p q r : ℂ} (hne : orient p q r ≠ 0) {t : ℝ}
      (ht : 0<t) (htt : t<1) :
      linePoint p ((q+r)/2) t ∈ interior (convexHull ℝ ({p,q,r} : Set ℂ)) := by
    let u (z : ℂ) : ℝ := wedge (z-p) (r-p) / orient p q r
    let v (z : ℂ) : ℝ := wedge (q-p) (z-p) / orient p q r
    let D : Set ℂ := {z | 0<u z ∧ 0<v z ∧ u z + v z < 1}
    have hu : Continuous u := by unfold u wedge; fun_prop
    have hv : Continuous v := by unfold v wedge; fun_prop
    have op : IsOpen D :=
      (isOpen_lt continuous_const hu).inter ((isOpen_lt continuous_const hv).inter
        (isOpen_lt (hu.add hv) continuous_const))
    have rep (z : ℂ) :
        z = (1-u z-v z) • p + u z • q + v z • r := by
      have du : u z * orient p q r = wedge (z-p) (r-p) :=
        div_mul_cancel₀ _ hne
      have dv : v z * orient p q r = wedge (q-p) (z-p) :=
        div_mul_cancel₀ _ hne
      apply Complex.ext
      · apply mul_right_cancel₀ hne
        simp only [Complex.add_re,Complex.smul_re]
        simp only [add_mul,smul_eq_mul,sub_mul,one_mul] at *
        linear_combination (norm := skip) (p.re-q.re)*du+(p.re-r.re)*dv
        simp only [orient,wedge,Complex.sub_re,Complex.sub_im]
        ring
      · apply mul_right_cancel₀ hne
        simp only [Complex.add_im,Complex.smul_im]
        simp only [add_mul,smul_eq_mul,sub_mul,one_mul] at *
        linear_combination (norm := skip) (p.im-q.im)*du+(p.im-r.im)*dv
        simp only [orient,wedge,Complex.sub_re,Complex.sub_im]
        ring
    have sub : D ⊆ convexHull ℝ ({p,q,r} : Set ℂ) := by
      rintro z ⟨hz₁,hz₂,hz₃⟩
      have c1 (x : ℂ) (hx : x∈({p,q,r} : Set ℂ)) : x ∈ convexHull ℝ ({p,q,r} : Set ℂ) :=
        subset_convexHull ℝ _ hx
      have hc := convex_convexHull ℝ ({p,q,r} : Set ℂ)
      have w : (u z/(u z+v z)) • q + (v z/(u z+v z)) • r ∈
          convexHull ℝ ({p,q,r} : Set ℂ) := by
        apply hc (c1 q (by simp)) (c1 r (by simp)) (by positivity) (by positivity)
        rw [←add_div,div_self (by positivity)]
      have z' := hc (c1 p (by simp)) w (by linarith) (by positivity)
        (show 1-u z-v z+(u z+v z)=1 by ring)
      have hz : u z+v z ≠ 0 := by positivity
      simp only [smul_add,smul_smul,mul_div_cancel₀ _ hz] at z'
      rw [← add_assoc,← rep z] at z'
      exact z'
    have ds : D ⊆ interior (convexHull ℝ ({p,q,r} : Set ℂ)) := by
      rw [← op.interior_eq]
      exact interior_mono sub
    apply ds
    change 0 < u _ ∧ 0 < v _ ∧ u _ + v _ < 1
    have hh : u (linePoint p ((q+r)/2) t) = t/2 ∧
        v (linePoint p ((q+r)/2) t) = t/2 := by
      constructor <;> dsimp [u,v] <;> apply (div_eq_iff hne).mpr <;>
          simp [linePoint,orient,wedge,div_eq_mul_inv,Complex.add_re,Complex.sub_re,
            Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
            Complex.ofReal_im] <;> ring
    rw [hh.1,hh.2]
    constructor
    · positivity
    · constructor
      · positivity
      · linarith

  let Chord (n : ℕ) :=
    {p : Fin n × Fin n // p.1.val ≠ p.2.val ∧ p.1.val ≠ (p.2.val + 1) % n}

  let start {n : ℕ} (c : Chord n) : ℂ := vertex n c.val.1.val

  let finish {n : ℕ} (c : Chord n) : ℂ := edgeMidpoint n c.val.2.val

  have chord_orient {n : ℕ} (c : Chord n) :
      0 < orient (start c) (vertex n c.val.2.val) (vertex n ((c.val.2.val+1)%n)) := by
    rw [orient_shift]
    exact side_strict c.val.2.isLt c.val.1.isLt c.property.1 c.property.2

  have chord_ne {n : ℕ} (c : Chord n) : start c ≠ finish c := by
    intro h
    have s := chord_orient c
    rw [orient_shift, h, midpoint_on_side] at s
    exact (lt_irrefl _ s)

  let chordLine {n : ℕ} (c : Chord n) : ℂ → ℝ := orient (start c) (finish c)

  have chord_open {n : ℕ} (c : Chord n) {t : ℝ} (ht : t ∈ Ioo 0 1) :
      linePoint (start c) (finish c) t ∈ gonInterior n := by
    apply interior_mono (convexHull_mono ?_) (triangle_open_median (chord_orient c).ne' ht.1 ht.2)
    have hp := (show c.val.1.val < n from c.val.1.isLt)
    intro z hz
    rcases (show z=start c ∨ z=vertex n c.val.2.val ∨ z=vertex n ((c.val.2.val+1)%n) by
      simpa only [mem_insert_iff,mem_singleton_iff] using hz) with h|h|h
    · exact ⟨c.val.1,h.symm⟩
    · exact ⟨c.val.2,h.symm⟩
    · exact ⟨⟨_,Nat.mod_lt _ (by omega)⟩,h.symm⟩

  have chord_param_of_interior {n : ℕ} (hn : 3 ≤ n) (c : Chord n) {t : ℝ}
      (hz : linePoint (start c) (finish c) t ∈ gonInterior n) : t ∈ Ioo 0 1 := by
    have hs := interior_side hn c.val.1.isLt hz
    have hf := interior_side hn c.val.2.isLt hz
    rw [orient_param,orient_self_right, mul_zero,zero_add] at hs
    rw [orient_param,midpoint_on_side,mul_zero,add_zero] at hf
    have hs' := side_nonneg c.val.1.isLt (midpoint_hull c.val.2.isLt)
    have hf' := side_strict c.val.2.isLt c.val.1.isLt c.property.1 c.property.2
    change 0 ≤ orient _ _ _ at hs'
    constructor
    · by_contra! ht
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ht hs')) hs
    · by_contra! ht
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) hf'.le)) hf

  have linePoint_combo (p q : ℂ) (t : ℝ) : linePoint p q t = (1-t) • p+t • q := by
    simp only [linePoint,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring

  have chord_cut_iff_segment {n : ℕ} (hn : 3 ≤ n) (c : Chord n) {z : ℂ}
      (hz : z ∈ gonInterior n) : z ∈ cut (chordLine c) ↔ z ∈ segment ℝ (start c) (finish c) := by
    constructor
    · intro hl
      obtain ⟨t,rfl⟩ := linePoint_exists (chord_ne c) hl
      have ht := chord_param_of_interior hn c hz
      rw [linePoint_combo]
      exact ⟨1-t,t,sub_nonneg.mpr ht.2.le,ht.1.le,by ring,rfl⟩
    · rintro ⟨s,t,hs,ht,hst,rfl⟩
      change orient (start c) (finish c) _ = 0
      rw [orient_combo _ _ _ _ _ _ hst,orient_self,orient_self_right]
      ring

  have vertex_fin_add {n : ℕ} (i j : Fin n) :
      vertex n (i+j).val = vertex n i.val * vertex n j.val := by
    rw [Fin.val_add,vertex_mod n _ (Nat.zero_lt_of_lt i.isLt),vertex_add]

  have step_fin_val {n : ℕ} [NeZero n] (i : Fin n) :
      (i+1).val=(i.val+1)%n := by
    rw [Fin.val_add]
    change (i.val+(1%n))%n = _
    rw [Nat.add_mod_mod]

  have midpoint_fin_add {n : ℕ} [NeZero n] (i j : Fin n) :
      edgeMidpoint n (i+j).val = vertex n i.val * edgeMidpoint n j.val := by
    unfold edgeMidpoint
    rw [←step_fin_val,←step_fin_val,add_assoc,vertex_fin_add,vertex_fin_add]
    ring

  have orient_fin_rotate {n : ℕ} [NeZero n] (i : Fin n) (p q r : ℂ) :
      orient (vertex n i.val * p) (vertex n i.val * q) (vertex n i.val * r) =
        orient p q r := by
    rw [vertex_polar,orient_rotate]

  have legal_offset {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i k : Fin n) :
      i.val ≠ k.val ∧ i.val ≠ (k.val+1)%n ↔ 0 < (k-i).val ∧ (k-i).val+1<n := by
    rw [←step_fin_val]
    simp only [ne_eq,Fin.val_inj]
    have h0 : i = k ↔ (k-i).val=0 := by
      rw [←(show (0 : Fin n).val = 0 from rfl), Fin.val_inj,sub_eq_zero,eq_comm]
    have h1 : i = k+1 ↔ (k-i).val+1 = n := by
      have e : i=k+1 ↔ (k-i)+1=0 := by
        constructor <;> intro h
        · rw [h]; abel
        · calc i = i+((k-i)+1) := by rw [h,add_zero]
               _ = k+1 := by abel
      rw [e,←Fin.val_inj,step_fin_val]
      change ((k-i).val+1)%n = 0 ↔ _
      have h := (k-i).isLt
      rcases lt_or_eq_of_le (show (k-i).val+1≤n by omega) with hb|hb
      · rw [Nat.mod_eq_of_lt hb]
        omega
      · simp [hb]
    rw [h0,h1]
    have h := (k-i).isLt
    omega

  have vertex_zero_sign {n k j : ℕ} (hk : 0<k) (hk' : k+1<n)
      (hj : j<n) : let w := orient (vertex n 0) (edgeMidpoint n k) (vertex n j)
        (w = 0 ↔ j=0) ∧ (0<w ↔ k<j) ∧ (w<0 ↔ 0<j ∧ j≤k) := by
    dsimp
    by_cases h0 : j=0
    · subst j
      simp [orient_self_right]
    have npos : 0<n := by omega
    have mid : orient (vertex n 0) (edgeMidpoint n k) (vertex n j) =
        (orient (vertex n 0) (vertex n k) (vertex n j) +
          orient (vertex n 0) (vertex n (k+1)) (vertex n j))/2 := by
      rw [edgeMidpoint,vertex_mod _ _ npos,orient_left_mid]
    rcases lt_or_ge k j with h|h
    · have hp := vertex_orient (n:=n) hk h (by omega)
      have hw : 0 ≤ orient (vertex n 0) (vertex n (k+1)) (vertex n j) := by
        rcases lt_or_eq_of_le (show k+1≤j by omega) with hlt|he
        · exact (vertex_orient (by omega) hlt (by omega)).le
        · rw [he,orient_self]
      have s : 0 < orient (vertex n 0) (edgeMidpoint n k) (vertex n j) := by rw [mid]; linarith
      simp [s,s.ne',not_lt_of_ge s.le,h,not_le_of_gt h,h0]
    · have hw : orient (vertex n 0) (vertex n k) (vertex n j) ≤ 0 := by
        rcases lt_or_eq_of_le h with hlt|he
        · have hp := vertex_orient (n:=n) (a:=0) (by omega) hlt (by omega)
          rw [orient_swap]
          linarith
        · rw [he,orient_self]
      have hp := vertex_orient (n:=n) (a:=0) (show 0<j by omega) (show j<k+1 by omega) (by omega)
      have s : orient (vertex n 0) (edgeMidpoint n k) (vertex n j) < 0 := by
        rw [mid,orient_swap (vertex n 0) (vertex n (k+1))]
        linarith
      simp [s,s.ne,not_lt_of_ge s.le,h,not_lt_of_ge h,h0,show 0<j by omega]

  have midpoint_zero_sign {n k l : ℕ} (hk : 0<k) (hk' : k+1<n)
      (hl : l<n) : let w := orient (vertex n 0) (edgeMidpoint n k) (edgeMidpoint n l)
        (w = 0 ↔ l=k) ∧ (0<w ↔ k<l) ∧ (w<0 ↔ l<k) := by
    dsimp
    by_cases h0 : l=k
    · subst l
      simp [orient_self]
    have npos : 0<n := by omega
    have mid : orient (vertex n 0) (edgeMidpoint n k) (edgeMidpoint n l) =
        (orient (vertex n 0) (edgeMidpoint n k) (vertex n l) +
          orient (vertex n 0) (edgeMidpoint n k) (vertex n ((l+1)%n)))/2 := by
      exact orient_mid _ _ _ _
    rcases lt_or_gt_of_ne h0 with h|h
    · have hp : orient (vertex n 0) (edgeMidpoint n k) (vertex n l) ≤ 0 := by
        by_cases hl0 : l=0
        · rw [hl0,orient_self_right]
        · exact ((vertex_zero_sign hk hk' hl).2.2.mpr ⟨by omega,h.le⟩).le
      have hw : orient (vertex n 0) (edgeMidpoint n k) (vertex n ((l+1)%n)) < 0 := by
        rw [Nat.mod_eq_of_lt (show l+1<n by omega)]
        exact (vertex_zero_sign hk hk' (by omega)).2.2.mpr ⟨by omega,by omega⟩
      have s : orient (vertex n 0) (edgeMidpoint n k) (edgeMidpoint n l) < 0 := by rw [mid]; linarith
      simp [s,s.ne,not_lt_of_ge s.le,h,not_lt_of_ge h.le,h0]
    · have hp := (vertex_zero_sign hk hk' hl).2.1.mpr h
      have hw : 0 ≤ orient (vertex n 0) (edgeMidpoint n k) (vertex n ((l+1)%n)) := by
        rcases lt_or_eq_of_le (show l+1≤n by omega) with hlt|he
        · rw [Nat.mod_eq_of_lt hlt]
          exact ((vertex_zero_sign hk hk' hlt).2.1.mpr (by omega)).le
        · rw [he,Nat.mod_self,orient_self_right]
      have s : 0 < orient (vertex n 0) (edgeMidpoint n k) (edgeMidpoint n l) := by rw [mid]; linarith
      simp [s,s.ne',not_lt_of_ge s.le,h,not_lt_of_ge h.le,h0]

  have vertex_sign {n : ℕ} [NeZero n] (hn : 3≤n) (c : Chord n) (j : Fin n) :
      let i := c.val.1
      let k := c.val.2
      let w := orient (start c) (finish c) (vertex n j.val)
      (w = 0 ↔ j=i) ∧ (0<w ↔ (k-i).val<(j-i).val) ∧
        (w<0 ↔ 0<(j-i).val ∧ (j-i).val≤(k-i).val) := by
    dsimp
    obtain ⟨h0,h1⟩ := (legal_offset hn _ _).mp c.property
    have hs := vertex_zero_sign h0 h1 (j-c.val.1).isLt
    have rot := orient_fin_rotate c.val.1 (vertex n (0:Fin n).val)
      (edgeMidpoint n (c.val.2-c.val.1).val) (vertex n (j-c.val.1).val)
    simp only [←vertex_fin_add,←midpoint_fin_add,add_comm c.val.1,zero_add,sub_add_cancel] at rot
    rw [rot]
    dsimp at hs
    have equ : (j-c.val.1).val=0 ↔ j=c.val.1 := by
      rw [←(show (0:Fin n).val=0 from rfl),Fin.val_inj,sub_eq_zero]
    rwa [equ] at hs

  have midpoint_sign {n : ℕ} [NeZero n] (hn : 3≤n) (c : Chord n) (l : Fin n) :
      let i := c.val.1
      let k := c.val.2
      let w := orient (start c) (finish c) (edgeMidpoint n l.val)
      (w = 0 ↔ l=k) ∧ (0<w ↔ (k-i).val<(l-i).val) ∧ (w<0 ↔ (l-i).val<(k-i).val) := by
    dsimp
    obtain ⟨h0,h1⟩ := (legal_offset hn _ _).mp c.property
    have hs := midpoint_zero_sign h0 h1 (l-c.val.1).isLt
    have rot := orient_fin_rotate c.val.1 (vertex n (0:Fin n).val)
      (edgeMidpoint n (c.val.2-c.val.1).val) (edgeMidpoint n (l-c.val.1).val)
    simp only [←vertex_fin_add,←midpoint_fin_add,add_comm c.val.1,zero_add,sub_add_cancel] at rot
    rw [rot]
    dsimp at hs
    have equ : (l-c.val.1).val=(c.val.2-c.val.1).val ↔ l=c.val.2 := by
      rw [Fin.val_inj,sub_left_inj]
    rwa [equ] at hs

  let CrossAt {n : ℕ} (c e : Chord n) (z : ℂ) : Prop :=
    z ∈ gonInterior n ∧ z ∈ cut (chordLine c) ∧ z ∈ cut (chordLine e)

  let Cross {n : ℕ} (c e : Chord n) : Prop := c ≠ e ∧ ∃ z, CrossAt c e z

  have chord_of_collinear {n : ℕ} [NeZero n] (hn : 3≤n) {c e : Chord n}
      (h₁ : orient (start c) (finish c) (start e)=0)
      (h₂ : orient (start c) (finish c) (finish e)=0) : e=c := by
    apply Subtype.ext (Prod.ext ((vertex_sign hn c e.val.1).1.mp h₁)
      ((midpoint_sign hn c e.val.2).1.mp h₂))

  have crossAt_unique {n : ℕ} [NeZero n] (hn : 3≤n) {c e : Chord n} (hne : c≠e)
      {z w : ℂ} (hz : CrossAt c e z) (hw : CrossAt c e w) : z=w := by
    obtain ⟨s,hs⟩ := linePoint_exists (chord_ne e) hz.2.2
    obtain ⟨t,ht⟩ := linePoint_exists (chord_ne e) hw.2.2
    by_contra! neq
    have nst : s-t ≠ 0 := by
      intro e
      have ee : s=t := sub_eq_zero.mp e
      exact neq (hs.symm.trans (ee ▸ ht))
    have A : (1-s)*orient (start c) (finish c) (start e) +
        s*orient (start c) (finish c) (finish e)=0 := by
      rw [←orient_param,hs]
      exact hz.2.1
    have B : (1-t)*orient (start c) (finish c) (start e) +
        t*orient (start c) (finish c) (finish e)=0 := by
      rw [←orient_param,ht]
      exact hw.2.1
    have x : (s-t)*(orient (start c) (finish c) (start e) -
        orient (start c) (finish c) (finish e))=0 := by linear_combination B-A
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_left nst)
    rw [←eq] at A
    have z₁ : orient (start c) (finish c) (start e)=0 := by linear_combination A
    exact hne (chord_of_collinear hn z₁ (eq ▸ z₁)).symm

  have affine_sign {A B t : ℝ} (ht : 0<t) (ht' : t<1)
      (h : (1-t)*A+t*B=0) (hn : A≠0 ∨ B≠0) :
      (0<A ∧ B<0) ∨ (A<0 ∧ 0<B) := by
    have ht₁ : 0 < 1-t := by linarith
    rcases lt_trichotomy A 0 with hA|hA|hA
    · right
      refine ⟨hA,?_⟩
      by_contra! hB
      linarith [mul_neg_of_pos_of_neg ht₁ hA,mul_nonpos_of_nonneg_of_nonpos ht.le hB]
    · subst A
      simp only [ne_eq,not_true_eq_false,false_or] at hn
      simp only [mul_zero,zero_add] at h
      exact False.elim (hn ((mul_eq_zero.mp h).resolve_left ht.ne'))
    · left
      refine ⟨hA,?_⟩
      by_contra! hB
      linarith [mul_pos ht₁ hA,mul_nonneg ht.le hB]

  have affine_zero {A B : ℝ} (h : (0<A ∧ B<0) ∨ (A<0 ∧ 0<B)) :
      ∃ t ∈ Ioo (0:ℝ) 1, (1-t)*A+t*B=0 := by
    have neg_pos (a b : ℝ) (ha : a<0) (hb : 0<b) :
        ∃ t ∈ Ioo (0:ℝ) 1, (1-t)*a+t*b=0 := by
      have pos : 0 < b-a := by linarith
      refine ⟨-a/(b-a),⟨div_pos (neg_pos.mpr ha) pos, (div_lt_one pos).mpr (by linarith)⟩,?_⟩
      field_simp
      ring
    rcases h with ⟨hA,hB⟩|⟨hA,hB⟩
    · obtain ⟨s,hs,he⟩ := neg_pos B A hB hA
      refine ⟨1-s,⟨by linarith [hs.2], by linarith [hs.1]⟩,?_⟩
      linear_combination he
    · exact neg_pos A B hA hB

  let Forward {n : ℕ} (c e : Chord n) : Prop :=
    (e.val.2-c.val.1).val < (c.val.2-c.val.1).val ∧
    (c.val.2-c.val.1).val < (e.val.1-c.val.1).val

  let Reverse {n : ℕ} (c e : Chord n) : Prop :=
    0 < (e.val.1-c.val.1).val ∧
    (e.val.1-c.val.1).val ≤ (c.val.2-c.val.1).val ∧
    (c.val.2-c.val.1).val < (e.val.2-c.val.1).val

  have cross_iff_orientation {n : ℕ} [NeZero n] (hn : 3≤n) (c e : Chord n) :
      Cross c e ↔ Forward c e ∨ Reverse c e := by
    let A := orient (start c) (finish c) (start e)
    let B := orient (start c) (finish c) (finish e)
    have sign : Cross c e ↔ (0<A ∧ B<0) ∨ (A<0 ∧ 0<B) := by
      constructor
      · rintro ⟨hne,z,hz,hc,he⟩
        obtain ⟨t,ht⟩ := linePoint_exists (chord_ne e) he
        have hJ := chord_param_of_interior hn e (ht ▸ hz)
        apply affine_sign hJ.1 hJ.2
        · rw [←orient_param,ht]
          exact hc
        · by_contra! hz
          exact hne (chord_of_collinear hn hz.1 hz.2).symm
      · intro h
        have hne : c≠e := by
          intro e'
          subst e
          rcases h with h|h <;> have he : A=0 := orient_self_right _ _ <;> linarith
        obtain ⟨t,ht,he⟩ := affine_zero h
        refine ⟨hne,linePoint (start e) (finish e) t,chord_open e ht,?_,linePoint_orient _ _ _⟩
        change orient _ _ _=0
        rw [orient_param]
        exact he
    rw [sign]
    dsimp [A,B]
    rw [(vertex_sign hn c e.val.1).2.1,(vertex_sign hn c e.val.1).2.2,
      (midpoint_sign hn c e.val.2).2.1,(midpoint_sign hn c e.val.2).2.2]
    unfold Forward Reverse
    tauto

  let CrossPair (n : ℕ) := {p : Chord n × Chord n // Cross p.1 p.2}

  let crossPoint {n : ℕ} (p : CrossPair n) : ℂ :=
    Classical.choose p.property.2

  have crossPoint_spec {n : ℕ} (p : CrossPair n) :
      CrossAt p.val.1 p.val.2 (crossPoint p) := Classical.choose_spec p.property.2

  let incidence (n : ℕ) (z : ℂ) : Finset (Chord n) :=
    Finset.univ.filter (fun c => z ∈ cut (chordLine c))

  have mem_incidence {n : ℕ} {z : ℂ} {c : Chord n} :
      c ∈ incidence n z ↔ z ∈ cut (chordLine c) := by simp [incidence]

  let codeIncidence (n : ℕ) (z : ℂ) : Finset (ℕ × ℕ) :=
    ((Finset.range n).product (Finset.range n)).filter (fun ij =>
      ij.1 ≠ ij.2 ∧ ij.1 ≠ (ij.2+1)%n ∧ z∈segment ℝ (vertex n ij.1) (edgeMidpoint n ij.2))

  have incidence_exact {n : ℕ} (hn : 3≤n) {z : ℂ} (hz : z∈gonInterior n) :
      (incidence n z).card = (codeIncidence n z).card := by
    apply Finset.card_bij (fun c _ => (c.val.1.val,c.val.2.val))
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr c.val.1.isLt,Finset.mem_range.mpr c.val.2.isLt⟩,
        c.property.1,c.property.2,(chord_cut_iff_segment hn c hz).mp (mem_incidence.mp hc)⟩
    · intro c hc e he eq
      apply Subtype.ext
      exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
    · intro p hp
      obtain ⟨hmem,h₁,h₂,hseg⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hmem
      let c : Chord n := ⟨(⟨p.1,Finset.mem_range.mp hi⟩,⟨p.2,Finset.mem_range.mp hj⟩),h₁,h₂⟩
      exact ⟨c,mem_incidence.mpr ((chord_cut_iff_segment hn c hz).mpr hseg),rfl⟩

  let OddFin (k : ℕ) := Fin (2*k+1)

  let OddChord (k : ℕ) := Chord (2*k+1)

  let halfFin (k : ℕ) : OddFin k := ⟨k,by omega⟩

  let isAxis {k : ℕ} (c : OddChord k) : Prop :=
    c.val.2 = halfFin k+c.val.1

  let axisChord {k : ℕ} (hk : 0<k) (i : OddFin k) : OddChord k :=
    ⟨(i,halfFin k+i),(legal_offset (by omega) _ _).mpr (by
      rw [add_sub_cancel_right]
      exact ⟨hk,by change k+1<2*k+1; omega⟩)⟩

  have axisChord_axis {k : ℕ} (hk : 0<k) (i : OddFin k) : isAxis (axisChord hk i) := rfl

  have axisChord_inj {k : ℕ} (hk : 0<k) : Function.Injective (axisChord hk) :=
    fun _ _ he => congrArg (fun c : OddChord k => c.val.1) he

  have axis_eq {k : ℕ} (hk : 0<k) {c : OddChord k} (hc : isAxis c) :
      axisChord hk c.val.1 = c :=
    Subtype.ext (Prod.ext rfl hc.symm)

  have vertex_zero (n : ℕ) : vertex n 0=1 := by simp [vertex]

  have vertex_mul_conj (n i : ℕ) : vertex n i * conj (vertex n i)=1 := by
    rw [vertex_polar,Complex.mul_conj]
    rw [Complex.normSq_apply,polar_re,polar_im,←pow_two,←pow_two,Real.cos_sq_add_sin_sq,Complex.ofReal_one]

  have vertex_fin_neg {n : ℕ} [NeZero n] (i : Fin n) :
      vertex n (-i).val = conj (vertex n i.val) := by
    have eq := vertex_fin_add i (-i)
    rw [add_neg_cancel,Fin.val_zero,vertex_zero] at eq
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (eq.symm.trans (vertex_mul_conj n i.val).symm)

  have midpoint_fin_neg {n : ℕ} [NeZero n] (j : Fin n) :
      edgeMidpoint n (-j-1).val = conj (edgeMidpoint n j.val) := by
    have e₁ : -j-1=-(j+1) := by abel
    have e₂ : -j-1+1 = -j := sub_add_cancel _ _
    unfold edgeMidpoint
    rw [←step_fin_val,←step_fin_val,e₂,e₁,vertex_fin_neg,vertex_fin_neg,map_div₀,map_add,map_ofNat]
    rw [add_comm]

  have half_reflect (k : ℕ) : -halfFin k-1 = halfFin k := by
    have h : halfFin k+halfFin k+1=0 := by
      apply Fin.ext
      change ((k+k)%(2*k+1) + 1%(2*k+1))%(2*k+1) = 0
      rw [Nat.mod_eq_of_lt (show k+k<2*k+1 by omega)]
      change (k+k+1%(2*k+1))%(2*k+1) = 0
      rw [Nat.add_mod_mod]
      rw [show k+k+1=2*k+1 by omega,Nat.mod_self]
    calc
      -halfFin k-1 = halfFin k-(halfFin k+halfFin k+1) := by abel
      _ = halfFin k := by rw [h,sub_zero]

  have axis_mid_real (k : ℕ) :
      ((edgeMidpoint (2*k+1) k).re : ℂ) = edgeMidpoint (2*k+1) k := by
    apply Complex.conj_eq_iff_re.mp
    have h := midpoint_fin_neg (halfFin k)
    rw [half_reflect] at h
    exact h.symm

  have axis_mid_neg {k : ℕ} (hk : 0<k) :
      (edgeMidpoint (2*k+1) k).re<0 := by
    have eq : edgeMidpoint (2*k+1) k =
        (vertex (2*k+1) k + conj (vertex (2*k+1) k))/2 := by
      unfold edgeMidpoint
      have e : (halfFin k+1) = -halfFin k := by
        calc
          halfFin k+1 = -(-halfFin k-1) := by abel
          _ = -halfFin k := by rw [half_reflect]
      have hv : vertex (2*k+1) ((k+1)%(2*k+1)) = conj (vertex (2*k+1) k) := by
        calc
          _ = vertex (2*k+1) (halfFin k+1).val := congrArg (vertex _) (step_fin_val (halfFin k)).symm
          _ = _ := by rw [e,vertex_fin_neg] <;> rfl
      rw [hv]
    have re_eq : (edgeMidpoint (2*k+1) k).re = (vertex (2*k+1) k).re := by
      rw [eq]
      norm_num [Complex.div_re,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    rw [re_eq,vertex_polar,polar_re]
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · unfold angular
      have h : (0:ℝ) < (2*k+1:ℕ) := by exact_mod_cast (show 0<2*k+1 by omega)
      rw [← mul_div_assoc,lt_div_iff₀ h]
      push_cast
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [mul_pos Real.pi_pos (show 0<(k:ℝ)-1/2 by linarith)]
    · unfold angular
      have h : (0:ℝ) < (2*k+1:ℕ) := by exact_mod_cast (show 0<2*k+1 by omega)
      rw [← mul_div_assoc,div_lt_iff₀ h]
      push_cast
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [mul_pos Real.pi_pos (show 0<(k:ℝ)+3/2 by linarith)]

  have linePoint_mul (r p q : ℂ) (t : ℝ) :
      linePoint (r*p) (r*q) t = r*linePoint p q t := by simp only [linePoint]; ring

  have linePoint_conj (p q : ℂ) (t : ℝ) :
      conj (linePoint p q t) = linePoint (conj p) (conj q) t := by
    simp [linePoint]

  have axis_param_zero {k : ℕ} (hk : 0<k) (i : OddFin k) :
      ∃ t ∈ Ioo (0:ℝ) 1, linePoint (start (axisChord hk i)) (finish (axisChord hk i)) t=0 := by
    let m := (edgeMidpoint (2*k+1) k).re
    have hm : m<0 := axis_mid_neg hk
    let t := 1/(1-m)
    have hp : 0<1-m := by linarith
    have ht : t∈Ioo (0:ℝ) 1 := ⟨by dsimp [t]; positivity,(div_lt_one hp).mpr (by linarith)⟩
    refine ⟨t,ht,?_⟩
    have s : start (axisChord hk i) = vertex (2*k+1) i.val*1 := by rw [mul_one] <;> rfl
    have e : finish (axisChord hk i) = vertex (2*k+1) i.val*(m:ℂ) := by
      change edgeMidpoint (2*k+1) (halfFin k+i).val = _
      calc
        _ = vertex (2*k+1) i.val*edgeMidpoint (2*k+1) k := by
          rw [add_comm (halfFin k) i]
          exact midpoint_fin_add i (halfFin k)
        _ = _ := congrArg (fun a : ℂ => vertex (2*k+1) i.val*a) (axis_mid_real k).symm
    rw [s,e,linePoint_mul]
    have zero : linePoint 1 (m:ℂ) t=0 := by
      have h : 1+t*(m-1)=0 := by dsimp [t]; field_simp; ring
      unfold linePoint
      exact_mod_cast h
    rw [zero,mul_zero]

  have axis_center {k : ℕ} (hk : 0<k) (i : OddFin k) :
      0 ∈ cut (chordLine (axisChord hk i)) := by
    obtain ⟨t,_,ht⟩ := axis_param_zero hk i
    rw [← ht]
    exact linePoint_orient _ _ _

  have center_interior {k : ℕ} (hk : 0<k) : (0:ℂ) ∈ gonInterior (2*k+1) := by
    obtain ⟨t,ht,e⟩ := axis_param_zero hk 0
    rw [← e]
    exact chord_open (axisChord hk 0) ht

  have axis_iff_center {k : ℕ} (hk : 0<k) (c : OddChord k) :
      isAxis c ↔ 0∈cut (chordLine c) := by
    constructor
    · intro hc
      rw [←axis_eq hk hc]
      exact axis_center hk _
    · intro hc
      let i := c.val.1
      let ax := axisChord hk i
      obtain ⟨t,ht,zt⟩ := axis_param_zero hk i
      change orient (start c) (finish c) 0=0 at hc
      rw [←zt,orient_param] at hc
      change (1-t)*orient (start c) (finish c) (start c)+
        t*orient (start c) (finish c) (finish ax)=0 at hc
      rw [orient_self_right,mul_zero,zero_add] at hc
      have e := (mul_eq_zero.mp hc).resolve_left ht.1.ne'
      have ym : orient (start ax) (finish ax) (finish c)=0 := by
        rw [orient_swap]
        change -orient (start c) (finish c) (finish ax)=0
        rw [e,neg_zero]
      exact (midpoint_sign (by omega) ax c.val.2).1.mp ym

  let reflectIdx {k : ℕ} (i j : OddFin k) : OddFin k := i-(j-i)

  let reflectEdge {k : ℕ} (i j : OddFin k) : OddFin k := i-(j-i)-1

  let reflectChord {k : ℕ} (i : OddFin k) (c : OddChord k) : OddChord k :=
    ⟨(reflectIdx i c.val.1,reflectEdge i c.val.2),by
      have h₁ : c.val.1≠c.val.2 := fun h => c.property.1 (congrArg Fin.val h)
      have h₂ : c.val.1≠c.val.2+1 := fun h => c.property.2 (by rw [h,step_fin_val])
      rw [←step_fin_val]
      simp only [ne_eq,Fin.val_inj]
      constructor
      · intro e
        apply h₂
        unfold reflectIdx reflectEdge at e
        calc
          c.val.1 = (i+i)-(i-(c.val.1-i)) := by abel
          _ = _ := (congrArg (fun j : OddFin k => i+i-j) e).trans (by abel)
      · intro e
        apply h₁
        unfold reflectIdx reflectEdge at e
        calc
          c.val.1 = (i+i)-(i-(c.val.1-i)) := by abel
          _ = _ := (congrArg (fun j : OddFin k => i+i-j) e).trans (by abel)⟩

  let reflectPoint {k : ℕ} (i : OddFin k) (z : ℂ) : ℂ :=
    vertex (2*k+1) i.val*conj (vertex (2*k+1) (-i).val*z)

  have reflect_start {k : ℕ} (i : OddFin k) (c : OddChord k) :
      reflectPoint i (start c)=start (reflectChord i c) := by
    change _ = vertex (2*k+1) (i-(c.val.1-i)).val
    unfold reflectPoint
    change vertex (2*k+1) i.val*conj (vertex (2*k+1) (-i).val * vertex (2*k+1) c.val.1.val)=_
    rw [←vertex_fin_add,←vertex_fin_neg,←vertex_fin_add]
    exact congrArg (fun j : OddFin k => vertex (2*k+1) j.val) (by abel)

  have reflect_finish {k : ℕ} (i : OddFin k) (c : OddChord k) :
      reflectPoint i (finish c)=finish (reflectChord i c) := by
    change _ = edgeMidpoint (2*k+1) (i-(c.val.2-i)-1).val
    unfold reflectPoint
    change vertex (2*k+1) i.val*conj (vertex (2*k+1) (-i).val * edgeMidpoint (2*k+1) c.val.2.val)=_
    rw [←midpoint_fin_add,←midpoint_fin_neg,←midpoint_fin_add]
    exact congrArg (fun j : OddFin k => edgeMidpoint (2*k+1) j.val) (by abel)

  have reflect_linePoint {k : ℕ} (i : OddFin k) (p q : ℂ) (t : ℝ) :
      reflectPoint i (linePoint p q t) =
        linePoint (reflectPoint i p) (reflectPoint i q) t := by
    simp only [reflectPoint,←linePoint_mul,linePoint_conj]

  have reflect_axis_points {k : ℕ} (hk : 0<k) (i : OddFin k) {z : ℂ}
      (hz : z∈cut (chordLine (axisChord hk i))) : reflectPoint i z=z := by
    obtain ⟨t,rfl⟩ := linePoint_exists (chord_ne (axisChord hk i)) hz
    have hc : reflectChord i (axisChord hk i)=axisChord hk i := by
      apply Subtype.ext
      change (i-(i-i),i-(halfFin k+i-i)-1)=(i,halfFin k+i)
      apply Prod.ext
      · simp
      · change i-(halfFin k+i-i)-1=halfFin k+i
        rw [add_sub_cancel_right,show i-halfFin k-1=i+(-halfFin k-1) by abel,half_reflect,add_comm]
    rw [reflect_linePoint,reflect_start,reflect_finish,hc]

  have reflect_incident {k : ℕ} (hk : 0<k) (i : OddFin k) (c : OddChord k) {z : ℂ}
      (ha : z∈cut (chordLine (axisChord hk i))) (hc : z∈cut (chordLine c)) :
      z∈cut (chordLine (reflectChord i c)) := by
    obtain ⟨t,ht⟩ := linePoint_exists (chord_ne c) hc
    have hr := reflect_axis_points hk i ha
    rw [←ht,reflect_linePoint,reflect_start,reflect_finish] at hr
    rw [←ht,←hr]
    exact linePoint_orient _ _ _

  let reverseEquilateral {n : ℕ} (c e f : Chord n) : Prop :=
    ∃ m : ℕ, 0 < m ∧ n = 3*m ∧
    (((e.val.1-c.val.1).val=m ∧ (f.val.1-c.val.1).val=2*m) ∨
      ((f.val.1-c.val.1).val=m ∧ (e.val.1-c.val.1).val=2*m)) ∧
    c.val.1+c.val.2=e.val.1+e.val.2 ∧ c.val.1+c.val.2=f.val.1+f.val.2

  have reverseEquilateral_noCross {n : ℕ} [NeZero n] (hn : 3≤n) {c e f : Chord n}
      (heq : reverseEquilateral c e f) (he : Cross c e) (hf : Cross c f) : False := by
    obtain ⟨m,hm,hnm,horder,hs,ht⟩ := heq
    have helper (e f : Chord n)
        (he : Cross c e) (hf : Cross c f)
        (h₁ : (e.val.1-c.val.1).val=m) (h₂ : (f.val.1-c.val.1).val=2*m)
        (hs : c.val.1+c.val.2=e.val.1+e.val.2)
        (ht : c.val.1+c.val.2=f.val.1+f.val.2) : False := by
      let x := c.val.2-c.val.1
      let u := e.val.1-c.val.1
      let v := f.val.1-c.val.1
      have es : e.val.2-c.val.1 = x-u := by
        have hs' : e.val.2 = c.val.1+c.val.2-e.val.1 := by rw [hs]; abel
        rw [hs']; dsimp [x,u]; abel
      have et : f.val.2-c.val.1 = x-v := by
        have ht' : f.val.2 = c.val.1+c.val.2-f.val.1 := by rw [ht]; abel
        rw [ht']; dsimp [x,v]; abel
      have ee := Fin.intCast_val_sub_eq_sub_add_ite x u
      have ef := Fin.intCast_val_sub_eq_sub_add_ite x v
      simp only [Fin.le_iff_val_le_val] at ee ef
      change u.val=m at h₁
      change v.val=2*m at h₂
      rw [h₁] at ee
      rw [h₂] at ef
      have hc₁ := (cross_iff_orientation hn c e).mp he
      have hc₂ := (cross_iff_orientation hn c f).mp hf
      unfold Forward Reverse at hc₁ hc₂
      simp only [es,et,←show x.val=(c.val.2-c.val.1).val from rfl,h₁,h₂] at hc₁ hc₂
      have hx := x.isLt
      by_cases hm₁ : m≤x.val
      · by_cases hm₂ : 2*m≤x.val
        · rw [if_pos hm₁] at ee
          omega
        · rw [if_neg hm₂] at ef
          omega
      · rw [if_neg hm₁] at ee
        omega
    rcases horder with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact helper e f he hf h₁ h₂ hs ht
    · exact helper f e hf he h₁ h₂ ht hs

  let projectiveRow (p q : ℂ) : ℂ × ℂ × ℂ :=
    (conj p-conj q,q-p,p*conj q-conj p*q)

  let projectiveDet (u v w : ℂ × ℂ × ℂ) : ℂ :=
    u.1*(v.2.1*w.2.2-v.2.2*w.2.1) +
    u.2.1*(v.2.2*w.1-v.1*w.2.2) +
    u.2.2*(v.1*w.2.1-v.2.1*w.1)

  let projectiveValue (u : ℂ × ℂ × ℂ) (z : ℂ) : ℂ :=
    u.1*z+u.2.1*conj z+u.2.2

  have projectiveValue_orient (p q z : ℂ) :
      projectiveValue (projectiveRow p q) z = (-2:ℂ)*Complex.I*(orient p q z) := by
    apply Complex.ext <;>
      simp only [projectiveValue,projectiveRow,orient,wedge,
        Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im] <;> norm_num <;> ring

  have projectiveDet_zero (u v w : ℂ × ℂ × ℂ) (z : ℂ)
      (hu : projectiveValue u z=0) (hv : projectiveValue v z=0) (hw : projectiveValue w z=0) :
      projectiveDet u v w=0 := by
    simp only [projectiveDet,projectiveValue] at *
    linear_combination (v.1*w.2.1-v.2.1*w.1)*hu +
      (w.1*u.2.1-w.2.1*u.1)*hv + (u.1*v.2.1-u.2.1*v.1)*hw

  have triple_projective_zero {n : ℕ} (c e f : Chord n) (z : ℂ)
      (hc : z∈cut (chordLine c)) (he : z∈cut (chordLine e)) (hf : z∈cut (chordLine f)) :
      projectiveDet (projectiveRow (start c) (finish c)) (projectiveRow (start e) (finish e))
        (projectiveRow (start f) (finish f))=0 := by
    apply projectiveDet_zero _ _ _ z <;> rw [projectiveValue_orient]
    · change orient _ _ _=0 at hc
      rw [hc,Complex.ofReal_zero,mul_zero]
    · change orient _ _ _=0 at he
      rw [he,Complex.ofReal_zero,mul_zero]
    · change orient _ _ _=0 at hf
      rw [hf,Complex.ofReal_zero,mul_zero]

  have forward_axis_iff {k : ℕ} (hk : 0<k) (i : OddFin k) (c : OddChord k) :
      Forward (axisChord hk i) c ↔ (c.val.2-i).val<k ∧ k<(c.val.1-i).val := by
    unfold Forward
    change (c.val.2-i).val<(halfFin k+i-i).val ∧
      (halfFin k+i-i).val<(c.val.1-i).val ↔ _
    rw [add_sub_cancel_right] <;> rfl

  have reverse_axis_iff {k : ℕ} (hk : 0<k) (i : OddFin k) (c : OddChord k) :
      Reverse (axisChord hk i) c ↔
        0<(c.val.1-i).val ∧ (c.val.1-i).val≤k ∧ k<(c.val.2-i).val := by
    unfold Reverse
    change 0<(c.val.1-i).val ∧ (c.val.1-i).val≤(halfFin k+i-i).val ∧
      (halfFin k+i-i).val<(c.val.2-i).val ↔ _
    rw [add_sub_cancel_right] <;> rfl

  have axis_offset_iff {k : ℕ} (i : OddFin k) (c : OddChord k)
      (h : k<(c.val.1-i).val) :
      isAxis c ↔ (c.val.2-i).val=(c.val.1-i).val-(k+1) := by
    let j := c.val.1-i
    have hj : 2*k+1 ≤ k+j.val := by dsimp [j]; omega
    have v : (halfFin k+j).val = j.val-(k+1) := by
      rw [Fin.val_add_eq_ite]
      change (if 2*k+1≤k+j.val then k+j.val-(2*k+1) else k+j.val) = _
      rw [if_pos hj]
      omega
    rw [← v,Fin.val_inj]
    unfold isAxis
    rw [show halfFin k+j = halfFin k+c.val.1-i by dsimp [j]; abel,sub_left_inj]

  have reflect_idx_offset {k : ℕ} (i j : OddFin k) (h : 0<(j-i).val) :
      (reflectIdx i j-i).val=2*k+1-(j-i).val := by
    have eq : reflectIdx i j-i=0-(j-i) := by unfold reflectIdx; abel
    rw [eq]
    have v := Fin.intCast_val_sub_eq_sub_add_ite (0:OddFin k) (j-i)
    simp only [Fin.val_zero,Fin.le_iff_val_le_val] at v
    simp only [if_neg (not_le.mpr h)] at v
    omega

  have reflect_edge_offset {k : ℕ} (i j : OddFin k) :
      (reflectEdge i j-i).val=2*k-(j-i).val := by
    have eq : reflectEdge i j-i=(-1)-(j-i) := by unfold reflectEdge; abel
    rw [eq,Fin.sub_val_of_le]
    · exact congrArg (fun x : ℕ => x-(j-i).val) (Fin.coe_neg_one (n:=2*k))
    · change (j-i).val≤((-1:OddFin k).val)
      rw [Fin.coe_neg_one]
      have h := (j-i).isLt
      omega

  have reflect_forward_reverse {k : ℕ} (hk : 0<k) (i : OddFin k) (c : OddChord k)
      (hc : Forward (axisChord hk i) c) : Reverse (axisChord hk i) (reflectChord i c) := by
    have h := (forward_axis_iff hk i c).mp hc
    apply (reverse_axis_iff hk i _).mpr
    change 0<(reflectIdx i c.val.1-i).val ∧ (reflectIdx i c.val.1-i).val≤k ∧
      k<(reflectEdge i c.val.2-i).val
    rw [reflect_idx_offset _ _ (by omega),reflect_edge_offset]
    have := (c.val.1-i).isLt
    omega

  have reflect_reverse_forward {k : ℕ} (hk : 0<k) (i : OddFin k) (c : OddChord k)
      (hc : Reverse (axisChord hk i) c) : Forward (axisChord hk i) (reflectChord i c) := by
    have h := (reverse_axis_iff hk i c).mp hc
    apply (forward_axis_iff hk i _).mpr
    change (reflectEdge i c.val.2-i).val<k ∧ k<(reflectIdx i c.val.1-i).val
    rw [reflect_edge_offset,reflect_idx_offset _ _ h.1]
    omega

  have reflectChord_involutive {k : ℕ} (i : OddFin k) :
      Function.Involutive (reflectChord i) := by
    intro c
    apply Subtype.ext
    exact Prod.ext (by change reflectIdx i (reflectIdx i c.val.1)=c.val.1; unfold reflectIdx; abel)
      (by change reflectEdge i (reflectEdge i c.val.2)=c.val.2; unfold reflectEdge; abel)

  have reflect_not_axis {k : ℕ} (hk : 0<k) (i : OddFin k) (c : OddChord k)
      (hc : ¬isAxis c) : ¬isAxis (reflectChord i c) := by
    intro e
    have h := reflect_incident hk i (reflectChord i c) (axis_center hk i)
      ((axis_iff_center hk _).mp e)
    rw [reflectChord_involutive] at h
    exact hc ((axis_iff_center hk _).mpr h)

  let AxisRep {k : ℕ} (hk : 0<k) (i : OddFin k) :=
    {c : OddChord k // Forward (axisChord hk i) c ∧ ¬isAxis c}

  let gridEquiv {k : ℕ} (hk : 0<k) (i : OddFin k) :
      AxisRep hk i ≃ ↥((Finset.univ : Finset (Fin k)).offDiag) := by
    let encode (c : AxisRep hk i) : ↥((Finset.univ : Finset (Fin k)).offDiag) :=
      have h := (forward_axis_iff hk i c.val).mp c.property.1
      let a : Fin k := ⟨(c.val.val.2-i).val,h.1⟩
      let b : Fin k := ⟨(c.val.val.1-i).val-(k+1),by have := (c.val.val.1-i).isLt; omega⟩
      ⟨(a,b),Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,
        fun e => c.property.2 ((axis_offset_iff i c.val h.2).mpr (congrArg Fin.val e))⟩⟩
    let decode (p : ↥((Finset.univ : Finset (Fin k)).offDiag)) : AxisRep hk i := by
      let a : OddFin k := ⟨p.val.1.val,by have := p.val.1.isLt; omega⟩
      let b : OddFin k := ⟨p.val.2.val+k+1,by have := p.val.2.isLt; omega⟩
      have hab : a<b := by
        change p.val.1.val<p.val.2.val+k+1
        have := p.val.1.isLt
        omega
      have mod := Fin.intCast_val_sub_eq_sub_add_ite a b
      rw [if_neg (not_le_of_gt hab)] at mod
      have legal : (a+i)-(b+i)=a-b := by abel
      let c : OddChord k := ⟨(b+i,a+i),(legal_offset (by omega) _ _).mpr (by
        rw [legal]
        have av : (a.val:ℤ) = (p.val.1.val:ℤ) := rfl
        have bv : (b.val:ℤ) = (p.val.2.val:ℤ)+k+1 := by dsimp [b] <;> push_cast
        rw [av,bv] at mod
        have h₁ := p.val.1.isLt
        have h₂ := p.val.2.isLt
        change 0<(a-b).val ∧ (a-b).val+1<2*k+1
        omega)⟩
      have h : k<(c.val.1-i).val := by
        change k<(b+i-i).val
        rw [add_sub_cancel_right]
        change k<p.val.2.val+k+1
        omega
      refine ⟨c,(forward_axis_iff hk i c).mpr ⟨?_,h⟩,?_⟩
      · change (a+i-i).val<k
        rw [add_sub_cancel_right]
        exact p.val.1.isLt
      · intro e
        have e' := (axis_offset_iff i c h).mp e
        change (a+i-i).val=(b+i-i).val-(k+1) at e'
        rw [add_sub_cancel_right,add_sub_cancel_right] at e'
        change p.val.1.val=p.val.2.val+k+1-(k+1) at e'
        exact (Finset.mem_offDiag.mp p.property).2.2 (Fin.ext (by omega))
    refine ⟨encode,decode,?_,?_⟩
    · intro c
      have h := (forward_axis_iff hk i c.val).mp c.property.1
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change (⟨(c.val.val.1-i).val-(k+1)+k+1,_⟩ : OddFin k)+i=c.val.val.1
        have e : (⟨(c.val.val.1-i).val-(k+1)+k+1,by have := (c.val.val.1-i).isLt; omega⟩ : OddFin k)
            = c.val.val.1-i := Fin.ext (by dsimp; omega)
        rw [e,sub_add_cancel]
      · exact sub_add_cancel _ _
    · intro p
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · change ((⟨p.val.1.val,by have := p.val.1.isLt; omega⟩ : OddFin k)+i-i).val=p.val.1.val
        rw [add_sub_cancel_right]
      · change ((⟨p.val.2.val+k+1,by have := p.val.2.isLt; omega⟩ : OddFin k)+i-i).val-(k+1)=p.val.2.val
        rw [add_sub_cancel_right]
        dsimp
        omega

  have grid_card {k : ℕ} (hk : 0<k) (i : OddFin k) :
      Nat.card (AxisRep hk i)=k*(k-1) := by
    rw [Nat.card_congr (gridEquiv hk i),Nat.card_eq_finsetCard,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin]
    rw [Nat.mul_sub_left_distrib,mul_one]

  let noOffAxisTriple (k : ℕ) : Prop :=
    ∀ z ∈ gonInterior (2*k+1), ∀ (c e f : OddChord k), c≠e → c≠f → e≠f →
      ¬isAxis c → ¬isAxis e → ¬isAxis f →
      c∈incidence (2*k+1) z → e∈incidence (2*k+1) z → f∈incidence (2*k+1) z → False

  have axis_point_unique {k : ℕ} (hk : 0<k) {i j : OddFin k} {z : ℂ}
      (hz : z∈gonInterior (2*k+1)) (hnz : z≠0)
      (hi : z∈cut (chordLine (axisChord hk i))) (hj : z∈cut (chordLine (axisChord hk j))) :
      i=j := by
    by_contra he
    have h := crossAt_unique (by omega) (fun eq => he (axisChord_inj hk eq))
      ⟨hz,hi,hj⟩ ⟨center_interior hk,axis_center hk i,axis_center hk j⟩
    exact hnz h

  have center_degree {k : ℕ} (hk : 0<k) :
      (incidence (2*k+1) 0).card=2*k+1 := by
    have eq : incidence (2*k+1) 0 = Finset.univ.image (axisChord hk) := by
      ext c
      rw [mem_incidence,←axis_iff_center hk,Finset.mem_image]
      constructor
      · intro hc
        exact ⟨c.val.1,Finset.mem_univ _,axis_eq hk hc⟩
      · rintro ⟨i,_,rfl⟩
        exact axisChord_axis hk i
    rw [eq,Finset.card_image_of_injective _ (axisChord_inj hk),Finset.card_univ,Fintype.card_fin]

  have exists_three_mem {α : Type} (S : Finset α) (h : 3≤S.card) :
      ∃ a b c, a∈S ∧ b∈S ∧ c∈S ∧ a≠b ∧ a≠c ∧ b≠c := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    have h' : 1 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b,c,hb,hc,he⟩ := Finset.one_lt_card_iff.mp h'
    obtain ⟨hne,hbs⟩ := Finset.mem_erase.mp hb
    obtain ⟨hnf,hcs⟩ := Finset.mem_erase.mp hc
    exact ⟨a,b,c,ha,hbs,hcs,hne.symm,hnf.symm,he⟩

  have axis_incident_of_many {k : ℕ} (hno : noOffAxisTriple k) {z : ℂ}
      (hz : z∈gonInterior (2*k+1)) (hcard : 3≤(incidence (2*k+1) z).card) :
      ∃ c∈incidence (2*k+1) z, isAxis c := by
    by_contra! h
    obtain ⟨c,e,f,hc,he,hf,hce,hcf,hef⟩ := exists_three_mem _ hcard
    exact hno z hz c e f hce hcf hef (h c hc) (h e he) (h f hf) hc he hf

  have axis_reflection_ne {k : ℕ} (hk : 0<k) (i : OddFin k) {c : OddChord k}
      (hc : Forward (axisChord hk i) c) : reflectChord i c≠c := by
    have hr := reflect_forward_reverse hk i c hc
    intro e
    rw [e] at hr
    exact (not_lt_of_ge hr.2.1) hc.2

  have axis_triple_incidence {k : ℕ} (hk : 0<k) (hno : noOffAxisTriple k)
      (i : OddFin k) (c : AxisRep hk i) {z : ℂ}
      (hz : z∈gonInterior (2*k+1)) (hnz : z≠0)
      (hi : z∈cut (chordLine (axisChord hk i))) (hc : z∈cut (chordLine c.val)) :
      incidence (2*k+1) z = {axisChord hk i,c.val,reflectChord i c.val} := by
    have hr := reflect_incident hk i c.val hi hc
    have hna := reflect_not_axis hk i c.val c.property.2
    have hrc := axis_reflection_ne hk i c.property.1
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro he
      by_cases h : isAxis e
      · left
        have hax := axis_eq hk h
        have hcut : z∈cut (chordLine (axisChord hk e.val.1)) := by rw [hax]; exact mem_incidence.mp he
        rw [←hax,axis_point_unique hk hz hnz hcut hi]
      · right
        by_contra! ne
        exact hno z hz c.val (reflectChord i c.val) e hrc.symm ne.1.symm ne.2.symm
          c.property.2 hna h (mem_incidence.mpr hc) (mem_incidence.mpr hr) he
    · rintro (rfl|rfl|rfl)
      · exact mem_incidence.mpr hi
      · exact mem_incidence.mpr hc
      · exact mem_incidence.mpr hr

  let AxisReps {k : ℕ} (hk : 0<k) := (i : OddFin k) × AxisRep hk i

  let repPair {k : ℕ} (hk : 0<k) (p : AxisReps hk) : CrossPair (2*k+1) :=
    ⟨(axisChord hk p.1,p.2.val),(cross_iff_orientation (by omega) _ _).mpr (Or.inl p.2.property.1)⟩

  let repPoint {k : ℕ} (hk : 0<k) (p : AxisReps hk) : ℂ :=
    crossPoint (repPair hk p)

  have repPoint_spec {k : ℕ} (hk : 0<k) (p : AxisReps hk) :
      CrossAt (axisChord hk p.1) p.2.val (repPoint hk p) := crossPoint_spec (repPair hk p)

  have repPoint_ne_zero {k : ℕ} (hk : 0<k) (p : AxisReps hk) :
      repPoint hk p≠0 := by
    intro h
    have hc := (repPoint_spec hk p).2.2
    rw [h] at hc
    exact p.2.property.2 ((axis_iff_center hk _).mpr hc)

  have repPoint_injective {k : ℕ} (hk : 0<k) (hno : noOffAxisTriple k) :
      Function.Injective (repPoint hk) := by
    rintro ⟨i,c⟩ ⟨j,e⟩ h
    have h₁ := repPoint_spec hk ⟨i,c⟩
    have h₂ := repPoint_spec hk ⟨j,e⟩
    rw [←h] at h₂
    have hne := repPoint_ne_zero hk ⟨i,c⟩
    have ij : i=j := axis_point_unique hk h₁.1 hne h₁.2.1 h₂.2.1
    subst j
    have census := axis_triple_incidence hk hno i c h₁.1 hne h₁.2.1 h₁.2.2
    have whereE : e.val ∈ incidence (2*k+1) (repPoint hk ⟨i,c⟩) := mem_incidence.mpr h₂.2.2
    rw [census] at whereE
    simp only [Finset.mem_insert,Finset.mem_singleton] at whereE
    have eq : e.val=c.val := by
      rcases whereE with he|he|he
      · exact False.elim (e.property.2 (by rw [he]))
      · exact he
      · have hrev := reflect_forward_reverse hk i c.val c.property.1
        rw [←he] at hrev
        exact False.elim ((not_lt_of_ge hrev.2.1) e.property.1.2)
    exact Sigma.subtype_ext rfl eq.symm

  have repPoint_degree {k : ℕ} (hk : 0<k) (hno : noOffAxisTriple k) (p : AxisReps hk) :
      (incidence (2*k+1) (repPoint hk p)).card = 3 := by
    have hp := repPoint_spec hk p
    rw [axis_triple_incidence hk hno p.1 p.2 hp.1 (repPoint_ne_zero hk p) hp.2.1 hp.2.2]
    have h₁ : axisChord hk p.1≠p.2.val := fun e => p.2.property.2 (e ▸ axisChord_axis hk p.1)
    have h₂ : axisChord hk p.1≠reflectChord p.1 p.2.val :=
      fun e => reflect_not_axis hk p.1 p.2.val p.2.property.2 (e ▸ axisChord_axis hk p.1)
    have h₃ : p.2.val≠reflectChord p.1 p.2.val := (axis_reflection_ne hk p.1 p.2.property.1).symm
    simp [Finset.card_insert_of_notMem,h₁,h₂,h₃]

  have repPoint_surj {k : ℕ} (hk : 0<k) (hno : noOffAxisTriple k) {z : ℂ}
      (hz : z∈gonInterior (2*k+1)) (hnz : z≠0)
      (hcard : 3≤(incidence (2*k+1) z).card) :
      z∈range (repPoint hk) := by
    obtain ⟨a,ha,hax⟩ := axis_incident_of_many hno hz hcard
    let i := a.val.1
    have hai : a=axisChord hk i := (axis_eq hk hax).symm
    have hi : z∈cut (chordLine (axisChord hk i)) := by rw [←hai]; exact mem_incidence.mp ha
    have helper : ∃ c∈incidence (2*k+1) z, ¬isAxis c := by
      by_contra! all
      have sub : incidence (2*k+1) z ⊆ {axisChord hk i} := by
        intro c hc
        have ax := axis_eq hk (all c hc)
        have hc' : z∈cut (chordLine (axisChord hk c.val.1)) := by rw [ax]; exact mem_incidence.mp hc
        rw [Finset.mem_singleton,←ax,axis_point_unique hk hz hnz hc' hi]
      have h := Finset.card_le_card sub
      rw [Finset.card_singleton] at h
      omega
    obtain ⟨c,hc,hna⟩ := helper
    have hcw : z∈cut (chordLine c) := mem_incidence.mp hc
    have hcne : axisChord hk i≠c := fun eq => hna (eq ▸ axisChord_axis hk i)
    have hor := (cross_iff_orientation (by omega) _ _).mp ⟨hcne,z,hz,hi,hcw⟩
    have make (p : AxisRep hk i) (hp : z∈cut (chordLine p.val)) :
        z∈range (repPoint hk) := by
      have hne : axisChord hk i≠p.val := fun eq => p.property.2 (eq ▸ axisChord_axis hk i)
      exact ⟨⟨i,p⟩,crossAt_unique (by omega) hne (repPoint_spec hk ⟨i,p⟩) ⟨hz,hi,hp⟩⟩
    rcases hor with h|h
    · exact make ⟨c,h,hna⟩ hcw
    · exact make ⟨reflectChord i c,reflect_reverse_forward hk i c h,reflect_not_axis hk i c hna⟩
        (reflect_incident hk i c hi hcw)

  have repPoint_card {k : ℕ} (hk : 0<k) (hno : noOffAxisTriple k) :
      (range (repPoint hk)).ncard=(2*k+1)*k*(k-1) := by
    rw [Set.ncard_range_of_injective (repPoint_injective hk hno),Nat.card_eq_fintype_card,Fintype.card_sigma]
    have h (i : OddFin k) : Fintype.card (AxisRep hk i)=k*(k-1) := by
      rw [←Nat.card_eq_fintype_card,grid_card hk i]
    rw [show (∑ i : OddFin k, Fintype.card (AxisRep hk i))=∑ _ : OddFin k, k*(k-1) from
      Finset.sum_congr rfl (fun i _ => h i)]
    simp [mul_assoc,OddFin]

  have multiplicity_set {k : ℕ} (hk : 0<k) (hno : noOffAxisTriple k) {d : ℕ} (hd : 3≤d) :
      {z ∈ gonInterior (2*k+1) | (codeIncidence (2*k+1) z).card=d} =
        (if d=2*k+1 then ({0}:Set ℂ) else ∅) ∪
          (if d=3 then range (repPoint hk) else ∅) := by
    ext z
    constructor
    · rintro ⟨hz,h⟩
      have eq := (incidence_exact (by omega) hz).trans h
      by_cases hzero : z=0
      · left
        subst z
        rw [center_degree hk] at eq
        simp [eq]
      · right
        have hr := repPoint_surj hk hno hz hzero (by rw [eq]; exact hd)
        obtain ⟨p,rfl⟩ := hr
        rw [repPoint_degree hk hno] at eq
        exact (if_pos eq.symm).symm ▸ mem_range_self p
    · rintro (h|h)
      · have hd' : d=2*k+1 := by by_contra ne; simp [ne] at h
        have hz : z=0 := by simpa [hd'] using h
        subst z
        refine ⟨center_interior hk,?_⟩
        rw [←incidence_exact (by omega) (center_interior hk),center_degree hk,hd']
      · have hd' : d=3 := by by_contra ne; simp [ne] at h
        rw [if_pos hd'] at h
        obtain ⟨p,rfl⟩ := h
        have hz := (repPoint_spec hk p).1
        exact ⟨hz,(incidence_exact (by omega) hz).symm.trans ((repPoint_degree hk hno p).trans hd'.symm)⟩

  have exact_multiplicities {k : ℕ} (hk : 0<k) (hno : noOffAxisTriple k) {d : ℕ} (hd : 3≤d) :
      ({z ∈ gonInterior (2*k+1) | (codeIncidence (2*k+1) z).card=d}.ncard:ℤ) =
        (if d=2*k+1 then 1 else 0) +
          (if d=3 then ((2*k+1:ℕ):ℤ)*k*((k:ℤ)-1) else 0) := by
    rw [multiplicity_set hk hno hd]
    have C := repPoint_card hk hno
    have C' : ((range (repPoint hk)).ncard:ℤ) = ((2*k+1:ℕ):ℤ)*k*((k:ℤ)-1) := by
      rw [C,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one]
    have disj : Disjoint ({0}:Set ℂ) (range (repPoint hk)) :=
      Set.disjoint_left.mpr (by rintro z rfl ⟨p,hp⟩; exact repPoint_ne_zero hk p hp)
    by_cases hdn : d=2*k+1 <;> by_cases hd3 : d=3
    · simp only [if_pos hdn,if_pos hd3]
      rw [Set.ncard_union_eq disj (finite_singleton _) (finite_range _),Set.ncard_singleton,Nat.cast_add,Nat.cast_one,C']
    · simp only [if_pos hdn,if_neg hd3,union_empty,ncard_singleton,Nat.cast_one,add_zero]
    · simpa only [if_neg hdn,if_pos hd3,empty_union,zero_add] using C'
    · simp only [if_neg hdn,if_neg hd3,empty_union,ncard_empty,Nat.cast_zero,add_zero]

  have cross_distinct_ends {n : ℕ} [NeZero n] (hn : 3≤n) {c e : Chord n} (h : Cross c e) :
      c.val.1≠e.val.1 ∧ c.val.2≠e.val.2 := by
    have hv := (cross_iff_orientation hn c e).mp h
    constructor
    · intro eq
      simp only [Forward,Reverse,←eq,sub_self,Fin.val_zero] at hv
      omega
    · intro eq
      simp [Forward,Reverse,←eq] at hv

  have noOffAxisTriple_of_projective {k : ℕ} (hk : 0<k)
      (proj : ∀ c e f : OddChord k, ¬isAxis c → ¬isAxis e → ¬isAxis f →
        c.val.1≠e.val.1 → c.val.1≠f.val.1 → e.val.1≠f.val.1 →
        c.val.2≠e.val.2 → c.val.2≠f.val.2 → e.val.2≠f.val.2 →
        projectiveDet (projectiveRow (start c) (finish c)) (projectiveRow (start e) (finish e))
          (projectiveRow (start f) (finish f))=0 → reverseEquilateral c e f) :
      noOffAxisTriple k := by
    intro z hz c e f hce hcf hef hnc hne hnf hc he hf
    have hcl := mem_incidence.mp hc
    have hel := mem_incidence.mp he
    have hfl := mem_incidence.mp hf
    have h₁ : Cross c e := ⟨hce,z,hz,hcl,hel⟩
    have h₂ : Cross c f := ⟨hcf,z,hz,hcl,hfl⟩
    have h₃ : Cross e f := ⟨hef,z,hz,hel,hfl⟩
    have i₁ := cross_distinct_ends (by omega) h₁
    have i₂ := cross_distinct_ends (by omega) h₂
    have i₃ := cross_distinct_ends (by omega) h₃
    have d := triple_projective_zero c e f z hcl hel hfl
    exact reverseEquilateral_noCross (by omega)
      (proj c e f hnc hne hnf i₁.1 i₂.1 i₃.1 i₁.2 i₂.2 i₃.2 d) h₁ h₂

  intro k hk n d hd
  have hno : noOffAxisTriple k := noOffAxisTriple_of_projective hk (by
    intro c e f hnc hne hnf hce hcf hef hjc hjf hej hz
    by_cases h : 3 ∣ (2*k+1)
    · exact h₂ k hk h c e f hnc hne hnf hce hcf hef hjc hjf hej hz
    · exact False.elim (h₁ k hk h c e f hnc hne hnf hce hcf hef hjc hjf hej hz))
  exact exact_multiplicities hk hno hd

end

end OMA.R_oeis_a320422_R1_H2_R1
