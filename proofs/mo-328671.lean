import OMAStatements.S_mo_328671

/-!
Source: https://mathoverflow.net/questions/328671
Credit: @Cameron-Lyons (Codex)

We compute the integral dual explicitly. In the first coordinate
a period and its quarter-turn can only map to even square periods.
The other coordinates of their images vanish by irrationality of √2.
A parity argument supplies an explicit kernel point of order two.
The two derivatives of the point blow-up eliminate the other factor
of the connected group in Rouquier's theorem.
-/

namespace OMA.S_mo_328671
noncomputable section
open Complex Finset
open scoped Classical

variable {n : ℕ}

theorem w0 : whole 0 := ⟨0, by simp⟩
theorem w1 : whole 1 := ⟨1, by simp⟩
theorem w2 : whole 2 := ⟨2, by simp⟩
theorem whole.neg {a : ℝ} (ha : whole a) : whole (-a) := by
  obtain ⟨i,rfl⟩ := ha
  exact ⟨-i, by simp⟩
theorem whole.add {a b : ℝ} (ha : whole a) (hb : whole b) : whole (a + b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i+j, by simp⟩
theorem whole.sub {a b : ℝ} (ha : whole a) (hb : whole b) : whole (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg
theorem whole.mul {a b : ℝ} (ha : whole a) (hb : whole b) : whole (a * b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i*j, by simp⟩
theorem whole.twice {a : ℝ} (ha : whole a) : whole (2 * a) := w2.mul ha

theorem whole_sum (f : Fin n → ℝ) (h : ∀ j, whole (f j)) : whole (∑ j, f j) := by
  choose g hg using h
  exact ⟨∑ j, g j, by simp [hg]⟩

theorem root_pos : 0 < Real.sqrt 2 := by positivity
def tau := (Real.sqrt 2 : ℂ) * I

@[simp] theorem y_zero : y 0 = 0 := by simp [y]
@[simp] theorem y_one : y 1 = 0 := by simp [y]
@[simp] theorem y_tau : y tau = 1 := by simp [y,tau,root_pos.ne']
@[simp] theorem tau_re : tau.re = 0 := by simp [tau]
@[simp] theorem y_neg (a : ℂ) : y (-a) = -y a := by simp [y,neg_div]
@[simp] theorem y_add (a b : ℂ) : y (a+b) = y a + y b := by simp [y,add_div]
@[simp] theorem y_sub (a b : ℂ) : y (a-b) = y a - y b := by simp [y,sub_div]
theorem r0 : rect 0 := by simp [rect, w0]
theorem r1 : rect 1 := by simp [rect, w0, w1]
theorem rt : rect tau := by simp [rect, w0, w1]

theorem rect.sub {a b : ℂ} (ha : rect a) (hb : rect b) : rect (a-b) := by
  simpa only [rect,sub_re,y_sub] using And.intro (ha.1.sub hb.1) (ha.2.sub hb.2)

theorem rect.add {a b : ℂ} (ha : rect a) (hb : rect b) : rect (a+b) := by
  simpa only [rect,add_re,y_add] using And.intro (ha.1.add hb.1) (ha.2.add hb.2)

theorem grid_in {v : V n} (h : grid v) : periods v :=
  ⟨h.1.twice, h.2.1, h.2.2.1.1.sub h.1, h.2.2.1.2, h.2.2.2⟩

theorem grid_sum {u v : V n} (h : grid u) (k : grid v) : grid (u+v) := by
  simp only [grid,Prod.fst_add,Prod.snd_add,add_re,add_im,Pi.add_apply]
  exact ⟨h.1.add k.1,h.2.1.add k.2.1,h.2.2.1.add k.2.2.1,fun j => (h.2.2.2 j).add (k.2.2.2 j)⟩

theorem per_full : full (periods (n := n)) := by
  refine ⟨grid_in (by simp [grid,r0,w0]), ?_, fun u h => grid_in (grid_sum h h), ?_⟩
  · intro u v h k
    obtain ⟨a,b,c,d,f⟩ := h
    obtain ⟨a',b',c',d',f'⟩ := k
    simp only [periods,Prod.fst_sub,Prod.snd_sub,sub_re,sub_im,Pi.sub_apply,y_sub]
    rw [mul_sub, show (u.2.1.re - v.2.1.re) - (u.1.re - v.1.re) =
      (u.2.1.re - u.1.re) - (v.2.1.re - v.1.re) by ring]
    exact ⟨a.sub a',b.sub b',c.sub c',d.sub d',fun j => (f j).sub (f' j)⟩
  · intro u h
    obtain ⟨a,b,c,d,f⟩ := h
    simp only [grid,Prod.fst_add,Prod.snd_add,add_re,add_im,Pi.add_apply,rect,y_add]
    rw [← two_mul, show u.2.1.re + u.2.1.re =
      2 * (u.2.1.re - u.1.re) + 2 * u.1.re by ring]
    exact ⟨a,b.add b,⟨c.twice.add a,d.add d⟩,fun j => ⟨(f j).1.add (f j).1,(f j).2.add (f j).2⟩⟩

theorem E_swap (u v : V n) : E u v = - E v u := by
  have e (x y : ℂ) : area x y = -area y x := by unfold area; ring
  unfold E
  rw [e u.2.1]
  have hh : ∑ j, area (u.2.2 j) (v.2.2 j) = -∑ j, area (v.2.2 j) (u.2.2 j) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => e _ _
  rw [hh]
  ring

theorem E_neg (u v : V n) : E u (-v) = -E u v := by
  have e (x z : ℂ) : area x (-z) = -area x z := by simp [area]; ring
  simp only [E,Prod.fst_neg,Prod.snd_neg,neg_im,neg_re,Pi.neg_apply,e,sum_neg_distrib]
  ring

theorem E_sub (u v w : V n) : E u (v-w) = E u v - E u w := by
  have e (x z t : ℂ) : area x (z-t) = area x z - area x t := by simp [area]; ring
  simp only [E,Prod.fst_sub,Prod.snd_sub,sub_im,sub_re,Pi.sub_apply,e,sum_sub_distrib]
  ring

theorem E_double (u v : V n) : E u (v + v) = 2 * E u v := by
  rw [← sub_neg_eq_add, E_sub, E_neg]
  ring

/-- Coordinate description of the dual lattice. -/
def other (v : V n) : Prop :=
  whole v.1.re ∧ whole v.2.1.re ∧ whole ((v.1.im + y v.2.1)/2) ∧ whole (y v.2.1) ∧
    ∀ j, rect (v.2.2 j)

theorem other_dual {v : V n} (h : other v) : dual periods v := by
  rintro u ⟨a,b,c,d,f⟩
  obtain ⟨a',b',c',d',f'⟩ := h
  have e : E u v = 2 * u.1.re * ((v.1.im + y v.2.1)/2) - u.1.im * v.1.re +
       ((u.2.1.re - u.1.re) * y v.2.1 - y u.2.1 * v.2.1.re) +
       ∑ j, area (u.2.2 j) (v.2.2 j) := by unfold E area; ring
  rw [e]
  exact (((a.mul c').sub (b.mul a')).add ((c.mul d').sub (d.mul b'))).add
    (whole_sum _ fun j => ((f j).1.mul (f' j).2).sub ((f j).2.mul (f' j).1))

theorem E_first (c d : ℂ) (v : V n) :
    E (c,d,0) v = c.re * v.1.im - c.im * v.1.re + area d v.2.1 := by
  simp [E,area]

def extra (j : Fin n) (c : ℂ) : V n := (0,0,fun k => if k = j then c else 0)

theorem E_extra (j : Fin n) (c : ℂ) (v : V n) :
    E (extra j c) v = area c (v.2.2 j) := by
  unfold E extra
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · simp [area]
  · intro k _ hk
    simp [hk,area]

theorem extra_rect {P : V n → Prop}
    (he : ∀ j c, rect c → P (extra j c)) {v : V n} (h : dual P v) (j : Fin n) :
    rect (v.2.2 j) := by
  have h1 := h _ (he j 1 r1)
  have h2 := (h _ (he j tau rt)).neg
  rw [E_extra] at h1 h2
  exact ⟨by simpa [area] using h2, by simpa [area] using h1⟩

theorem dual_other {v : V n} (h : dual periods v) : other v := by
  have hx := (h (I,0,0) (grid_in (by simp [grid,r0,w0,w1]))).neg
  have hy := (h (0,tau,0) (grid_in (by simp [grid,r0,rt,w0]))).neg
  have hd := h (0,1,0) (grid_in (by simp [grid,r0,r1,w0]))
  have half : periods (n := n) (1/2,1/2,0) := by
    norm_num [periods,y,r0,rect,w1,w0]
  have hs := h _ half
  rw [E_first] at hx hy hd hs
  refine ⟨by simpa [area] using hx, by simpa [area] using hy, ?_,
    by simpa [area] using hd, extra_rect ?_ h⟩
  · convert hs using 1
    norm_num [area,y]
    ring
  · intro j c hC
    refine grid_in ⟨by simp [extra,w0],by simp [extra,w0],r0,?_⟩
    intro k
    by_cases he : k = j <;> simp [extra,he,hC,r0]

theorem dual_iff {v : V n} : dual periods v ↔ other v :=
  ⟨dual_other,other_dual⟩

theorem twice_in {v : V n} (h : grid v) : dual periods (v+v) := by
  obtain ⟨a,b,⟨c,d⟩,f⟩ := h
  apply other_dual
  simp only [other,Prod.fst_add,Prod.snd_add,add_re,add_im,Pi.add_apply,y_add]
  rw [show (v.1.im + v.1.im + (y v.2.1 + y v.2.1)) / 2 = v.1.im + y v.2.1 by ring]
  exact ⟨a.add a,c.add c,b.add d,d.add d,fun j => (f j).add (f j)⟩

theorem dual_grid {v : V n} (h : dual periods v) : grid v := by
  obtain ⟨a,b,c,d,f⟩ := dual_other h
  refine ⟨a,?_,⟨b,d⟩,f⟩
  convert c.twice.sub d using 1
  ring

theorem full_dual : full (dual (periods (n := n))) := by
  refine ⟨?_,?_,fun _ hg => twice_in hg,fun _ hv => grid_sum (dual_grid hv) (dual_grid hv)⟩
  · apply other_dual
    simp [other,r0,w0]
  · intro u v hu hv a ha
    rw [E_sub]
    exact (hu a ha).sub (hv a ha)

theorem bidual (v : V n) : dual (dual periods) v ↔ periods v := by
  constructor
  · intro h
    have h1 := (h (I+I,0,0) (other_dual (by norm_num [other,r0,w0,w1]))).neg
    have h2 := h (1,0,0) (other_dual (by simp [other,w0,w1,r0]))
    have h3 := (h (-I,tau,0) (other_dual (by simp [other,w0,w1,r0]))).neg
    have h4 := h (0,1,0) (other_dual (by simp [other,w0,w1,r0]))
    rw [E_first] at h1 h2 h3 h4
    refine ⟨?_,by simpa [area] using h2,?_,by simpa [area] using h4,extra_rect ?_ h⟩
    · convert h1 using 1
      norm_num [area]
    · convert h3 using 1
      simp [area]; ring
    · intro j c hC
      apply other_dual
      simp only [other,extra,zero_re,w0,zero_im,y_zero,add_zero,zero_div,true_and]
      intro k
      by_cases he : k = j <;> simp [he,hC,r0]
  · intro h u hu
    rw [E_swap]
    exact (hu v h).neg

theorem twice_other {v : V n} (h : periods v) : dual periods (v+v) := by
  obtain ⟨a,b,c,d,f⟩ := h
  apply other_dual
  simp only [other,Prod.fst_add,Prod.snd_add,add_re,add_im,Pi.add_apply,y_add]
  rw [show (v.1.im + v.1.im + (y v.2.1 + y v.2.1)) / 2 = v.1.im + y v.2.1 by ring,
    ← two_mul,show v.2.1.re + v.2.1.re = 2*(v.2.1.re - v.1.re) + 2*v.1.re by ring]
  exact ⟨a,c.twice.add a,b.add d,d.add d,fun j => (f j).add (f j)⟩

theorem E_invariant (u v : V n) : E (I • u) (I • v) = E u v := by
  have e (a b : ℂ) : area (I * a) (I * b) = area a b := by simp [area,y]; ring
  simp only [E,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,I_mul_im,I_mul_re,e]
  ring

theorem normE (v : V n) :
    E v (I • v) = (v.1.re ^ 2 + v.1.im ^ 2) +
      (v.2.1.re ^ 2 + v.2.1.im ^ 2) / Real.sqrt 2 +
      ∑ j, ((v.2.2 j).re ^ 2 + (v.2.2 j).im ^ 2) / Real.sqrt 2 := by
  have e (a : ℂ) : area a (I * a) = (a.re ^ 2 + a.im ^ 2) / Real.sqrt 2 := by
    simp [area,y]; ring
  simp only [E,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,I_mul_im,I_mul_re,e]
  ring

theorem positive (v : V n) (hn : v ≠ 0) : 0 < E v (I • v) := by
  rw [normE]
  have hp (c : ℂ) (hc : c ≠ 0) : 0 < c.re ^ 2 + c.im ^ 2 := by
    by_cases hr : c.re = 0
    · have hi : c.im ≠ 0 := fun h => hc (Complex.ext hr h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)
  have hpos := root_pos
  have hs : 0 ≤ ∑ j, ((v.2.2 j).re ^ 2 + (v.2.2 j).im ^ 2) / Real.sqrt 2 :=
    sum_nonneg fun _ _ => by positivity
  by_cases hc : v.1 = 0
  · by_cases hd : v.2.1 = 0
    · have hex : ∃ j, v.2.2 j ≠ 0 := by
        by_contra! ht
        exact hn (Prod.ext hc (Prod.ext hd (funext ht)))
      obtain ⟨j,hj⟩ := hex
      exact add_pos_of_nonneg_of_pos (by positivity) (sum_pos' (fun _ _ => by positivity)
        ⟨j,mem_univ _,div_pos (hp _ hj) hpos⟩)
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (by positivity)
      (div_pos (hp _ hd) hpos)) hs
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hp _ hc) (by positivity)) hs

def fourier : (V n × V n) ≃ₗ[ℂ] (V n × V n) where
  toFun v := (v.2,-v.1)
  invFun v := (-v.2,v.1)
  map_add' v w := by simp [add_comm]
  map_smul' c v := by simp
  left_inv v := by simp
  right_inv v := by simp

theorem starting_pair : mukai (periods (n := n)) (dual periods) := by
  refine ⟨fourier, ?_, ?_⟩
  · intro v
    have hn (x : V n) : periods (-x) ↔ periods x := by
      have h : ∀ x : V n, periods x → periods (-x) := fun x hx => by
        simpa using per_full.2.1 0 x per_full.1 hx
      exact ⟨fun hx => by simpa using h _ hx,h x⟩
    change _ ↔ dual periods v.2 ∧ dual (dual periods) (-v.1)
    rw [bidual, hn, and_comm]
  · intro v w
    change E v.2 (-w.1) + E w.2 (-v.1) = _
    rw [E_neg,E_neg,E_swap v.2,E_swap w.2]
    unfold hyperbolic
    ring

theorem df_first (a : V n) : fderiv ℂ first (0 : V n) a = (a.1,0,0) := by
  have hf := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : V n))
  have hg := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : V n))
  have hd := hf.prodMk ((hf.mul hg.fst).prodMk (hf.fun_smul hg.snd))
  have e := congrArg (fun F : V n →L[ℂ] V n => F a) hd.fderiv
  unfold first
  simpa [Pi.mul_def] using! e

theorem df_second (a : V n) : fderiv ℂ second (0 : V n) a = (0,a.2.1,0) := by
  have hf := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : V n))
  have hg := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : V n))
  have hd := (hf.mul hg.fst).prodMk (hg.fst.prodMk (hg.fst.fun_smul hg.snd))
  have e := congrArg (fun F : V n →L[ℂ] V n => F a) hd.fderiv
  unfold second
  simpa [Pi.mul_def] using! e

theorem lifts_iff (a : V n) : lifts a ↔ a = 0 := by
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    rw [df_second, df_first] at hv
    rw [df_first, ← show 0 = u.1 from congrArg Prod.fst hv]
    rfl
  · rintro rfl
    exact ⟨⟨0, map_zero _⟩,⟨0,map_zero _⟩⟩

/-- No nonzero square period and its quarter-turn both belong to the
rectangular lattice. -/
theorem rect_zero (c : ℂ) (h : rect c) (k : rect (I*c)) : c = 0 := by
  have h0 (x : ℝ) (hx : whole x) (hy : whole (x / Real.sqrt 2)) : x = 0 := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    rw [div_eq_iff root_pos.ne'] at hb
    by_cases hn : b = 0
    · simpa [hn] using hb
    exact ((irrational_sqrt_two.intCast_mul hn).ne_int a (hb.symm.trans ha)).elim
  obtain ⟨kx,ky⟩ := k
  rw [I_mul_re] at kx
  rw [y,I_mul_im] at ky
  exact Complex.ext (h0 _ h.1 ky) (h0 _ (by simpa using kx.neg) h.2)

def axis (c : ℂ) : V n := (c,0,0)

theorem axis_mem (c : ℂ) : periods (axis c : V n) ↔ whole c.re ∧ whole c.im := by
  constructor
  · intro h
    have e : whole (0 - c.re) := h.2.2.1
    exact ⟨by simpa using e.neg,h.2.1⟩
  · exact fun h => grid_in ⟨h.1,h.2,r0,fun _ => r0⟩

theorem axis_dual (c : ℂ) : dual periods (axis c : V n) ↔ whole c.re ∧ whole (c.im/2) := by
  rw [dual_iff]
  simp [other,axis,r0,w0]

theorem axis_smul (a b : ℂ) : a • (axis b : V n) = axis (a*b) := by
  simp [axis]

theorem square_image (u : V n) (hu : dual periods u) (hi : dual periods (I • u)) :
    ∃ c : ℂ, u = axis c ∧ whole (c.re/2) ∧ whole (c.im/2) := by
  have h1 := dual_grid hu
  have h2 := dual_grid hi
  have he : u = axis u.1 := by
    refine Prod.ext rfl (Prod.ext (rect_zero u.2.1 h1.2.2.1 h2.2.2.1) ?_)
    exact funext fun j => rect_zero _ (h1.2.2.2 j) (h2.2.2.2 j)
  refine ⟨u.1,he,?_,(axis_dual _).mp (show dual periods (axis u.1 : V n) from he ▸ hu) |>.2⟩
  rw [he,axis_smul] at hi
  have e := ((axis_dual _).mp hi).2
  rwa [I_mul_im] at e

theorem nonintegral : ¬whole (1/2) := by
  rintro ⟨m, hm⟩
  have h : (1 : ℝ) = 2 * (m : ℝ) := by linarith
  have hh : (1 : ℤ) = 2*m := by exact_mod_cast h
  omega

theorem split_parity {x z : ℝ} (hx : whole x) (hz : whole z) :
    whole (x/2) ∨ whole (z/2) ∨ whole ((x+z)/2) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hz
  have h (u : ℤ) (he : u%2 = 0) : whole ((u : ℝ)/2) := by
    refine ⟨u/2, ?_⟩
    have hi : u = 2*(u/2) := by omega
    have hr : (u : ℝ) = 2*((u/2 : ℤ) : ℝ) := by exact_mod_cast hi
    linarith
  by_cases ha : a%2 = 0
  · exact Or.inl (h _ ha)
  by_cases hb : b%2 = 0
  · exact Or.inr (Or.inl (h _ hb))
  right; right
  simpa using h (a+b) (by omega)

/-- Within the four points of order dividing two on the first
elliptic curve, at least one nonzero class lies in the kernel. -/
theorem half_kernel (c : ℂ) (hr : whole (c.re/2)) (hi : whole (c.im/2)) :
    ∃ a : ℂ, ¬periods (axis a : V n) ∧ periods (axis a + axis a : V n) ∧
      dual periods (axis (a*c) : V n) := by
  have dbl (a : ℂ) : (axis a + axis a : V n) = axis (a+a) := by simp [axis]
  rcases split_parity hi hr with h | h | h
  · refine ⟨1/2, ?_, ?_, ?_⟩
    · rw [axis_mem]
      norm_num [nonintegral]
    · rw [dbl, axis_mem]
      norm_num [w1,w0]
    · rw [axis_dual]
      convert And.intro hr h using 2 <;> norm_num [Complex.mul_re,Complex.mul_im] <;> ring
  · refine ⟨I/2, ?_, ?_, ?_⟩
    · rw [axis_mem]
      norm_num [nonintegral]
    · rw [dbl,axis_mem]
      norm_num [w1,w0]
    · rw [axis_dual]
      convert And.intro hi.neg h using 2 <;> norm_num [Complex.mul_re,Complex.mul_im] <;> ring
  · refine ⟨(1+I)/2, ?_, ?_, ?_⟩
    · rw [axis_mem]
      norm_num [nonintegral]
    · rw [dbl,axis_mem]
      norm_num [w1]
    · rw [axis_dual]
      convert And.intro (hr.sub hi) h using 2 <;> norm_num [Complex.mul_re,Complex.mul_im] <;> ring

theorem torsion (F : V n →ₗ[ℂ] V n) (h : ∀ v, periods v → dual periods (F v)) :
    ∃ v, ¬periods v ∧ periods (v+v) ∧ dual periods (F v) := by
  have h1 := h (axis 1) ((axis_mem _).mpr (by simp [w0,w1]))
  have h2 := h (I • axis 1) (by rw [axis_smul,mul_one,axis_mem];simp [w0,w1])
  rw [map_smul] at h2
  obtain ⟨c,he,hr,hi⟩ := square_image _ h1 h2
  obtain ⟨a,hn,hd,hc⟩ := half_kernel (n := n) c hr hi
  refine ⟨axis a, hn, hd, ?_⟩
  have hA : (axis a : V n) = a • axis 1 := by rw [axis_smul,mul_one]
  rw [hA,map_smul,he,axis_smul]
  exact hc

theorem no_pic : ¬admitsPic (periods (n := n)) (dual periods) := by
  rintro ⟨F,G,hF,hinj⟩
  have hf (v : V n) : F v = 0 := (lifts_iff _).mp (hF v)
  have hG (v : V n) (hv : periods v) : dual periods (G v) :=
    ((hinj v).mp ((bidual v).mpr hv)).2
  obtain ⟨v,hn,_,hk⟩ := torsion _ hG
  exact hn ((bidual v).mp ((hinj v).mpr ⟨by rw [hf]; exact per_full.1, hk⟩))

theorem obstruction : ∀ n : ℕ,
    full (periods (n := n)) ∧ full (dual (periods (n := n))) ∧
    (∀ v : V n, dual (dual periods) v ↔ periods v) ∧
    (∀ u v : V n, E u v = -E v u ∧ E (I • u) (I • v) = E u v) ∧
    (∀ u : V n, u ≠ 0 → 0 < E u (I • u)) ∧
    (∀ u v : V n, periods u → periods v → whole (2 * E u v)) ∧
    (∀ u v : V n, dual periods u → dual periods v → whole (E u v)) ∧
    mukai (periods (n := n)) (dual periods) ∧
    (∀ v : V n, lifts v ↔ v = 0) ∧
    (∀ F : V n →ₗ[ℂ] V n, (∀ v, periods v → dual periods (F v)) →
       ∃ v, ¬periods v ∧ periods (v+v) ∧ dual periods (F v)) ∧
    ¬admitsPic (periods (n := n)) (dual periods) := by
  intro k
  exact ⟨per_full, full_dual, bidual, fun u v => ⟨E_swap u v,E_invariant u v⟩,
    positive, fun u v hu hv => by rw [← E_double]; exact twice_other hv u hu,
    fun u _ hu hv => hv u (grid_in (dual_grid hu)), starting_pair, lifts_iff, torsion, no_pic⟩

end
end OMA.S_mo_328671

open OMA.S_mo_328671

theorem OMA.solution : type_of% @OMA.S_mo_328671.main := by
  exact obstruction
