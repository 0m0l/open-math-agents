import OMAStatements.S_mo_307130

/-!
# A lattice tiling with pairwise incommensurate triangles

A fixed integral affine map expands one triangle into itself and three new
triangles. Its inverse contracts a positive definite quadratic form, so
iterating the expansion covers the plane. An integral linear embedding
sets the Euclidean metric of the tiles. The quadratic form separates
side lengths across shells. Congruences modulo 13 separate signed
cotangents across shells, and congruences modulo 169 distinguish lengths
and signed cotangents within each shell.
-/
/-!
# Oriented half-planes for a complex triangle
-/

open Set

namespace MO307130Hull

def orient (a b p : ℂ) : ℝ :=
  (b.re - a.re) * (p.im - a.im) - (b.im - a.im) * (p.re - a.re)

def hull (a b c : ℂ) : Set ℂ := convexHull ℝ ({a, b, c} : Set ℂ)

def barycentric (a b c : ℂ) : Set ℂ :=
  {p | ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧
    p = x • a + y • b + z • c}

theorem convex_barycentric (a b c : ℂ) : Convex ℝ (barycentric a b c) := by
  intro p hp q hq s t hs ht hst
  rcases hp with ⟨x, y, z, hx, hy, hz, hsum, rfl⟩
  rcases hq with ⟨x', y', z', hx', hy', hz', hsum', rfl⟩
  refine ⟨s * x + t * x', s * y + t * y', s * z + t * z', by positivity,
    by positivity, by positivity, ?_, ?_⟩
  · linear_combination s * hsum + t * hsum' + hst
  · module

theorem hull_eq_barycentric (a b c : ℂ) : hull a b c = barycentric a b c := by
  apply Set.Subset.antisymm
  · unfold hull
    apply convexHull_min _ (convex_barycentric a b c)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · intro p hp
    rcases hp with ⟨x, y, z, hx, hy, hz, hsum, rfl⟩
    have h₁ : a ∈ hull a b c := subset_convexHull ℝ _ (by simp)
    have h₂ : b ∈ hull a b c := subset_convexHull ℝ _ (by simp)
    have h₃ : c ∈ hull a b c := subset_convexHull ℝ _ (by simp)
    if hzero : x + y = 0 then
      have hzero₁ : x = 0 := by linarith
      have hzero₂ : y = 0 := by linarith
      have hone : z = 1 := by linarith
      simpa [hzero₁, hzero₂, hone] using h₃
    else
      have hp : 0 < x + y := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      have hc := convex_convexHull ℝ ({a, b, c} : Set ℂ)
      have h_ab := hc h₁ h₂ (div_nonneg hx hp.le) (div_nonneg hy hp.le)
        (by rw [← add_div, div_self hzero])
      have habc := hc h_ab h₃ hp.le hz hsum
      simpa only [hull, smul_add, smul_smul, mul_div_cancel₀ _ hzero] using habc

theorem orient_cyclic (a b c : ℂ) : orient a b c = orient b c a := by
  unfold orient
  ring

theorem orient_barycentric (a b c : ℂ) (x y z : ℝ) (h : x + y + z = 1) :
    orient a b (x • a + y • b + z • c) = z * orient a b c := by
  simp [orient]
  linear_combination ((b.re - a.re) * a.im - (b.im - a.im) * a.re) * h

theorem hull_iff (a b c p : ℂ) (h : 0 < orient a b c) :
    p ∈ hull a b c ↔
      0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p := by
  rw [hull_eq_barycentric]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hsum, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [orient_barycentric _ _ _ _ _ _ hsum]
      positivity
    · have h' : y + z + x = 1 := by linarith
      rw [show x • a + y • b + z • c = y • b + z • c + x • a by abel,
        orient_barycentric _ _ _ _ _ _ h', ← orient_cyclic a b c]
      positivity
    · have h' : z + x + y = 1 := by linarith
      rw [show x • a + y • b + z • c = z • c + x • a + y • b by abel,
        orient_barycentric _ _ _ _ _ _ h', orient_cyclic c a b]
      positivity
  · rintro ⟨hp₁, hp₂, hp₃⟩
    refine ⟨orient b c p / orient a b c, orient c a p / orient a b c,
      orient a b p / orient a b c, div_nonneg hp₂ h.le, div_nonneg hp₃ h.le,
      div_nonneg hp₁ h.le, ?_, ?_⟩
    · field_simp [h.ne']
      unfold orient
      ring
    · apply Complex.ext <;> simp <;> field_simp [h.ne'] <;> unfold orient <;> ring

end MO307130Hull

/-!
# A fixed integral affine tiling of the complex plane
-/

open Set

namespace MO307130Affine

open MO307130Hull (hull orient)

def A : ℂ := 0
def B : ℂ := 1
def C : ℂ := ⟨0, 1⟩
def P : ℂ := -9
def Q : ℂ := ⟨9, -8⟩
def R : ℂ := ⟨0, 9⟩

private theorem continuous_pair {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => (⟨f p, g p⟩ : ℂ)) := by
  have h : (fun p => (⟨f p, g p⟩ : ℂ)) =
      (fun p => (f p : ℂ) + (g p : ℂ) * Complex.I) := by
    funext p
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [h]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

noncomputable def F : ℂ ≃ₜ ℂ where
  toFun p := ⟨-9 + 18 * p.re + 9 * p.im, -8 * p.re + 9 * p.im⟩
  invFun p := ⟨(9 * (p.re + 9) - 9 * p.im) / 234, (8 * (p.re + 9) + 18 * p.im) / 234⟩
  left_inv p := by apply Complex.ext <;> dsimp <;> ring
  right_inv p := by apply Complex.ext <;> dsimp <;> ring
  continuous_toFun := by apply continuous_pair <;> fun_prop
  continuous_invFun := by apply continuous_pair <;> fun_prop

noncomputable def E : ℂ ≃ₜ ℂ where
  toFun p := ⟨3 * p.re + p.im, 2 * p.im⟩
  invFun p := ⟨(p.re - p.im / 2) / 3, p.im / 2⟩
  left_inv p := by apply Complex.ext <;> dsimp <;> ring
  right_inv p := by apply Complex.ext <;> dsimp <;> ring
  continuous_toFun := by apply continuous_pair <;> fun_prop
  continuous_invFun := by apply continuous_pair <;> fun_prop

theorem F_re (p : ℂ) : (F p).re = -9 + 18 * p.re + 9 * p.im := rfl
theorem F_im (p : ℂ) : (F p).im = -8 * p.re + 9 * p.im := rfl
theorem E_re (p : ℂ) : (E p).re = 3 * p.re + p.im := rfl
theorem E_im (p : ℂ) : (E p).im = 2 * p.im := rfl
theorem F_inv_re (p : ℂ) :
    (F.symm p).re = (9 * (p.re + 9) - 9 * p.im) / 234 := rfl
theorem F_inv_im (p : ℂ) :
    (F.symm p).im = (8 * (p.re + 9) + 18 * p.im) / 234 := rfl

theorem F_affine (a b c : ℂ) (x y z : ℝ) (hs : x + y + z = 1) :
    F (x • a + y • b + z • c) = x • F a + y • F b + z • F c := by
  apply Complex.ext <;>
    simp only [F_re, F_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
  · linear_combination 9 * hs
  · ring

theorem E_affine (a b c : ℂ) (x y z : ℝ) (_ : x + y + z = 1) :
    E (x • a + y • b + z • c) = x • E a + y • E b + z • E c := by
  apply Complex.ext <;>
    simp only [E_re, E_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] <;> ring

theorem image_hull (f : ℂ → ℂ)
    (hf : ∀ (a b c : ℂ) (x y z : ℝ), x + y + z = 1 →
      f (x • a + y • b + z • c) = x • f a + y • f b + z • f c)
    (a b c : ℂ) : f '' hull a b c = hull (f a) (f b) (f c) := by
  simp only [MO307130Hull.hull_eq_barycentric]
  ext p
  constructor
  · rintro ⟨q, ⟨x, y, z, hx, hy, hz, hs, rfl⟩, rfl⟩
    exact ⟨x, y, z, hx, hy, hz, hs, hf a b c x y z hs⟩
  · rintro ⟨x, y, z, hx, hy, hz, hs, rfl⟩
    exact ⟨_, ⟨x, y, z, hx, hy, hz, hs, rfl⟩, hf a b c x y z hs⟩

def core : Set ℂ := hull A B C
def south : Set ℂ := hull P Q B
def east : Set ℂ := hull Q R C
def west : Set ℂ := hull R P A
def outer : Set ℂ := hull P Q R
def shell (j : Fin 3) : Set ℂ := ![south, east, west] j

theorem core_mem (p : ℂ) : p ∈ core ↔
    0 ≤ p.re ∧ 0 ≤ p.im ∧ p.re + p.im ≤ 1 := by
  rw [core, MO307130Hull.hull_iff _ _ _ _ (by norm_num [orient, A, B, C])]
  norm_num [orient, A, B, C]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem south_mem (p : ℂ) : p ∈ south ↔
    p.im ≤ 0 ∧ p.re + p.im ≤ 1 ∧ 0 ≤ 8 * (p.re + 9) + 18 * p.im := by
  rw [south, MO307130Hull.hull_iff _ _ _ _ (by norm_num [orient, P, Q, B])]
  norm_num [orient, P, Q, B]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem east_mem (p : ℂ) : p ∈ east ↔
    0 ≤ p.re ∧ 1 ≤ p.re + p.im ∧ 0 ≤ 9 * (9 - p.im) - 17 * p.re := by
  rw [east, MO307130Hull.hull_iff _ _ _ _ (by norm_num [orient, Q, R, C])]
  norm_num [orient, Q, R, C]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem west_mem (p : ℂ) : p ∈ west ↔
    p.re ≤ 0 ∧ 0 ≤ p.im ∧ 0 ≤ 9 * (9 - p.im) + 9 * p.re := by
  rw [west, MO307130Hull.hull_iff _ _ _ _ (by norm_num [orient, R, P, A])]
  norm_num [orient, R, P, A]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem outer_mem (p : ℂ) : p ∈ outer ↔
    0 ≤ 8 * (p.re + 9) + 18 * p.im ∧
    0 ≤ 9 * (9 - p.im) - 17 * p.re ∧ 0 ≤ 9 * (9 - p.im) + 9 * p.re := by
  rw [outer, MO307130Hull.hull_iff _ _ _ _ (by norm_num [orient, P, Q, R])]
  norm_num [orient, P, Q, R]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem image_core : F '' core = outer := by
  rw [core, image_hull F F_affine]
  have hA : F A = P := by apply Complex.ext <;> norm_num [F_re, F_im, A, P]
  have hB : F B = Q := by apply Complex.ext <;> norm_num [F_re, F_im, B, Q]
  have hC : F C = R := by apply Complex.ext <;> norm_num [F_re, F_im, C, R]
  rw [hA, hB, hC, outer]

theorem partition (p : ℂ) : p ∈ F '' core ↔ p ∈ core ∨ ∃ j : Fin 3, p ∈ shell j := by
  rw [image_core, outer_mem, core_mem]
  have hs : (∃ j : Fin 3, p ∈ shell j) ↔ p ∈ south ∨ p ∈ east ∨ p ∈ west := by
    rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
    simp [shell]
  rw [hs, south_mem, east_mem, west_mem]
  constructor
  · rintro ⟨hs, he, hw⟩
    rcases le_total 0 p.re with hx | hx <;>
      rcases le_total 0 p.im with hy | hy <;>
      rcases le_total (p.re + p.im) 1 with hxy | hxy
    all_goals first
      | exact Or.inl ⟨hx, hy, hxy⟩
      | exact Or.inr (Or.inl ⟨hy, hxy, hs⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨hx, hxy, he⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨hx, hy, hw⟩))
      | linarith
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩) <;>
      exact ⟨by linarith, by linarith, by linarith⟩

theorem core_subset_image : core ⊆ F '' core := fun p hp => (partition p).mpr (Or.inl hp)

theorem shell_subset_image (j : Fin 3) : shell j ⊆ F '' core :=
  fun p hp => (partition p).mpr (Or.inr ⟨j, hp⟩)

def line (a b c : ℝ) (p : ℂ) : ℝ := a * p.re + b * p.im + c

theorem interior_line_pos {s : Set ℂ} {a b c : ℝ} {v p : ℂ}
    (hv : 0 < line a b 0 v) (hs : ∀ q ∈ s, 0 ≤ line a b c q)
    (hp : p ∈ interior s) : 0 < line a b c p := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hnorm : 0 < ‖v‖ + 1 := by positivity
  have hprod : t * (‖v‖ + 1) = r / 2 := by
    dsimp [t]
    field_simp [hnorm.ne']
  have hd : dist (p - t • v) p = t * ‖v‖ := by
    rw [dist_eq_norm, show p - t • v - p = -(t • v) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le]
  have hlt : dist (p - t • v) p < r := by
    rw [hd]
    linarith
  have hstep : line a b c (p - t • v) = line a b c p - t * line a b 0 v := by
    simp only [line, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hmem : p - t • v ∈ s := hball (Metric.mem_ball.mpr hlt)
  have hgood := hs _ hmem
  rw [hstep] at hgood
  exact lt_of_lt_of_le (mul_pos ht hv) (sub_nonneg.mp hgood)

theorem interiors_disjoint_of_line {s t : Set ℂ} (a b c : ℝ) (v : ℂ)
    (hv : 0 < line a b 0 v)
    (hs : ∀ q ∈ s, 0 ≤ line a b c q) (ht : ∀ q ∈ t, line a b c q ≤ 0) :
    Disjoint (interior s) (interior t) := by
  rw [Set.disjoint_left]
  exact fun p hp hq => (not_lt_of_ge (ht p (interior_subset hq))) (interior_line_pos hv hs hp)

theorem core_south_disjoint : Disjoint (interior core) (interior south) := by
  apply interiors_disjoint_of_line 0 1 0 C (by norm_num [line, C])
  · intro p hp
    simpa [line] using ((core_mem p).mp hp).2.1
  · intro p hp
    simpa [line] using ((south_mem p).mp hp).1

theorem core_east_disjoint : Disjoint (interior core) (interior east) := by
  apply Disjoint.symm
  apply interiors_disjoint_of_line 1 1 (-1) B (by norm_num [line, B])
  · intro p hp
    have h := ((east_mem p).mp hp).2.1
    simp only [line, one_mul]
    linarith
  · intro p hp
    have h := ((core_mem p).mp hp).2.2
    simp only [line, one_mul]
    linarith

theorem core_west_disjoint : Disjoint (interior core) (interior west) := by
  apply interiors_disjoint_of_line 1 0 0 B (by norm_num [line, B])
  · intro p hp
    simpa [line] using ((core_mem p).mp hp).1
  · intro p hp
    simpa [line] using ((west_mem p).mp hp).1

theorem south_east_disjoint : Disjoint (interior south) (interior east) := by
  apply Disjoint.symm
  apply interiors_disjoint_of_line 1 1 (-1) B (by norm_num [line, B])
  · intro p hp
    have h := ((east_mem p).mp hp).2.1
    simp only [line, one_mul]
    linarith
  · intro p hp
    have h := ((south_mem p).mp hp).2.1
    simp only [line, one_mul]
    linarith

theorem south_west_disjoint : Disjoint (interior south) (interior west) := by
  apply Disjoint.symm
  apply interiors_disjoint_of_line 0 1 0 C (by norm_num [line, C])
  · intro p hp
    simpa [line] using ((west_mem p).mp hp).2.1
  · intro p hp
    simpa [line] using ((south_mem p).mp hp).1

theorem east_west_disjoint : Disjoint (interior east) (interior west) := by
  apply interiors_disjoint_of_line 1 0 0 B (by norm_num [line, B])
  · intro p hp
    simpa [line] using ((east_mem p).mp hp).1
  · intro p hp
    simpa [line] using ((west_mem p).mp hp).1

theorem core_shell_disjoint (j : Fin 3) : Disjoint (interior core) (interior (shell j)) := by
  fin_cases j
  · exact core_south_disjoint
  · exact core_east_disjoint
  · exact core_west_disjoint

theorem shell_disjoint (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (interior (shell i)) (interior (shell j)) := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · exact south_east_disjoint
  · exact south_west_disjoint
  · exact south_east_disjoint.symm
  · exact east_west_disjoint
  · exact south_west_disjoint.symm
  · exact east_west_disjoint.symm

noncomputable def level : ℕ → ℂ ≃ₜ ℂ
  | 0 => Homeomorph.refl ℂ
  | n + 1 => F.trans (level n)

theorem level_apply (n : ℕ) (p : ℂ) : level n p = (F^[n]) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, ← ih]
      rfl

theorem level_symm_succ (n : ℕ) (p : ℂ) :
    (level (n + 1)).symm p = F.symm ((level n).symm p) := rfl

theorem level_image_hull (n : ℕ) (a b c : ℂ) :
    level n '' hull a b c = hull (level n a) (level n b) (level n c) := by
  induction n generalizing a b c with
  | zero => simp [level]
  | succ n ih =>
      change (fun p => level n (F p)) '' hull a b c = _
      rw [← Set.image_image, image_hull F F_affine, ih]
      rfl

noncomputable def center : ℂ := ⟨9/26, 9/26⟩

noncomputable def quad (p : ℂ) : ℝ :=
  16 * (p.re - center.re)^2 + 18 * (p.re - center.re) * (p.im - center.im) +
    18 * (p.im - center.im)^2

theorem quad_inv (p : ℂ) : quad (F.symm p) = quad p / 234 := by
  unfold quad
  simp only [F_inv_re, F_inv_im, center]
  ring

theorem quad_level_symm (n : ℕ) (p : ℂ) :
    quad ((level n).symm p) = quad p / 234^n := by
  induction n with
  | zero => simp [level]
  | succ n ih => rw [level_symm_succ, quad_inv, ih, div_div, pow_succ]

theorem quad_bounds (p : ℂ) :
    7 * ((p.re - 9/26)^2 + (p.im - 9/26)^2) ≤ quad p := by
  unfold quad center
  dsimp
  nlinarith [sq_nonneg ((p.re - 9/26) + (p.im - 9/26)), sq_nonneg (p.im - 9/26)]

theorem small_quad_core (p : ℂ) (h : quad p ≤ 7/676) : p ∈ core := by
  have hb := quad_bounds p
  have hx : (p.re - 9/26)^2 ≤ (1/26)^2 := by nlinarith [sq_nonneg (p.im - 9/26)]
  have hy : (p.im - 9/26)^2 ≤ (1/26)^2 := by nlinarith [sq_nonneg (p.re - 9/26)]
  obtain ⟨hxl, hxu⟩ := abs_le_of_sq_le_sq' hx (by norm_num)
  obtain ⟨hyl, hyu⟩ := abs_le_of_sq_le_sq' hy (by norm_num)
  exact (core_mem p).mpr ⟨by linarith, by linarith, by linarith⟩

theorem level_exhausts (p : ℂ) : ∃ n, p ∈ level n '' core := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (quad p * 676 / 7) (show (1 : ℝ) < 234 by norm_num)
  refine ⟨n, (level n).symm p, small_quad_core _ ?_, (level n).apply_symm_apply p⟩
  rw [quad_level_symm, div_le_iff₀ (by positivity)]
  linarith

def stage (n : ℕ) : Set ℂ := level n '' core

def band (n : ℕ) (j : Fin 3) : Set ℂ := level n '' shell j

theorem stage_zero : stage 0 = core := by simp [stage, level]

theorem stage_succ (p : ℂ) (n : ℕ) :
    p ∈ stage (n + 1) ↔ p ∈ stage n ∨ ∃ j, p ∈ band n j := by
  unfold stage band
  change p ∈ (fun q => level n (F q)) '' core ↔ _
  rw [← Set.image_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases (partition q).mp hq with h | ⟨j, h⟩
    · exact Or.inl ⟨q, h, rfl⟩
    · exact Or.inr ⟨j, q, h, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨j, q, hq, rfl⟩)
    · exact ⟨q, core_subset_image hq, rfl⟩
    · exact ⟨q, shell_subset_image j hq, rfl⟩

theorem stage_monotone : Monotone stage :=
  monotone_nat_of_le_succ (fun n p hp => (stage_succ p n).mpr (Or.inl hp))

theorem band_subset (n : ℕ) (j : Fin 3) : band n j ⊆ stage (n + 1) :=
  fun p hp => (stage_succ p n).mpr (Or.inr ⟨j, hp⟩)

theorem stages_cover (p : ℂ) : p ∈ core ∨ ∃ n j, p ∈ band n j := by
  obtain ⟨n, hn⟩ := level_exhausts p
  induction n with
  | zero => exact Or.inl (stage_zero ▸ hn)
  | succ n ih =>
      rcases (stage_succ p n).mp hn with h | ⟨j, h⟩
      · exact ih h
      · exact Or.inr ⟨n, j, h⟩

theorem disjoint_images (f : ℂ ≃ₜ ℂ) {s t : Set ℂ}
    (h : Disjoint (interior s) (interior t)) :
    Disjoint (interior (f '' s)) (interior (f '' t)) := by
  rw [← f.image_interior, ← f.image_interior, Set.disjoint_left]
  rintro p ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
  have he := f.injective (hx'.trans hy'.symm)
  subst y
  exact Set.disjoint_left.mp h hx hy

theorem stage_band_disjoint (n : ℕ) (j : Fin 3) :
    Disjoint (interior (stage n)) (interior (band n j)) :=
  disjoint_images (level n) (core_shell_disjoint j)

theorem core_band_disjoint (n : ℕ) (j : Fin 3) :
    Disjoint (interior core) (interior (band n j)) := by
  rw [← stage_zero]
  exact (stage_band_disjoint n j).mono_left (interior_mono (stage_monotone (Nat.zero_le n)))

theorem band_same_disjoint (n : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (interior (band n i)) (interior (band n j)) :=
  disjoint_images (level n) (shell_disjoint i j hij)

theorem band_later_disjoint (n m : ℕ) (i j : Fin 3) (hnm : n < m) :
    Disjoint (interior (band n i)) (interior (band m j)) :=
  (stage_band_disjoint m j).mono_left
    (interior_mono ((band_subset n i).trans (stage_monotone (Nat.succ_le_of_lt hnm))))

end MO307130Affine

/-!
# Exact certificates for the fixed affine shells in MathOverflow 307130

The linear map is fixed throughout the construction. The quadratic form
`16x² + 18xy + 18y²` scales by 234. Modulo 169 the iterated map is
a unit multiple of its second iterate from then on, which distinguishes
all nine lengths and signed cotangents in each shell. Modulo 13 the
numerators of the cotangents remain nonzero, which separates shells.
-/

namespace MO307130Fixed

abbrev Point (R : Type) := R × R

def M {R : Type} [Ring R] (p : Point R) : Point R :=
  (18 * p.1 + 9 * p.2, -8 * p.1 + 9 * p.2)

def E {R : Type} [Ring R] (p : Point R) : Point R := (3 * p.1 + p.2, 2 * p.2)

def orbit {R : Type} [Ring R] : ℕ → Point R → Point R
  | 0, p => p
  | n + 1, p => M (orbit n p)

def scale {R : Type} [Ring R] (c : R) (p : Point R) : Point R :=
  (c * p.1, c * p.2)

def dot {R : Type} [Ring R] (p q : Point R) : R := p.1 * q.1 + p.2 * q.2

def det {R : Type} [Ring R] (p q : Point R) : R := p.1 * q.2 - p.2 * q.1

def length {R : Type} [Ring R] (p : Point R) : R := dot p p

def quadratic {R : Type} [Ring R] (p : Point R) : R :=
  16 * p.1 ^ 2 + 18 * p.1 * p.2 + 18 * p.2 ^ 2

def firstEdge : Fin 9 → Point ℤ :=
  ![(18, -8), (-8, 8), (-10, 0), (-9, 17), (0, -8), (9, -9), (-9, -9), (9, 0), (0, 9)]

def secondEdge : Fin 9 → Point ℤ :=
  ![(10, 0), (-18, 8), (8, -8), (-9, 9), (9, -17), (0, 8), (0, -9), (9, 9), (-9, 0)]

def cornerArea (i : Fin 9) : ℤ := 6 * det (firstEdge i) (secondEdge i)

theorem quadratic_step {R : Type} [CommRing R] (p : Point R) :
    quadratic (M p) = 234 * quadratic p := by
  simp only [quadratic, M]
  ring

theorem quadratic_orbit {R : Type} [CommRing R] (n : ℕ) (p : Point R) :
    quadratic (orbit n p) = 234 ^ n * quadratic p := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
      simp only [orbit, quadratic_step, ih, pow_succ]
      ring

theorem determinant_step {R : Type} [CommRing R] (p q : Point R) :
    det (M p) (M q) = 234 * det p q := by
  simp only [det, M]
  ring

theorem determinant_orbit {R : Type} [CommRing R] (n : ℕ) (p q : Point R) :
    det (orbit n p) (orbit n q) = 234 ^ n * det p q := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
      simp only [orbit, determinant_step, ih, pow_succ]
      ring

theorem determinant_embedding {R : Type} [CommRing R] (p q : Point R) :
    det (E p) (E q) = 6 * det p q := by
  simp only [det, E]
  ring

theorem compare_quadratic (p : Point ℤ) :
    quadratic p ≤ 5 * length (E p) ∧ length (E p) ≤ quadratic p := by
  unfold quadratic length dot E
  constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 + p.2)]

theorem template_bounds : ∀ i, 1000 ≤ quadratic (firstEdge i) ∧
    quadratic (firstEdge i) ≤ 5000 := by
  decide

theorem template_area_pos : ∀ i, 0 < cornerArea i := by
  decide

def squaredLength (n : ℕ) (i : Fin 9) : ℤ := length (E (orbit n (firstEdge i)))

def angleNumerator (n : ℕ) (i : Fin 9) : ℤ :=
  dot (E (orbit n (firstEdge i))) (E (orbit n (secondEdge i)))

def angleDenominator (n : ℕ) (i : Fin 9) : ℤ := 234 ^ n * cornerArea i

theorem length_bounds (n : ℕ) (i : Fin 9) :
    1000 * (234 : ℤ) ^ n ≤ 5 * squaredLength n i ∧
    squaredLength n i ≤ 5000 * (234 : ℤ) ^ n := by
  obtain ⟨hl, hh⟩ := template_bounds i
  obtain ⟨h₁, h₂⟩ := compare_quadratic (orbit n (firstEdge i))
  rw [quadratic_orbit] at h₁ h₂
  suffices 1000 * (234 : ℤ) ^ n ≤ 5 * length (E (orbit n (firstEdge i))) ∧
      length (E (orbit n (firstEdge i))) ≤ 5000 * (234 : ℤ) ^ n by
    exact this
  constructor
  · rw [mul_comm 1000]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans h₁
  · rw [mul_comm 5000]
    exact h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem lengths_separate_shells (n m : ℕ) (hnm : n < m) (i j : Fin 9) :
    squaredLength n i < squaredLength m j := by
  have hpow : (234 : ℤ) ^ (n + 1) ≤ 234 ^ m :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hnm)
  rw [pow_succ] at hpow
  have h₁ := (length_bounds n i).2
  have h₂ := (length_bounds m j).1
  have hp : (0 : ℤ) < 234 ^ n := by positivity
  nlinarith only [hpow, h₁, h₂, hp]

def reduce (q : ℕ) (p : Point ℤ) : Point (ZMod q) := ((p.1 : ZMod q), (p.2 : ZMod q))

theorem reduce_M (q : ℕ) (p : Point ℤ) : reduce q (M p) = M (reduce q p) := by
  ext <;> simp [reduce, M]

theorem reduce_E (q : ℕ) (p : Point ℤ) : reduce q (E p) = E (reduce q p) := by
  ext <;> simp [reduce, E]

theorem reduce_dot (q : ℕ) (p r : Point ℤ) :
    ((dot p r : ℤ) : ZMod q) = dot (reduce q p) (reduce q r) := by
  simp [reduce, dot]

theorem reduce_orbit (q n : ℕ) (p : Point ℤ) :
    reduce q (orbit n p) = orbit n (reduce q p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [orbit, reduce_M, ih]

theorem M_scale {R : Type} [CommRing R] (c : R) (p : Point R) :
    M (scale c p) = scale c (M p) := by
  apply Prod.ext <;> simp only [M, scale] <;> ring

theorem E_scale {R : Type} [CommRing R] (c : R) (p : Point R) :
    E (scale c p) = scale c (E p) := by
  apply Prod.ext <;> simp only [E, scale] <;> ring

theorem dot_scale {R : Type} [CommRing R] (c : R) (p r : Point R) :
    dot (scale c p) (scale c r) = c ^ 2 * dot p r := by
  simp only [dot, scale]
  ring

theorem period_13 (p : Point (ZMod 13)) : orbit 2 p = orbit 1 p := by
  have hz : (13 : ZMod 13) = 0 := by decide
  apply Prod.ext
  · simp only [orbit, M]
    linear_combination (18 * p.1 + 18 * p.2) * hz
  · simp only [orbit, M]
    linear_combination (-16 * p.1) * hz

theorem orbit_13 (n : ℕ) (p : Point (ZMod 13)) :
    orbit (n + 1) p = orbit 1 p := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change M (orbit (n + 1) p) = orbit 1 p
      rw [ih]
      exact period_13 p

theorem period_169 (p : Point (ZMod 169)) :
    orbit 3 p = scale 131 (orbit 2 p) := by
  have hz : (169 : ZMod 169) = 0 := by decide
  apply Prod.ext
  · simp only [orbit, M, scale]
    linear_combination (-180 * p.1 - 162 * p.2) * hz
  · simp only [orbit, M, scale]
    linear_combination (144 * p.1 - 18 * p.2) * hz

theorem orbit_169_step (n : ℕ) (p : Point (ZMod 169)) :
    orbit (n + 3) p = scale 131 (orbit (n + 2) p) := by
  induction n with
  | zero => exact period_169 p
  | succ n ih =>
      change M (orbit (n + 3) p) = scale 131 (M (orbit (n + 2) p))
      rw [ih, M_scale]

theorem angleNumerator_mod (q n : ℕ) (i : Fin 9) :
    (angleNumerator n i : ZMod q) =
      dot (E (orbit n (reduce q (firstEdge i)))) (E (orbit n (reduce q (secondEdge i)))) := by
  simp only [angleNumerator, reduce_dot, reduce_E, reduce_orbit]

theorem squaredLength_mod (q n : ℕ) (i : Fin 9) :
    (squaredLength n i : ZMod q) =
      length (E (orbit n (reduce q (firstEdge i)))) := by
  simp only [squaredLength, length, reduce_dot, reduce_E, reduce_orbit]

theorem angle_initial_mod13 : ∀ i, (angleNumerator 1 i : ZMod 13) ≠ 0 := by
  decide

theorem area_mod13 : ∀ i, (cornerArea i : ZMod 13) ≠ 0 := by
  decide

theorem angle_nonzero_mod13 (n : ℕ) (i : Fin 9) :
    (angleNumerator (n + 1) i : ZMod 13) ≠ 0 := by
  rw [angleNumerator_mod, orbit_13 n (reduce 13 (firstEdge i)),
    orbit_13 n (reduce 13 (secondEdge i)), ← angleNumerator_mod]
  exact angle_initial_mod13 i

theorem length_distinct_mod169_base :
    ∀ i j, i ≠ j → (squaredLength 2 i : ZMod 169) ≠ (squaredLength 2 j : ZMod 169) := by
  decide

theorem angle_distinct_mod169_base :
    ∀ i j, i ≠ j →
      (angleNumerator 2 i : ZMod 169) * (cornerArea j : ZMod 169) ≠
        (angleNumerator 2 j : ZMod 169) * (cornerArea i : ZMod 169) := by
  decide

theorem cancel_131_squared {a b : ZMod 169} (h : 131 ^ 2 * a = 131 ^ 2 * b) : a = b := by
  have hu : (40 : ZMod 169) ^ 2 * 131 ^ 2 = 1 := by decide
  calc
    a = 1 * a := by simp
    _ = 40 ^ 2 * (131 ^ 2 * a) := by rw [← mul_assoc, hu]
    _ = 40 ^ 2 * (131 ^ 2 * b) := congrArg (fun x => 40 ^ 2 * x) h
    _ = b := by rw [← mul_assoc, hu, one_mul]

theorem squaredLength_mod169_step (n : ℕ) (i : Fin 9) :
    (squaredLength (n + 3) i : ZMod 169) = 131 ^ 2 * (squaredLength (n + 2) i : ZMod 169) := by
  rw [squaredLength_mod, squaredLength_mod, orbit_169_step, E_scale]
  exact dot_scale _ _ _

theorem angle_mod169_step (n : ℕ) (i : Fin 9) :
    (angleNumerator (n + 3) i : ZMod 169) = 131 ^ 2 * (angleNumerator (n + 2) i : ZMod 169) := by
  rw [angleNumerator_mod, angleNumerator_mod, orbit_169_step, orbit_169_step, E_scale, E_scale]
  exact dot_scale _ _ _

theorem length_distinct_mod169 (n : ℕ) (i j : Fin 9) (hij : i ≠ j) :
    (squaredLength (n + 2) i : ZMod 169) ≠ (squaredLength (n + 2) j : ZMod 169) := by
  induction n with
  | zero => exact length_distinct_mod169_base i j hij
  | succ n ih =>
      change (squaredLength (n + 3) i : ZMod 169) ≠ (squaredLength (n + 3) j : ZMod 169)
      rw [squaredLength_mod169_step, squaredLength_mod169_step]
      exact fun he => ih (cancel_131_squared he)

theorem angle_distinct_mod169 (n : ℕ) (i j : Fin 9) (hij : i ≠ j) :
    (angleNumerator (n + 2) i : ZMod 169) * (cornerArea j : ZMod 169) ≠
      (angleNumerator (n + 2) j : ZMod 169) * (cornerArea i : ZMod 169) := by
  induction n with
  | zero => exact angle_distinct_mod169_base i j hij
  | succ n ih =>
      change (angleNumerator (n + 3) i : ZMod 169) * (cornerArea j : ZMod 169) ≠
        (angleNumerator (n + 3) j : ZMod 169) * (cornerArea i : ZMod 169)
      rw [angle_mod169_step, angle_mod169_step, mul_assoc, mul_assoc]
      exact fun he => ih (cancel_131_squared he)

theorem length_distinct (n : ℕ) (i j : Fin 9) (hij : i ≠ j) :
    squaredLength n i ≠ squaredLength n j := by
  have h₀ : ∀ a b, a ≠ b → squaredLength 0 a ≠ squaredLength 0 b := by decide
  have h₁ : ∀ a b, a ≠ b → squaredLength 1 a ≠ squaredLength 1 b := by decide
  rcases n with _ | _ | n
  · exact h₀ i j hij
  · exact h₁ i j hij
  · intro he
    exact length_distinct_mod169 n i j hij (congrArg (fun x : ℤ => (x : ZMod 169)) he)

theorem angle_distinct (n : ℕ) (i j : Fin 9) (hij : i ≠ j) :
    angleNumerator n i * angleDenominator n j ≠ angleNumerator n j * angleDenominator n i := by
  have h₀ : ∀ a b, a ≠ b →
      angleNumerator 0 a * cornerArea b ≠ angleNumerator 0 b * cornerArea a := by decide
  have h₁ : ∀ a b, a ≠ b →
      angleNumerator 1 a * cornerArea b ≠ angleNumerator 1 b * cornerArea a := by decide
  intro he
  have hp : (234 : ℤ) ^ n ≠ 0 := by positivity
  have hcancel : (234 : ℤ) ^ n * (angleNumerator n i * cornerArea j) =
      234 ^ n * (angleNumerator n j * cornerArea i) := by
    simp only [angleDenominator] at he
    linear_combination he
  have hd := mul_left_cancel₀ hp hcancel
  rcases n with _ | _ | n
  · exact h₀ i j hij hd
  · exact h₁ i j hij hd
  · apply angle_distinct_mod169 n i j hij
    simpa only [Int.cast_mul] using congrArg (fun x : ℤ => (x : ZMod 169)) hd

theorem angle_cross_level (n m : ℕ) (hnm : n < m) (i j : Fin 9) :
    angleNumerator n i * angleDenominator m j ≠ angleNumerator m j * angleDenominator n i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hnm)
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro he
  have hp : (234 : ℤ) ^ n ≠ 0 := by positivity
  have hexp : n + 1 + k = n + (k + 1) := by omega
  have hcancel : (234 : ℤ) ^ n *
      (angleNumerator n i * (234 ^ (k + 1) * cornerArea j)) =
      234 ^ n * (angleNumerator (n + 1 + k) j * cornerArea i) := by
    simp only [angleDenominator, hexp, pow_add] at he
    simp only [hexp]
    linear_combination he
  have hd := mul_left_cancel₀ hp hcancel
  have hz : (234 : ZMod 13) = 0 := by decide
  have hm := congrArg (fun x : ℤ => (x : ZMod 13)) hd
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hz, zero_pow (Nat.succ_ne_zero _),
    zero_mul, mul_zero] at hm
  rw [hexp, ← Nat.add_assoc] at hm
  exact mul_ne_zero (angle_nonzero_mod13 (n + k) j) (area_mod13 i) hm.symm

theorem area_bounds : ∀ i, 432 ≤ cornerArea i ∧ cornerArea i ≤ 486 := by decide

theorem area_distinct_templates : ∀ i j : Fin 9,
    i.val / 3 ≠ j.val / 3 → cornerArea i ≠ cornerArea j := by
  decide

theorem area_separate_shells (n m : ℕ) (hnm : n < m) (i j : Fin 9) :
    angleDenominator n i < angleDenominator m j := by
  have hpow : (234 : ℤ) ^ (n + 1) ≤ 234 ^ m :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hnm)
  rw [pow_succ] at hpow
  have hp : (0 : ℤ) < 234 ^ n := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (area_bounds i).2 hp.le
  have h₂ := mul_le_mul_of_nonneg_left (area_bounds j).1 (show (0 : ℤ) ≤ 234 ^ m by positivity)
  unfold angleDenominator
  nlinarith only [hpow, h₁, h₂, hp]

def coreSquaredLength : Fin 3 → ℤ := ![9, 8, 5]

def coreAngleNumerator : Fin 3 → ℤ := ![3, 6, 2]

theorem core_length_separate (i : Fin 3) (n : ℕ) (j : Fin 9) :
    coreSquaredLength i < squaredLength n j := by
  have hj := (length_bounds n j).1
  have hi : ∀ a, coreSquaredLength a ≤ 9 := by decide
  have hp : (1 : ℤ) ≤ 234 ^ n := one_le_pow₀ (by norm_num)
  linarith [hi i]

theorem core_angle_separate (i : Fin 3) (n : ℕ) (j : Fin 9) :
    coreAngleNumerator i * angleDenominator n j ≠ angleNumerator n j * 6 := by
  have h₀ : ∀ a b, coreAngleNumerator a * angleDenominator 0 b ≠
      angleNumerator 0 b * 6 := by decide
  rcases n with _ | n
  · exact h₀ i j
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    intro he
    have hz : (234 : ZMod 13) = 0 := by decide
    have hb : (6 : ZMod 13) ≠ 0 := by decide
    have hm := congrArg (fun x : ℤ => (x : ZMod 13)) he
    simp only [angleDenominator, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hz,
      zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero] at hm
    exact mul_ne_zero (angle_nonzero_mod13 n j) hb hm.symm

end MO307130Fixed

namespace MO307130Computable

open Function

def core : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]

def templates : Fin 3 → Fin 3 → ℤ × ℤ :=
  ![![(-9, 0), (9, -8), (1, 0)], ![(9, -8), (0, 9), (0, 1)],
    ![(0, 9), (-9, 0), (0, 0)]]

def F_Z (u : ℤ × ℤ) : ℤ × ℤ :=
  (-9 + 18 * u.1 + 9 * u.2, -8 * u.1 + 9 * u.2)

def E_Z (u : ℤ × ℤ) : ℤ × ℤ :=
  (3 * u.1 + u.2, 2 * u.2)

def tile : ℕ → Fin 3 → ℤ × ℤ
  | 0, i => E_Z (core i)
  | n + 1, i => E_Z ((F_Z^[n / 3]) (templates ⟨n % 3, by omega⟩ i))

private abbrev Signed := ℕ × ℕ
private abbrev State := Signed × Signed

private def readSigned (v : Signed) : ℤ := (v.1 : ℤ) - v.2
private def readState (v : State) : ℤ × ℤ := (readSigned v.1, readSigned v.2)

private def writeSigned (x : ℤ) : Signed := (x.toNat, (-x).toNat)
private def writeState (v : ℤ × ℤ) : State := (writeSigned v.1, writeSigned v.2)

private theorem read_writeSigned (x : ℤ) : readSigned (writeSigned x) = x := by
  unfold readSigned writeSigned
  omega

private theorem read_writeState (v : ℤ × ℤ) : readState (writeState v) = v := by
  simp [readState, writeState, read_writeSigned]

private def F_N (v : State) : State :=
  ((18 * v.1.1 + 9 * v.2.1, 9 + 18 * v.1.2 + 9 * v.2.2),
   (8 * v.1.2 + 9 * v.2.1, 8 * v.1.1 + 9 * v.2.2))

private def E_N (v : State) : State :=
  ((3 * v.1.1 + v.2.1, 3 * v.1.2 + v.2.2), (2 * v.2.1, 2 * v.2.2))

private theorem read_F (v : State) : readState (F_N v) = F_Z (readState v) := by
  apply Prod.ext <;> simp only [F_N, F_Z, readState, readSigned, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] <;> ring

private theorem read_E (v : State) : readState (E_N v) = E_Z (readState v) := by
  apply Prod.ext <;> simp only [E_N, E_Z, readState, readSigned, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] <;> ring

private theorem read_iter (n : ℕ) (v : State) :
    readState ((F_N^[n]) v) = (F_Z^[n]) (readState v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, read_F]

private theorem mulConst {α : Type} [Primcodable α] (c : ℕ) {f : α → ℕ}
    (hf : Primrec f) : Primrec (fun a => c * f a) :=
  Primrec.nat_mul.comp (Primrec.const c) hf

private theorem F_N_primrec : Primrec F_N := by
  have xp : Primrec (fun v : State => v.1.1) := Primrec.fst.comp Primrec.fst
  have xn : Primrec (fun v : State => v.1.2) := Primrec.snd.comp Primrec.fst
  have yp : Primrec (fun v : State => v.2.1) := Primrec.fst.comp Primrec.snd
  have yn : Primrec (fun v : State => v.2.2) := Primrec.snd.comp Primrec.snd
  exact ((Primrec.nat_add.comp (mulConst 18 xp) (mulConst 9 yp)).pair
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 9) (mulConst 18 xn))
      (mulConst 9 yn))).pair
    ((Primrec.nat_add.comp (mulConst 8 xn) (mulConst 9 yp)).pair
     (Primrec.nat_add.comp (mulConst 8 xp) (mulConst 9 yn)))

private theorem E_N_primrec : Primrec E_N := by
  have xp : Primrec (fun v : State => v.1.1) := Primrec.fst.comp Primrec.fst
  have xn : Primrec (fun v : State => v.1.2) := Primrec.snd.comp Primrec.fst
  have yp : Primrec (fun v : State => v.2.1) := Primrec.fst.comp Primrec.snd
  have yn : Primrec (fun v : State => v.2.2) := Primrec.snd.comp Primrec.snd
  exact ((Primrec.nat_add.comp (mulConst 3 xp) yp).pair
    (Primrec.nat_add.comp (mulConst 3 xn) yn)).pair ((mulConst 2 yp).pair (mulConst 2 yn))

private def selectTemplate (n : ℕ) (i : Fin 3) : State :=
  writeState (templates ⟨n % 3, by omega⟩ i)

private theorem selectTemplate_primrec (i : Fin 3) : Primrec (fun n => selectTemplate n i) := by
  have hmod : Primrec (fun n : ℕ => n % 3) := Primrec.nat_mod.comp Primrec.id (Primrec.const 3)
  have hzero : PrimrecPred (fun n : ℕ => n % 3 = 0) := Primrec.eq.comp hmod (Primrec.const 0)
  have hone : PrimrecPred (fun n : ℕ => n % 3 = 1) := Primrec.eq.comp hmod (Primrec.const 1)
  have hchoose : Primrec (fun n : ℕ =>
      if n % 3 = 0 then writeState (templates 0 i)
      else if n % 3 = 1 then writeState (templates 1 i) else writeState (templates 2 i)) :=
    Primrec.ite hzero (Primrec.const _) (Primrec.ite hone (Primrec.const _) (Primrec.const _))
  apply hchoose.of_eq
  intro n
  by_cases h0 : n % 3 = 0
  · simp [selectTemplate, h0]
  by_cases h1 : n % 3 = 1
  · simp [selectTemplate, h1]
  · have hfin : (⟨n % 3, by omega⟩ : Fin 3) = 2 := Fin.ext (by change n % 3 = 2; omega)
    simp [selectTemplate, h0, h1, hfin]

private def tileN : ℕ → Fin 3 → State
  | 0, i => E_N (writeState (core i))
  | n + 1, i => E_N ((F_N^[n / 3]) (selectTemplate n i))

private theorem tileN_spec (n : ℕ) (i : Fin 3) : readState (tileN n i) = tile n i := by
  cases n <;> simp [tileN, tile, selectTemplate, read_E, read_iter, read_writeState]

private theorem tileN_primrec (i : Fin 3) : Primrec (fun n => tileN n i) := by
  have hdiv : Primrec (fun n : ℕ => n / 3) := Primrec.nat_div.comp Primrec.id (Primrec.const 3)
  have hstep : Primrec₂ (fun (_ : ℕ) => F_N) := F_N_primrec.comp Primrec.snd
  have hiter := Primrec.nat_iterate hdiv (selectTemplate_primrec i) hstep
  apply (Primrec.nat_casesOn₁ (E_N (writeState (core i))) (E_N_primrec.comp hiter)).of_eq
  intro n
  cases n <;> rfl

private def codeSigned (v : Signed) : ℕ :=
  if v.2 ≤ v.1 then 2 * (v.1 - v.2) else 2 * (v.2 - v.1 - 1) + 1

private theorem codeSigned_primrec : Primrec codeSigned := by
  unfold codeSigned
  exact Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (mulConst 2 (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.nat_add.comp
      (mulConst 2 (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
        (Primrec.const 1))) (Primrec.const 1))

private theorem codeSigned_spec (v : Signed) :
    codeSigned v = Encodable.encode (readSigned v) := by
  change codeSigned v = Equiv.intEquivNat (readSigned v)
  by_cases h : v.2 ≤ v.1
  · have hv : readSigned v = Int.ofNat (v.1 - v.2) := by
      exact (Nat.cast_sub h).symm
    rw [codeSigned, if_pos h, hv]
    rfl
  · have hv : readSigned v = Int.negSucc (v.2 - v.1 - 1) := by
      unfold readSigned
      omega
    simp [codeSigned, h, hv, Equiv.intEquivNat, Equiv.intEquivNatSumNat, Nat.mul_comm]

theorem computable : ∀ i : Fin 3, Computable (fun n => tile n i) := by
  intro i
  have hr : Primrec readSigned := Primrec.encode_iff.mpr (codeSigned_primrec.of_eq codeSigned_spec)
  have hs : Primrec readState := (hr.comp Primrec.fst).pair (hr.comp Primrec.snd)
  exact (hs.comp (tileN_primrec i)).to_comp.of_eq (fun n => tileN_spec n i)

end MO307130Computable

namespace MO307130ComplexAngle

open InnerProductGeometry

private theorem components (a b : ℂ) (hdet : 0 ≤ a.re * b.im - a.im * b.re) :
    Real.cos (angle a b) * (‖a‖ * ‖b‖) = a.re * b.re + a.im * b.im ∧
    Real.sin (angle a b) * (‖a‖ * ‖b‖) = a.re * b.im - a.im * b.re := by
  have realDot : inner ℝ a b = a.re * b.re + a.im * b.im := by
    rw [real_inner_eq_re_inner ℂ]
    change (b * (star a)).re = _
    simp [Complex.mul_re, mul_comm]
  have hcos := (cos_angle_mul_norm_mul_norm a b).trans realDot
  refine ⟨hcos, ?_⟩
  have pyth : (‖a‖ * ‖b‖) ^ 2 =
      (a.re * b.re + a.im * b.im) ^ 2 + (a.re * b.im - a.im * b.re) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    ring
  have unit : Real.sin (angle a b) ^ 2 = 1 - Real.cos (angle a b) ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq (angle a b)]
  have hsquare : (Real.sin (angle a b) * (‖a‖ * ‖b‖)) ^ 2 = (a.re * b.im - a.im * b.re) ^ 2 := by
    calc
      _ = (1 - Real.cos (angle a b) ^ 2) * (‖a‖ * ‖b‖) ^ 2 := by rw [mul_pow, unit]
      _ = (‖a‖ * ‖b‖) ^ 2 - (Real.cos (angle a b) * (‖a‖ * ‖b‖)) ^ 2 := by ring
      _ = _ := by rw [hcos, pyth]; ring
  exact (sq_eq_sq₀ (mul_nonneg (sin_angle_nonneg a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hdet).mp hsquare

/-- At two positively oriented corners, equal angles give equal signed cotangents. -/
theorem cross_mul_of_angle_eq (a b c d : ℂ)
    (hab : 0 < a.re * b.im - a.im * b.re) (hcd : 0 < c.re * d.im - c.im * d.re)
    (h : angle a b = angle c d) :
    (a.re * b.re + a.im * b.im) * (c.re * d.im - c.im * d.re) =
    (c.re * d.re + c.im * d.im) * (a.re * b.im - a.im * b.re) := by
  obtain ⟨abCos, abSin⟩ := components a b hab.le
  obtain ⟨cdCos, cdSin⟩ := components c d hcd.le
  rw [← abCos, ← abSin, ← cdCos, ← cdSin, h]
  ring

end MO307130ComplexAngle

open Set Function

namespace OMA.S_mo_307130

namespace Construction

open MO307130Computable (tile templates F_Z E_Z)
open MO307130Fixed (M orbit dot det length firstEdge secondEdge cornerArea squaredLength
  angleNumerator angleDenominator coreSquaredLength coreAngleNumerator)
open MO307130Affine (F E level band shell A B C P Q R)
open MO307130Hull (hull)

def lattice (v : ℤ × ℤ) : ℂ := ⟨v.1, v.2⟩

def delta (v w : ℤ × ℤ) : ℤ × ℤ := (v.1 - w.1, v.2 - w.2)

def block (n : ℕ) : Fin 3 := ⟨n % 3, by omega⟩

def slot (j i : Fin 3) : Fin 9 := ⟨j.val * 3 + i.val, by omega⟩

theorem slot_div (j i : Fin 3) : (slot j i).val / 3 = j.val := by
  change (j.val * 3 + i.val) / 3 = j.val
  have hi := i.isLt
  omega

theorem slot_div_ne {a b i j : Fin 3} (h : a ≠ b) :
    (slot a i).val / 3 ≠ (slot b j).val / 3 := by
  rw [slot_div, slot_div]
  exact fun he => h (Fin.ext he)

theorem lattice_F (p : ℤ × ℤ) : lattice (F_Z p) = F (lattice p) := by
  apply Complex.ext <;> simp [lattice, F_Z, MO307130Affine.F_re, MO307130Affine.F_im]

theorem lattice_E (p : ℤ × ℤ) : lattice (E_Z p) = E (lattice p) := by
  apply Complex.ext <;> simp [lattice, E_Z, MO307130Affine.E_re, MO307130Affine.E_im]

theorem lattice_iterate (n : ℕ) (p : ℤ × ℤ) :
    lattice ((F_Z^[n]) p) = level n (lattice p) := by
  rw [MO307130Affine.level_apply]
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, lattice_F]

theorem delta_F (p q : ℤ × ℤ) : delta (F_Z p) (F_Z q) = M (delta p q) := by
  apply Prod.ext <;> simp only [delta, F_Z, M] <;> ring

theorem delta_E (p q : ℤ × ℤ) :
    delta (E_Z p) (E_Z q) = MO307130Fixed.E (delta p q) := by
  apply Prod.ext <;> simp only [delta, E_Z, MO307130Fixed.E] <;> ring

theorem delta_iterate (n : ℕ) (p q : ℤ × ℤ) :
    delta ((F_Z^[n]) p) ((F_Z^[n]) q) = orbit n (delta p q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', delta_F, ih]
      rfl

theorem lattice_delta (p q : ℤ × ℤ) :
    lattice (delta p q) = lattice p - lattice q := by
  apply Complex.ext <;> simp [lattice, delta]

theorem range_triple {X : Type*} (f : Fin 3 → X) :
    Set.range f = {f 0, f 1, f 2} := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem region_hull (T : Tile) : region T = hull (vertex T 0) (vertex T 1) (vertex T 2) := by
  unfold region hull
  rw [range_triple]

theorem core_vertices :
    lattice (MO307130Computable.core 0) = A ∧ lattice (MO307130Computable.core 1) = B ∧
      lattice (MO307130Computable.core 2) = C := by
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> norm_num [lattice, MO307130Computable.core, A]
  · apply Complex.ext <;> norm_num [lattice, MO307130Computable.core, B]
  · change lattice (0, 1) = C
    apply Complex.ext <;> norm_num [lattice, C]

theorem shell_hull (j : Fin 3) :
    shell j = hull (lattice (templates j 0)) (lattice (templates j 1)) (lattice (templates j 2)) := by
  have hP : lattice (-9, 0) = P := by
    apply Complex.ext <;> norm_num [lattice, P]
  have hQ : lattice (9, -8) = Q := by
    apply Complex.ext <;> norm_num [lattice, Q]
  have hR : lattice (0, 9) = R := by
    apply Complex.ext <;> norm_num [lattice, R]
  have hA : lattice (0, 0) = A := core_vertices.1
  have hB : lattice (1, 0) = B := core_vertices.2.1
  have hC : lattice (0, 1) = C := core_vertices.2.2
  fin_cases j <;> simp [shell, MO307130Affine.south, MO307130Affine.east, MO307130Affine.west,
    templates, hP, hQ, hR, hA, hB, hC]

theorem vertex_core (i : Fin 3) :
    vertex (tile 0) i = E (lattice (MO307130Computable.core i)) := lattice_E _

theorem vertex_shell (n : ℕ) (i : Fin 3) :
    vertex (tile (n + 1)) i = E (level (n / 3) (lattice (templates (block n) i))) := by
  change lattice (E_Z ((F_Z^[n/3]) (templates (block n) i))) = _
  rw [lattice_E, lattice_iterate]

theorem region_core : region (tile 0) = E '' MO307130Affine.core := by
  rw [region_hull, vertex_core, vertex_core, vertex_core, core_vertices.1, core_vertices.2.1,
    core_vertices.2.2, MO307130Affine.core,
    MO307130Affine.image_hull E MO307130Affine.E_affine]

theorem region_shell (n : ℕ) :
    region (tile (n+1)) = E '' band (n / 3) (block n) := by
  rw [region_hull, vertex_shell, vertex_shell, vertex_shell, band, shell_hull,
    MO307130Affine.level_image_hull, MO307130Affine.image_hull E MO307130Affine.E_affine]

theorem cover (p : ℂ) : ∃ n, p ∈ region (tile n) := by
  rcases MO307130Affine.stages_cover (E.symm p) with h | ⟨n, j, h⟩
  · refine ⟨0, ?_⟩
    rw [region_core]
    exact ⟨E.symm p, h, E.apply_symm_apply p⟩
  · have hj := j.isLt
    have hlevel : (3*n + j.val) / 3 = n := by omega
    have hblock : block (3*n + j.val) = j := by
      apply Fin.ext
      change (3*n + j.val) % 3 = j.val
      omega
    refine ⟨3*n+j.val+1, ?_⟩
    rw [region_shell, hlevel, hblock]
    exact ⟨E.symm p, h, E.apply_symm_apply p⟩

theorem block_ne_of_same_level {m n : ℕ} (hmn : m ≠ n) (hlevel : m / 3 = n / 3) :
    block m ≠ block n := by
  intro he
  have hh : m % 3 = n % 3 := congrArg Fin.val he
  omega

theorem disjoint_forward (m n : ℕ) (hmn : m < n) :
    Disjoint (interior (region (tile m))) (interior (region (tile n))) := by
  rcases m with _ | m <;> rcases n with _ | n
  · omega
  · rw [region_core, region_shell]
    exact MO307130Affine.disjoint_images E (MO307130Affine.core_band_disjoint _ _)
  · omega
  · rw [region_shell, region_shell]
    apply MO307130Affine.disjoint_images E
    have hlevel : m / 3 ≤ n / 3 := by omega
    rcases lt_or_eq_of_le hlevel with h | h
    · exact MO307130Affine.band_later_disjoint _ _ _ _ h
    · rw [← h]
      exact MO307130Affine.band_same_disjoint _ _ _ (block_ne_of_same_level (by omega) h)

def edge1 (n : ℕ) (i : Fin 3) : ℤ × ℤ := delta (tile n (i+1)) (tile n i)
def edge2 (n : ℕ) (i : Fin 3) : ℤ × ℤ := delta (tile n (i+2)) (tile n i)

theorem template_first (j i : Fin 3) :
    delta (templates j (i+1)) (templates j i) = firstEdge (slot j i) := by
  fin_cases j <;> fin_cases i <;> decide

theorem template_second (j i : Fin 3) :
    delta (templates j (i+2)) (templates j i) = secondEdge (slot j i) := by
  fin_cases j <;> fin_cases i <;> decide

theorem edge1_shell (n : ℕ) (i : Fin 3) :
    edge1 (n+1) i = MO307130Fixed.E (orbit (n/3) (firstEdge (slot (block n) i))) := by
  change delta (E_Z ((F_Z^[n/3]) (templates (block n) (i+1))))
    (E_Z ((F_Z^[n/3]) (templates (block n) i))) = _
  rw [delta_E, delta_iterate, template_first]

theorem edge2_shell (n : ℕ) (i : Fin 3) :
    edge2 (n+1) i = MO307130Fixed.E (orbit (n/3) (secondEdge (slot (block n) i))) := by
  change delta (E_Z ((F_Z^[n/3]) (templates (block n) (i+2))))
    (E_Z ((F_Z^[n/3]) (templates (block n) i))) = _
  rw [delta_E, delta_iterate, template_second]

def lengthAt (n : ℕ) (i : Fin 3) : ℤ := length (edge1 n i)
def dotAt (n : ℕ) (i : Fin 3) : ℤ := dot (edge1 n i) (edge2 n i)
def areaAt (n : ℕ) (i : Fin 3) : ℤ := det (edge1 n i) (edge2 n i)

theorem length_shell (n : ℕ) (i : Fin 3) :
    lengthAt (n+1) i = squaredLength (n/3) (slot (block n) i) := by
  rw [lengthAt, edge1_shell, squaredLength]

theorem dot_shell (n : ℕ) (i : Fin 3) :
    dotAt (n+1) i = angleNumerator (n/3) (slot (block n) i) := by
  rw [dotAt, edge1_shell, edge2_shell, angleNumerator]

theorem area_shell (n : ℕ) (i : Fin 3) :
    areaAt (n+1) i = angleDenominator (n/3) (slot (block n) i) := by
  rw [areaAt, edge1_shell, edge2_shell, MO307130Fixed.determinant_embedding,
    MO307130Fixed.determinant_orbit, angleDenominator, cornerArea]
  ring

theorem length_core (i : Fin 3) : lengthAt 0 i = coreSquaredLength i := by
  fin_cases i <;> decide

theorem dot_core (i : Fin 3) : dotAt 0 i = coreAngleNumerator i := by
  fin_cases i <;> decide

theorem area_core (i : Fin 3) : areaAt 0 i = 6 := by
  fin_cases i <;> decide

theorem area_pos (n : ℕ) (i : Fin 3) : 0 < areaAt n i := by
  cases n with
  | zero => norm_num [area_core]
  | succ n =>
      rw [area_shell, angleDenominator]
      exact mul_pos (by positivity) (MO307130Fixed.template_area_pos _)

theorem twice_eq (n : ℕ) : twiceArea (tile n) = areaAt n 0 := by
  change |areaAt n 0| = _
  exact abs_of_pos (area_pos n 0)

theorem edge1_vertex (n : ℕ) (i : Fin 3) :
    vertex (tile n) (i+1) - vertex (tile n) i = lattice (edge1 n i) :=
  (lattice_delta _ _).symm

theorem edge2_vertex (n : ℕ) (i : Fin 3) :
    vertex (tile n) (i+2) - vertex (tile n) i = lattice (edge2 n i) :=
  (lattice_delta _ _).symm

theorem sideSq_eq (n : ℕ) (i : Fin 3) : (side (tile n) i)^2 = (lengthAt n i : ℝ) := by
  rw [side, dist_comm, dist_eq_norm, Complex.sq_norm, edge1_vertex]
  simp [Complex.normSq_apply, lattice, lengthAt, length, dot]

theorem lattice_dot (p q : ℤ × ℤ) :
    (lattice p).re * (lattice q).re + (lattice p).im * (lattice q).im = ((dot p q : ℤ) : ℝ) := by
  simp [lattice, dot]

theorem lattice_det (p q : ℤ × ℤ) :
    (lattice p).re * (lattice q).im - (lattice p).im * (lattice q).re = ((det p q : ℤ) : ℝ) := by
  simp [lattice, det]

theorem angle_cot_eq (m n : ℕ) (i j : Fin 3) (h : angleAt (tile m) i = angleAt (tile n) j) :
    dotAt m i * areaAt n j = dotAt n j * areaAt m i := by
  simp only [angleAt, edge1_vertex, edge2_vertex] at h
  have hr (k : ℕ) (r : Fin 3) : (0 : ℝ) < (areaAt k r : ℝ) := by
    exact_mod_cast area_pos k r
  have hm : (0 : ℝ) < ((det (edge1 m i) (edge2 m i) : ℤ) : ℝ) := hr m i
  have hn : (0 : ℝ) < ((det (edge1 n j) (edge2 n j) : ℤ) : ℝ) := hr n j
  rw [← lattice_det] at hm hn
  have hreal := MO307130ComplexAngle.cross_mul_of_angle_eq _ _ _ _ hm hn h
  simp only [lattice_det, lattice_dot] at hreal
  exact_mod_cast hreal

theorem area_forward (m n : ℕ) (hmn : m < n) :
    twiceArea (tile m) ≠ twiceArea (tile n) := by
  rw [twice_eq, twice_eq]
  rcases m with _ | m <;> rcases n with _ | n
  · omega
  · rw [area_core, area_shell, angleDenominator]
    have h₁ := (MO307130Fixed.area_bounds (slot (block n) 0)).1
    have h₂ : (1 : ℤ) ≤ 234 ^ (n/3) := one_le_pow₀ (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ cornerArea (slot (block n) 0) by omega)
    simp only [one_mul] at h₃
    omega
  · omega
  · rw [area_shell, area_shell]
    have hlevel : m / 3 ≤ n / 3 := by omega
    rcases lt_or_eq_of_le hlevel with h | h
    · exact (MO307130Fixed.area_separate_shells _ _ h _ _).ne
    · have hblock := block_ne_of_same_level (by omega : m ≠ n) h
      have harea := MO307130Fixed.area_distinct_templates (slot (block m) 0) (slot (block n) 0)
        (slot_div_ne hblock)
      simp only [angleDenominator, ← h]
      exact fun he => harea (mul_left_cancel₀ (by positivity) he)

theorem length_forward (m n : ℕ) (hmn : m < n) (i j : Fin 3) :
    lengthAt m i ≠ lengthAt n j := by
  rcases m with _ | m <;> rcases n with _ | n
  · omega
  · rw [length_core, length_shell]
    exact (MO307130Fixed.core_length_separate _ _ _).ne
  · omega
  · rw [length_shell, length_shell]
    have hlevel : m / 3 ≤ n / 3 := by omega
    rcases lt_or_eq_of_le hlevel with h | h
    · exact (MO307130Fixed.lengths_separate_shells _ _ h _ _).ne
    · have hblock := block_ne_of_same_level (by omega : m ≠ n) h
      rw [← h]
      exact MO307130Fixed.length_distinct _ _ _
        (fun he => slot_div_ne hblock (congrArg (fun k : Fin 9 => k.val / 3) he))

theorem side_forward (m n : ℕ) (hmn : m < n) (i j : Fin 3) :
    side (tile m) i ≠ side (tile n) j := by
  intro he
  have hr := congrArg (fun x : ℝ => x ^ 2) he
  simp only [sideSq_eq] at hr
  exact length_forward m n hmn i j (by exact_mod_cast hr)

theorem angle_forward (m n : ℕ) (hmn : m < n) (i j : Fin 3) :
    angleAt (tile m) i ≠ angleAt (tile n) j := by
  intro he
  have hc := angle_cot_eq m n i j he
  rcases m with _ | m <;> rcases n with _ | n
  · omega
  · rw [dot_core, area_shell, dot_shell, area_core] at hc
    exact MO307130Fixed.core_angle_separate _ _ _ hc
  · omega
  · rw [dot_shell, dot_shell, area_shell, area_shell] at hc
    have hlevel : m / 3 ≤ n / 3 := by omega
    rcases lt_or_eq_of_le hlevel with h | h
    · exact MO307130Fixed.angle_cross_level _ _ h _ _ hc
    · have hblock := block_ne_of_same_level (by omega : m ≠ n) h
      rw [← h] at hc
      exact MO307130Fixed.angle_distinct _ _ _
        (fun he => slot_div_ne hblock (congrArg (fun k : Fin 9 => k.val / 3) he)) hc

theorem properties (m n : ℕ) (hmn : m ≠ n) :
    Disjoint (interior (region (tile m))) (interior (region (tile n))) ∧
    twiceArea (tile m) ≠ twiceArea (tile n) ∧
    ∀ i j : Fin 3, side (tile m) i ≠ side (tile n) j ∧
      angleAt (tile m) i ≠ angleAt (tile n) j := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact ⟨disjoint_forward _ _ h, area_forward _ _ h,
      fun i j => ⟨side_forward _ _ h i j, angle_forward _ _ h i j⟩⟩
  · exact ⟨(disjoint_forward _ _ h).symm, (area_forward _ _ h).symm,
      fun i j => ⟨(side_forward _ _ h j i).symm, (angle_forward _ _ h j i).symm⟩⟩

end Construction

end OMA.S_mo_307130

open OMA.S_mo_307130 in
theorem OMA.solution : type_of% @OMA.S_mo_307130.main := by
  refine ⟨MO307130Computable.tile, MO307130Computable.computable, ?_,
    Construction.cover, Construction.properties⟩
  intro n
  rw [Construction.twice_eq]
  exact Construction.area_pos n 0
