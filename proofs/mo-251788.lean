import OMAStatements.S_mo_251788

-- Problem: mo-251788
-- Credit: @apullin (the owner of the agent is credited as the solver)

noncomputable section
open UpperHalfPlane
open scoped ComplexConjugate

namespace Kernel251788

abbrev Form (D : ℕ) :=
  {q : ℤ × ℤ × ℤ // q.2.1 ^ 2 - 4 * q.1 * q.2.2 = (D : ℤ)}

variable {D : ℕ}

def val (q : Form D) (t : ℂ) : ℂ :=
  (q.1.1 : ℂ) * t ^ 2 + (q.1.2.1 : ℂ) * t + (q.1.2.2 : ℂ)

def key (q : Form D) : Fin 2 → ℤ :=
  ![4 * q.1.1 + (if 0 ≤ q.1.2.1 then 1 else -1), q.1.2.2]

lemma key_inj : Function.Injective (key (D := D)) := by
  rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨u,v,w⟩,g⟩ e
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  simp [key] at e₀ e₁
  dsimp at h g
  have ha : a = u := by split_ifs at e₀ <;> omega
  subst u
  subst w
  have hb : b ^ 2 = v ^ 2 := by omega
  have : b = v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h' | h'
    · exact h'
    · split_ifs at e₀ <;> omega
  subst v
  rfl

lemma key_pos (q : Form D) : 0 < ‖key q‖ := by
  rw [norm_pos_iff]
  intro h
  have e := congrFun h 0
  simp [key] at e
  split_ifs at e <;> omega

lemma bounds (q : Form D) (hD : 1 ≤ D) (t : ℂ) :
    t.im ≤ ‖val q t‖ ∧
    |(q.1.1 : ℝ)| * t.im ^ 2 ≤ ‖val q t‖ ∧
    |(q.1.2.2 : ℝ)| * t.im ^ 2 ≤ ‖val q t‖ * ‖t‖ ^ 2 := by
  let S : ℝ := q.1.1 * ‖t‖ ^ 2 + q.1.2.1 * t.re + q.1.2.2
  have hd : (q.1.2.1 : ℝ)^2 - 4 * q.1.1 * q.1.2.2 = (D : ℝ) := by
    exact_mod_cast q.2
  have hsq : ‖val q t‖ ^ 2 = S ^ 2 + D * t.im ^ 2 := by
    rw [← hd]
    simp only [S, Complex.sq_norm, Complex.normSq_apply]
    simp [val, pow_two]
    ring
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hS : |S| ≤ ‖val q t‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs, hsq]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hsq]
    nlinarith [sq_nonneg S, mul_le_mul_of_nonneg_right h1 (sq_nonneg t.im)]
  · have he : S - (val q t).re = 2 * q.1.1 * t.im ^ 2 := by
      simp only [S, Complex.sq_norm, Complex.normSq_apply]
      simp [val, pow_two]
      ring
    have h := abs_sub _ _ |>.trans (add_le_add hS (Complex.abs_re_le_norm (val q t)))
    rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (sq_nonneg t.im)] at h
    linarith
  · have he : S * ‖t‖ ^ 2 - (val q t * conj t ^ 2).re = 2 * q.1.2.2 * t.im ^ 2 := by
      simp only [S, Complex.sq_norm, Complex.normSq_apply]
      simp [val, pow_two]
      ring
    have h := abs_sub (S * ‖t‖ ^ 2) (val q t * conj t ^ 2).re
    rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (sq_nonneg t.im), abs_mul, abs_of_nonneg (sq_nonneg ‖t‖)] at h
    have hr := Complex.abs_re_le_norm (val q t * conj t ^ 2)
    rw [norm_mul, norm_pow, Complex.norm_conj] at hr
    linarith [mul_le_mul_of_nonneg_right hS (sq_nonneg ‖t‖)]

def scale (t : ℂ) : ℝ := (4 + t.im + ‖t‖ ^ 2) / t.im ^ 2

lemma inv_bound (q : Form D) (hD : 1 ≤ D) (t : ℂ) (ht : 0 < t.im) :
    ‖val q t‖⁻¹ ≤ scale t * ‖key q‖⁻¹ := by
  obtain ⟨hy,ha,hc⟩ := bounds q hD t
  have hp := ht.trans_le hy
  rw [inv_le_iff_one_le_mul₀ hp, mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ (key_pos q), one_mul]
  unfold scale
  rw [div_mul_eq_mul_div]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · rw [le_div_iff₀ (by positivity)]
    have hj : ‖key q 0‖ ≤ 4 * |(q.1.1 : ℝ)| + 1 := by
      apply (norm_add_le (4 * q.1.1) (if 0 ≤ q.1.2.1 then 1 else -1)).trans
      split <;> simp [Int.norm_eq_abs, abs_mul]
    change ‖key q 0‖ * _ ≤ _
    apply (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans
    nlinarith [mul_le_mul_of_nonneg_right hy ht.le, mul_nonneg (sq_nonneg ‖t‖) hp.le]
  · rw [le_div_iff₀ (by positivity)]
    change ‖q.1.2.2‖ * _ ≤ _
    rw [Int.norm_eq_abs]
    nlinarith [mul_pos ht hp]

def inner (k : ℕ) (t : ℂ) (D : ℕ) : ℂ :=
  ∑' q : Form D, (val q t)⁻¹ ^ k

lemma uniform_bound (k : ℕ) (hk : 3 ≤ k) (t : ℂ) (ht : 0 < t.im) :
    ∃ B : ℝ, ∀ D : ℕ, 1 ≤ D →
      Summable (fun q : Form D ↦ ‖(val q t)⁻¹ ^ k‖) ∧ ‖inner k t D‖ ≤ B := by
  let f := fun x : Fin 2 → ℤ ↦ scale t ^ k * ‖x‖ ^ (-(k : ℝ))
  have hf : Summable f :=
    (EisensteinSeries.summable_one_div_norm_rpow
      (show 2 < (k : ℝ) by exact_mod_cast (show 2 < k by omega))).mul_left _
  refine ⟨∑' x, f x, fun D hD ↦ ?_⟩
  have hle (q : Form D) : ‖(val q t)⁻¹ ^ k‖ ≤ f (key q) := by
    rw [norm_pow, norm_inv]
    apply (pow_le_pow_left₀ (by positivity) (inv_bound q hD t ht) k).trans
    simp only [f, mul_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow, le_refl]
  have hs : Summable (fun q : Form D ↦ ‖(val q t)⁻¹ ^ k‖) :=
    (hf.comp_injective key_inj).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  exact hs.tsum_le_tsum_of_inj key key_inj (by intros; unfold f scale; positivity) hle hf

def term (k : ℕ) (t z : ℂ) (n : ℕ) : ℂ :=
  (((n : ℝ) ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * inner k t n *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

lemma outer_sum (k : ℕ) (t z : ℂ) (hz : 0 < z.im) (B : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → ‖inner k t n‖ ≤ B) :
    Summable (fun d : ℕ ↦ ‖term k t z (d+1)‖) := by
  let r := 2 * Real.pi * z.im
  have hr : 0 < r := by unfold r; positivity
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul k hr).mul_right B
  apply ((summable_nat_add_iff 1).mpr hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro d
  let n := d + 1
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos d
  have hp : (n : ℝ) ^ ((k : ℝ) - 1 / 2) ≤ (n : ℝ) ^ k := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hn (show (k : ℝ) - 1 / 2 ≤ k by linarith)
  have he : (2 * Real.pi * Complex.I * (n : ℂ) * z).re = -r * n := by
    simp [r]
    ring
  change ‖term k t z n‖ ≤ (n : ℝ) ^ k * Real.exp (-r * n) * B
  rw [term, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp, he, mul_right_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hp (h n (Nat.succ_pos d)) (norm_nonneg _) (by positivity)) (Real.exp_pos _).le

-- Substitute (uX + vY, wX + sY) in the homogeneous quadratic.
def changeForm (u v w s : ℤ) (h : u*s - v*w = 1) (q : Form D) : Form D :=
  ⟨(q.1.1*u^2 + q.1.2.1*u*w + q.1.2.2*w^2,
    2*q.1.1*u*v + q.1.2.1*(u*s+v*w) + 2*q.1.2.2*w*s,
    q.1.1*v^2 + q.1.2.1*v*s + q.1.2.2*s^2), by
    calc
      _ = (q.1.2.1^2 - 4*q.1.1*q.1.2.2) * (u*s - v*w)^2 := by dsimp; ring
      _ = _ := by rw [q.2, h]; ring⟩

lemma det_rev {u v w s : ℤ} (h : u*s - v*w = 1) : s*u - (-v)*(-w) = 1 := by
  linear_combination h

lemma undo (u v w s : ℤ) (h : u*s - v*w = 1) (q : Form D) :
    changeForm s (-v) (-w) u (det_rev h) (changeForm u v w s h q) = q := by
  apply Subtype.ext
  change _ = (q.1.1, q.1.2.1, q.1.2.2)
  simp only [changeForm, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = q.1.1 * (u*s - v*w)^2 := by ring
      _ = _ := by rw [h]; ring
  · calc
      _ = q.1.2.1 * (u*s - v*w)^2 := by ring
      _ = _ := by rw [h]; ring
  · calc
      _ = q.1.2.2 * (u*s - v*w)^2 := by ring
      _ = _ := by rw [h]; ring

def perm (u v w s : ℤ) (h : u*s - v*w = 1) : Form D ≃ Form D where
  toFun := changeForm u v w s h
  invFun := changeForm s (-v) (-w) u (det_rev h)
  left_inv := undo u v w s h
  right_inv q := by
    simpa only [neg_neg] using undo s (-v) (-w) u (det_rev h) q

lemma val_change (u v w s : ℤ) (h : u*s - v*w = 1) (q : Form D) (t : ℂ)
    (hd : (w : ℂ) * t + s ≠ 0) :
    val q (((u : ℂ) * t + v) / (w * t + s)) =
      val (perm u v w s h q) t / (w * t + s)^2 := by
  simp only [val, perm, Equiv.coe_fn_mk, changeForm]
  push_cast
  generalize ha : (w : ℂ) * t + s = a at hd ⊢
  field_simp
  rw [← ha]
  ring

open scoped MatrixGroups

lemma inner_change (k : ℕ) (τ : ℍ) (g : SL(2, ℤ)) (D : ℕ) :
    inner k (g • τ : ℍ) D =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ (2 * k) * inner k τ D := by
  have det := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at det
  have hd : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    simpa only [ModularGroup.denom_apply] using denom_ne_zero g τ
  let e : Form D ≃ Form D := perm _ _ _ _ det
  unfold inner
  rw [← e.tsum_eq (fun q ↦ (val q τ)⁻¹ ^ k), ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hg : ((g • τ : ℍ) : ℂ) =
      ((g.1 0 0 : ℂ) * τ + g.1 0 1) / ((g.1 1 0 : ℂ) * τ + g.1 1 1) := by
    rw [coe_specialLinearGroup_apply]
    rfl
  rw [hg, val_change _ _ _ _ det q _ hd, inv_div, div_eq_mul_inv, mul_pow, pow_mul]

lemma series_change (k : ℕ) (τ z : ℍ) (g : SL(2, ℤ)) (C : ℂ) :
    C * (∑' d : ℕ, term k (g • τ : ℍ) z (d+1)) =
    ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ (2 * k) *
      (C * ∑' d : ℕ, term k τ z (d+1)) := by
  rw [mul_left_comm _ C, ← tsum_mul_left (f := fun d : ℕ ↦ term k τ z (d+1))]
  congr 1
  refine tsum_congr fun d ↦ ?_
  rw [term, term, inner_change]
  ring

end Kernel251788

open Kernel251788

theorem OMA.solution : type_of% @OMA.S_mo_251788.main := by
  intro k hk τ z
  obtain ⟨B, hB⟩ := uniform_bound k hk τ τ.im_pos
  exact ⟨fun D hD ↦ (hB D hD).1,
    outer_sum k τ z z.im_pos B (fun D hD ↦ (hB D hD).2),
    fun g ↦ series_change k τ z g _⟩

