import OMAReductions.R_Erdos1201_erdos_1201_R1

open scoped BigOperators ComplexConjugate Real
open MeasureTheory Finset
noncomputable section
namespace GP1201

def kernel (w : ℕ → ℝ) (m n : ℕ) := Real.exp (-((w m - w n)^2))

theorem ksymm (w : ℕ → ℝ) (m n : ℕ) : kernel w m n = kernel w n m := by
  unfold kernel; rw [show (w m - w n)^2 = (w n - w m)^2 by ring]

theorem kmajor (w : ℕ → ℝ) (m n : ℕ) (h : ((n-m : ℕ) : ℝ) ≤ w n - w m) :
    kernel w m n ≤ (1/2 : ℝ) ^ (n-m) := by
  have he : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hd : ((n-m : ℕ) : ℝ) ≤ ((n-m : ℕ) : ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (n-m)
  calc
    _ ≤ Real.exp (((n-m : ℕ) : ℝ) * (-1)) := by
      unfold kernel
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) (n-m)]
    _ ≤ _ := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le he _

theorem kgeom (s : Finset ℕ) (d : ℕ → ℕ) (hd : Set.InjOn d s) :
    (∑ n ∈ s, (1/2 : ℝ) ^ d n) ≤ 2 := by
  rw [← sum_image (f := fun i => (1/2 : ℝ)^i) hd]
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  exact (hs.summable.sum_le_tsum _ (by intros; positivity)).trans (by rw [hs.tsum_eq]; norm_num)

theorem row (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → ((n-m : ℕ) : ℝ) ≤ w n - w m)
    (m : ℕ) (hm : m ∈ s) :
    (∑ n ∈ s, kernel w m n) ≤ 4 := by
  rw [← sum_filter_add_sum_filter_not s (fun n => m ≤ n)]
  have hr : (∑ n ∈ s with m ≤ n, kernel w m n) ≤ 2 := by
    refine le_trans (sum_le_sum (g := fun n => (1/2 : ℝ) ^ (n-m)) ?_) (kgeom _ (fun n => n-m) ?_)
    · intro n hn
      obtain ⟨hn,hmn⟩ := mem_filter.mp hn
      exact kmajor w m n (hw m hm n hn hmn)
    · intro n hn r hr he
      have := (mem_filter.mp hn).2
      have := (mem_filter.mp hr).2
      dsimp at he
      omega
  have hl : (∑ n ∈ s with ¬m ≤ n, kernel w m n) ≤ 2 := by
    refine le_trans (sum_le_sum (g := fun n => (1/2 : ℝ) ^ (m-n)) ?_) (kgeom _ (fun n => m-n) ?_)
    · intro n hn
      obtain ⟨hn,hmn⟩ := mem_filter.mp hn
      rw [ksymm]
      exact kmajor w n m (hw n hn m hm (by omega))
    · intro n hn r hr he
      have := (mem_filter.mp hn).2
      have := (mem_filter.mp hr).2
      dsimp at he
      omega
  linarith

theorem bilinear (s : Finset ℕ) (w b : ℕ → ℝ)
    (hw : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → ((n-m : ℕ) : ℝ) ≤ w n - w m) :
    (∑ m ∈ s, ∑ n ∈ s, b m * b n * kernel w m n) ≤ 4 * ∑ m ∈ s, b m ^ 2 := by
  let R (m n : ℕ) := (b m)^2 * kernel w m n
  have hr : (∑ m ∈ s, ∑ n ∈ s, R m n) ≤ 4 * ∑ m ∈ s, b m ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro m hm
    unfold R
    rw [← mul_sum, mul_comm 4]
    exact mul_le_mul_of_nonneg_left (row s w hw m hm) (sq_nonneg _)
  have hc : (∑ m ∈ s, ∑ n ∈ s, R n m) ≤ 4 * ∑ m ∈ s, b m ^ 2 := by
    rw [sum_comm]
    exact hr
  have h : 2 * (∑ m ∈ s, ∑ n ∈ s, b m * b n * kernel w m n) ≤
      (∑ m ∈ s, ∑ n ∈ s, R m n) + (∑ m ∈ s, ∑ n ∈ s, R n m) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro m _
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro n _
    unfold R
    rw [ksymm w n m]
    have hn : 0 ≤ kernel w m n := (Real.exp_pos _).le
    nlinarith only [mul_nonneg (sq_nonneg (b m - b n)) hn]
  linarith

def phase (u x : ℝ) : ℂ := Complex.exp (↑(2*u*x) * Complex.I)
def gauss (x : ℝ) : ℝ := Real.exp (-(x^2))

theorem integrable_pair (u v : ℝ) :
    Integrable (fun x : ℝ => (gauss x : ℂ) * (phase u x * conj (phase v x))) := by
  have hg : Integrable gauss := by
    change Integrable (fun x : ℝ => Real.exp (-(x^2)))
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  apply hg.mono' (by unfold phase gauss; fun_prop)
  refine Filter.Eventually.of_forall ?_
  intro x
  unfold phase gauss
  rw [norm_mul, norm_mul, Complex.norm_conj,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I,one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem gauss_pair (u v : ℝ) :
    (∫ x : ℝ, (gauss x : ℂ) * (phase u x * conj (phase v x))) =
      (↑(Real.sqrt π * Real.exp (-((u-v)^2))) : ℂ) := by
  have G := integral_cexp_quadratic (b := (-1 : ℂ)) (by simp)
    (2 * (u-v) * Complex.I) 0
  have hp (x : ℝ) :
      (gauss x : ℂ) * (phase u x * conj (phase v x)) =
      Complex.exp (-1 * (x : ℂ)^2 + (2 * (u-v) * Complex.I) * x + 0) := by
    unfold gauss phase
    rw [Complex.ofReal_exp,← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    congr 1
    ring
  simp_rw [hp]
  rw [G,Complex.ofReal_mul,Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le,
      Complex.ofReal_exp]
  push_cast
  simp only [neg_neg,div_one,zero_sub]
  rw [mul_pow, Complex.I_sq]
  congr 2
  ring

theorem logSpace (s : Finset ℕ) (T : ℝ) (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ T) :
    ∀ m ∈ s, ∀ n ∈ s, m ≤ n →
      ((n-m : ℕ) : ℝ) ≤ T * Real.log (n : ℝ) - T * Real.log (m : ℝ) := by
  intro m hm n hn hmn
  have hp : (0 : ℝ) < n := by exact_mod_cast (hs n hn).1
  have hq : (0 : ℝ) < m := by exact_mod_cast (hs m hm).1
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  have hb : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hq (by exact_mod_cast hmn)
  rw [Nat.cast_sub hmn]
  nlinarith only [hh,mul_nonneg (sub_nonneg.mpr (hs n hn).2) (sub_nonneg.mpr hb)]

def trigSum (s : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) (x : ℝ) :=
  ∑ n ∈ s, a n * phase (w n) x

theorem gauss_expand (s : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) :
    (↑(∫ x : ℝ, gauss x * ‖trigSum s w a x‖ ^ 2) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, (a m * conj (a n)) * ↑(Real.sqrt π * kernel w m n) := by
  let B (m n : ℕ) (x : ℝ) := (a m * conj (a n)) * ((gauss x : ℂ) *
    (phase (w m) x * conj (phase (w n) x)))
  have hb (m n : ℕ) : Integrable (B m n) :=
    (integrable_pair (w m) (w n)).const_mul _
  have hx (x : ℝ) :
      (↑(gauss x * ‖trigSum s w a x‖ ^ 2) : ℂ) = ∑ m ∈ s, ∑ n ∈ s, B m n x := by
    rw [Complex.ofReal_mul, Complex.sq_norm, ←Complex.mul_conj]
    unfold trigSum
    rw [map_sum,sum_mul_sum,mul_sum]
    refine sum_congr rfl ?_
    intro m _
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro n _
    rw [map_mul]
    unfold B
    ring
  rw [←integral_complex_ofReal]
  simp_rw [hx]
  rw [integral_finsetSum s (f := fun m x => ∑ n ∈ s, B m n x)
    (fun m _ => integrable_finsetSum s (fun n _ => hb m n))]
  refine sum_congr rfl ?_
  intro m _
  rw [integral_finsetSum s (f := B m) (fun n _ => hb m n)]
  refine sum_congr rfl ?_
  intro n _
  unfold B kernel
  rw [integral_const_mul,gauss_pair]

theorem gauss_MVT (s : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ)
    (hw : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → ((n-m : ℕ) : ℝ) ≤ w n - w m) :
    (∫ x : ℝ, gauss x * ‖trigSum s w a x‖ ^ 2) ≤
      Real.sqrt π * (4 * ∑ n ∈ s, ‖a n‖ ^ 2) := by
  let C (m n : ℕ) := (a m * conj (a n)) * (↑(Real.sqrt π * kernel w m n) : ℂ)
  have hc (m n : ℕ) : ‖C m n‖ = Real.sqrt π * (‖a m‖ * ‖a n‖ * kernel w m n) := by
    have hk : 0 ≤ kernel w m n := (Real.exp_pos _).le
    unfold C
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hk)]
    ring
  have hn : 0 ≤ (∫ x : ℝ, gauss x * ‖trigSum s w a x‖ ^ 2) :=
    integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  calc
    _ = ‖(↑(∫ x : ℝ, gauss x * ‖trigSum s w a x‖ ^ 2) : ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    _ = ‖∑ m ∈ s, ∑ n ∈ s, C m n‖ := congrArg _ (gauss_expand s w a)
    _ ≤ ∑ m ∈ s, ∑ n ∈ s, ‖C m n‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun m _ => norm_sum_le _ _))
    _ = Real.sqrt π * ∑ m ∈ s, ∑ n ∈ s, ‖a m‖ * ‖a n‖ * kernel w m n := by
      simp_rw [hc, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (bilinear s w (fun n => ‖a n‖) hw) (Real.sqrt_nonneg _)

theorem dirichlet_MVT (s : Finset ℕ) (T : ℝ) (a : ℕ → ℂ)
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ T) :
    (∫ x : ℝ, Real.exp (-(x^2)) *
      ‖∑ n ∈ s, a n * Complex.exp (↑(2*(T * Real.log (n : ℝ))*x) * Complex.I)‖ ^ 2) ≤
      Real.sqrt π * (4 * ∑ n ∈ s, ‖a n‖ ^ 2) :=
  gauss_MVT s (fun n => T * Real.log (n : ℝ)) a (logSpace s T hs)
end GP1201

namespace GP1201

def DP (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ s, a n * Complex.exp (↑(t * Real.log (n : ℝ)) * Complex.I)

theorem dp_norm (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖DP s a t‖ ≤ ∑ n ∈ s, ‖a n‖ := by
  apply (norm_sum_le _ _).trans
  exact sum_le_sum (fun n _ => by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one])

theorem dp_gauss_integrable (s : Finset ℕ) (a : ℕ → ℂ) (T : ℝ) :
    Integrable (fun x : ℝ => gauss x * ‖DP s a (2*T*x)‖ ^ 2) := by
  have hg : Integrable (fun x : ℝ => gauss x) := by
    simpa [gauss] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  apply (hg.mul_const ((∑ n ∈ s, ‖a n‖)^2)).mono' (by unfold DP gauss; fun_prop)
  refine Filter.Eventually.of_forall ?_
  intro x
  have hp : 0 ≤ gauss x := (Real.exp_pos _).le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (dp_norm s a _) 2) hp

theorem dp_interval (s : Finset ℕ) (a : ℕ → ℂ) (U T : ℝ) (ht : 0 < T) (hu : U ≤ 2*T)
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ T) :
    (∫ t in Set.Icc (-U) U, ‖DP s a t‖^2) ≤
      8 * Real.exp 1 * Real.sqrt π * T * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  let f (t : ℝ) := ‖DP s a t‖^2
  let A := Set.Icc (-U) U
  have h2 : 0 < 2 * T := by positivity
  have hm : (∫ x : ℝ, A.indicator f (2*T*x)) ≤
      ∫ x : ℝ, Real.exp 1 * (gauss x * ‖DP s a (2*T*x)‖ ^ 2) := by
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (f := f) (s := A)
        (fun _ _ => sq_nonneg _) (2*T*x))
      ((dp_gauss_integrable s a T).const_mul (Real.exp 1))
    refine Filter.Eventually.of_forall ?_
    intro x
    dsimp only
    by_cases h : 2*T*x ∈ A
    · rw [Set.indicator_of_mem h,←mul_assoc]
      have h1 : -1 ≤ x := (mul_le_mul_iff_right₀ h2).mp
        (by linarith [show -U ≤ 2*T*x from h.1])
      have h2' : x ≤ 1 := (mul_le_mul_iff_right₀ h2).mp
        (by linarith [show 2*T*x ≤ U from h.2])
      have hg : 1 ≤ Real.exp 1 * gauss x := by
        unfold gauss
        rw [←Real.exp_add,Real.one_le_exp_iff]
        nlinarith
      exact le_mul_of_one_le_left (sq_nonneg _) hg
    · rw [Set.indicator_of_notMem h]
      unfold gauss
      positivity
  rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr h2),
    integral_indicator (show MeasurableSet A from measurableSet_Icc),integral_const_mul] at hm
  have hc := (inv_mul_le_iff₀ h2).mp hm
  have hd : (∫ x : ℝ, gauss x * ‖DP s a (2*T*x)‖ ^ 2) ≤
      Real.sqrt π * (4 * ∑ n ∈ s, ‖a n‖ ^ 2) := by
    have hh := dirichlet_MVT s T a hs
    unfold DP gauss
    simp_rw [show ∀ x y : ℝ, 2*T*x*y = 2*(T*y)*x by intros; ring]
    exact hh
  exact hc.trans (by
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd (Real.exp_pos 1).le) h2.le)
    exact le_of_eq (by ring))
end GP1201

namespace GP1201

def lg (X H n : ℕ) : ℝ := ((X : ℝ) / H) * Real.log (n : ℝ)
def W (X : ℕ) := Ico X (4*X)

theorem near (X H m n : ℕ) (hX : 0 < X) (hH : 0 < H)
    (hm : X ≤ m) (hmn : m ≤ n) (hn : n ≤ m + H) :
    Real.exp (-1) ≤ kernel (lg X H) m n := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hX.trans_le hm
  have hq : (0 : ℝ) < n := by exact_mod_cast hX.trans_le (hm.trans hmn)
  have hr : (0 : ℝ) < H := by exact_mod_cast hH
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at hh
  have hb : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hp (by exact_mod_cast hmn)
  have ha : (X : ℝ) ≤ m := by exact_mod_cast hm
  have hd : (n : ℝ) ≤ m + (H : ℝ) := by exact_mod_cast hn
  have h1 : lg X H n - lg X H m ≤ 1 := by
    unfold lg
    rw [←mul_sub,div_mul_eq_mul_div,div_le_iff₀ hr]
    nlinarith only [hh,hd,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have h0 : lg X H m ≤ lg X H n := mul_le_mul_of_nonneg_left hb (by positivity)
  unfold kernel
  apply Real.exp_le_exp.mpr
  nlinarith

def tailBound (H d : ℕ) : ℝ := 32 * (H : ℝ)^2 / d

theorem point (X H m n : ℕ) (hX : 0 < X) (hH : 0 < H)
    (hm : m ∈ W X) (hn : n ∈ W X) (hmn : m < n) :
    kernel (lg X H) m n ≤ tailBound H (n-m) - tailBound H (n-m+1) := by
  have hw (k : ℕ) (hk : k ∈ W X) : 0 < k ∧ (k : ℝ) ≤ 4 * (X : ℝ) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    exact ⟨hX.trans_le hl, by exact_mod_cast hu.le⟩
  have hh := logSpace (W X) (4*X) hw m hm n hn hmn.le
  let d : ℝ := ↑(n-m : ℕ)
  let t := lg X H n - lg X H m
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ n - m by omega)
  have hp : 0 < d := by linarith
  have hr : (0 : ℝ) < H := by exact_mod_cast hH
  have hle : d ≤ (4*(H:ℝ)) * t := by
    apply hh.trans
    unfold t lg
    exact le_of_eq (by field_simp)
  have h2 : d^2 ≤ (4*(H:ℝ)*t)^2 := by nlinarith
  have h3 : d * (d+1) ≤ 32 * (H:ℝ)^2 * Real.exp (t^2) := by
    have hg := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t^2)) (sq_nonneg (H:ℝ))
    nlinarith only [hg,h2,mul_nonneg hp.le (sub_nonneg.mpr hd),sq_nonneg (H:ℝ)]
  have hs : kernel (lg X H) m n = (Real.exp (t^2))⁻¹ := by
    unfold kernel t
    rw [Real.exp_neg,show (lg X H m - lg X H n)^2 = (lg X H n - lg X H m)^2 by ring]
  rw [hs]
  unfold tailBound
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ 32 * (H:ℝ)^2 / d - 32 * (H:ℝ)^2 / (d+1)
  have hg := Real.exp_pos (t^2)
  field_simp
  nlinarith only [h3]

theorem telescope (H D : ℕ) (s : Finset ℕ) (d : ℕ → ℕ)
    (hD : 0 < D) (hd : ∀ n ∈ s, D ≤ d n) (hi : Set.InjOn d s) :
    ∑ n ∈ s, (tailBound H (d n) - tailBound H (d n+1)) ≤ tailBound H D := by
  let N := D + s.sup d + 1
  let f := fun j => tailBound H j - tailBound H (j+1)
  have hh : s.image d ⊆ Ico D N := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have := Finset.le_sup (f := d) hn
    exact mem_Ico.mpr ⟨hd n hn,by unfold N; omega⟩
  rw [← sum_image (f := f) hi]
  apply (sum_le_sum_of_subset_of_nonneg hh ?_).trans
  · have hb := sum_Ico_sub (tailBound H) (show D ≤ N by unfold N; omega)
    rw [sum_sub_distrib] at hb
    unfold f
    rw [sum_sub_distrib]
    have hn : 0 ≤ tailBound H N := by unfold tailBound; positivity
    linarith
  · intro j hj _
    have hp : 0 < (j : ℝ) := by exact_mod_cast hD.trans_le (mem_Ico.mp hj).1
    unfold f tailBound
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast Nat.le_succ j)
end GP1201

namespace GP1201
theorem remote (X H D m : ℕ) (s : Finset ℕ) (hX : 0 < X) (hH : 0 < H)
    (hD : 0 < D) (hm : m ∈ W X) (hs : s ⊆ W X)
    (hgap : ∀ n ∈ s, m + D ≤ n ∨ n + D ≤ m) :
    (∑ n ∈ s, kernel (lg X H) m n) ≤ 2 * tailBound H D := by
  rw [← sum_filter_add_sum_filter_not s (fun n => m ≤ n),two_mul]
  apply add_le_add
  · let r := s.filter (fun n => m ≤ n)
    have hd : ∀ n ∈ r, D ≤ n-m := by
      intro n hn
      obtain ⟨hn,h⟩ := mem_filter.mp hn
      have := hgap n hn
      omega
    have hi : Set.InjOn (fun n => n-m) r := by
      intro n hn k hk he
      have := (mem_filter.mp hn).2
      have := (mem_filter.mp hk).2
      dsimp at he
      omega
    apply le_trans _ (telescope H D r (fun n => n-m) hD hd hi)
    refine sum_le_sum ?_
    intro n hn
    have := hd n hn
    exact point X H m n hX hH hm (hs (mem_filter.mp hn).1) (by omega)
  · let r := s.filter (fun n => ¬m ≤ n)
    have hd : ∀ n ∈ r, D ≤ m-n := by
      intro n hn
      obtain ⟨hn,h⟩ := mem_filter.mp hn
      have := hgap n hn
      omega
    have hi : Set.InjOn (fun n => m-n) r := by
      intro n hn k hk he
      have := (mem_filter.mp hn).2
      have := (mem_filter.mp hk).2
      dsimp at he
      omega
    apply le_trans _ (telescope H D r (fun n => m-n) hD hd hi)
    refine sum_le_sum ?_
    intro n hn
    have := hd n hn
    rw [ksymm]
    exact point X H n m hX hH (hs (mem_filter.mp hn).1) hm (by omega)

theorem rowAny (X H m : ℕ) (hX : 0 < X) (hH : 0 < H) (hm : m ∈ W X) :
    ∑ n ∈ W X, kernel (lg X H) m n ≤ 66 * (H : ℝ) := by
  let p := fun n => m + H ≤ n ∨ n + H ≤ m
  rw [←sum_filter_add_sum_filter_not (W X) p]
  have hr := remote X H H m ((W X).filter p) hX hH hH hm (filter_subset _ _)
    (fun n hn => (mem_filter.mp hn).2)
  have he : tailBound H H = 32 * (H:ℝ) := by
    have hp : (0 : ℝ) < H := by exact_mod_cast hH
    unfold tailBound
    field_simp
  rw [he] at hr
  let r := (W X).filter (fun n => ¬p n)
  have hsub : r ⊆ Ico (m-H) (m+H) := by
    intro n hn
    have hh := (mem_filter.mp hn).2
    unfold p at hh
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hc : r.card ≤ 2 * H := by
    have hb := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hb
    omega
  have hsmall : (∑ n ∈ r, kernel (lg X H) m n) ≤ 2 * (H : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ r, (1 : ℝ) := by
        refine sum_le_sum (fun n _ => ?_)
        unfold kernel
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (sq_nonneg _)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hc
  exact (add_le_add hr hsmall).trans (by linarith)
end GP1201

namespace GP1201

def form (X H : ℕ) (a b : ℕ → ℝ) :=
  ∑ m ∈ W X, ∑ n ∈ W X, a m * b n * kernel (lg X H) m n

def energy (X H : ℕ) (a : ℕ → ℝ) :=
  ∫ x : ℝ, gauss x * ‖trigSum (W X) (lg X H) (fun n => (a n : ℂ)) x‖ ^ 2

theorem formEnergy (X H : ℕ) (a : ℕ → ℝ) :
    energy X H a = Real.sqrt π * form X H a a := by
  apply Complex.ofReal_injective
  unfold energy form
  rw [gauss_expand]
  simp_rw [mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro m _
  refine sum_congr rfl ?_
  intro n _
  rw [Complex.conj_ofReal]
  push_cast
  ring

theorem formPos (X H : ℕ) (a : ℕ → ℝ) : 0 ≤ form X H a a := by
  have hp : 0 < Real.sqrt π := by positivity
  apply (mul_nonneg_iff_of_pos_left hp).mp
  rw [←formEnergy]
  exact integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

theorem formQuadratic (X H : ℕ) (a b : ℕ → ℝ) (u : ℝ) :
    0 ≤ form X H a a + 2 * u * form X H b a + u^2 * form X H b b := by
  have hs : form X H a b = form X H b a := by
    unfold form
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro m _
    refine sum_congr rfl ?_
    intro n _
    rw [ksymm _ n m,mul_comm (a n)]
  have he : form X H (fun n => a n + u * b n) (fun n => a n + u * b n) =
      form X H a a + u * form X H b a + u * form X H a b + u^2 * form X H b b := by
    unfold form
    simp_rw [mul_sum, ←sum_add_distrib]
    refine sum_congr rfl ?_
    intro m _
    refine sum_congr rfl ?_
    intro n _
    ring
  have hp := formPos X H (fun n => a n + u * b n)
  rw [he,hs] at hp
  linarith

def bit (B : Finset ℕ) (m : ℕ) : ℝ := if m ∈ B then 1 else 0

def action (X H : ℕ) (a : ℕ → ℝ) (m : ℕ) := ∑ n ∈ W X, a n * kernel (lg X H) m n

theorem formBit (X H : ℕ) (B : Finset ℕ) (hb : B ⊆ W X) (a : ℕ → ℝ) :
    form X H (bit B) a = ∑ m ∈ B, action X H a m := by
  unfold form
  have hi : B = (W X).filter (fun n => n ∈ B) := by
    ext n
    exact ⟨fun h => mem_filter.mpr ⟨hb h,h⟩,fun h => (mem_filter.mp h).2⟩
  conv_rhs => rw [hi, sum_filter]
  refine sum_congr rfl ?_
  intro m _
  by_cases h : m ∈ B <;> simp [h,bit,action]

theorem bitAction (X H : ℕ) (B : Finset ℕ) (hb : B ⊆ W X) (m : ℕ) :
    action X H (bit B) m = ∑ n ∈ B, kernel (lg X H) m n := by
  unfold action
  have hi : B = (W X).filter (fun n => n ∈ B) := by
    ext n
    exact ⟨fun h => mem_filter.mpr ⟨hb h,h⟩,fun h => (mem_filter.mp h).2⟩
  conv_rhs => rw [hi, sum_filter]
  refine sum_congr rfl ?_
  intro n _
  by_cases h : n ∈ B <;> simp [h,bit]

theorem budget (X H : ℕ) (hX : 0 < X) (hH : 0 < H)
    (a : ℕ → ℝ) (B : Finset ℕ) (hb : B ⊆ W X)
    (u : ℝ) (hu : 0 < u) (ha : ∀ m ∈ B, action X H a m ≤ -(66 * u * H)) :
    66*u^2*H*B.card ≤ form X H a a := by
  have hc : form X H (bit B) a ≤ (B.card : ℝ) * (-(66 * u * H)) := by
    rw [formBit X H B hb a, ←nsmul_eq_mul,←sum_const]
    exact sum_le_sum ha
  have hd : form X H (bit B) (bit B) ≤ (B.card : ℝ) * (66 * H) := by
    rw [formBit X H B hb _,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum ?_
    intro m hm
    rw [bitAction X H B hb]
    exact (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => (Real.exp_pos _).le)).trans
      (rowAny X H m hX hH (hb hm))
  nlinarith only [formQuadratic X H a (bit B) u,
    mul_le_mul_of_nonneg_left hc hu.le, mul_le_mul_of_nonneg_left hd (sq_nonneg u)]
end GP1201

namespace GP1201

def centered (E : Finset ℕ) (μ : ℝ) (n : ℕ) := bit E n - μ

theorem holeAction (X H D m : ℕ) (hH : 0 < H) (hD : H ≤ D) (hx : D ≤ X)
    (hm : X ≤ m) (hm' : m < 3*X) (E : Finset ℕ) (he : E ⊆ W X)
    (hg : ∀ n ∈ E, m + D ≤ n ∨ n + D ≤ m) (μ u : ℝ)
    (_hu : 0 < u) (hp : 0 ≤ μ) (hr : 132 * u ≤ μ * Real.exp (-1))
    (ht : 2 * tailBound H D ≤ 66 * u * H) :
    action X H (centered E μ) m ≤ -(66 * u * H) := by
  have hd := hH.trans_le hD
  have hX := hd.trans_le hx
  have hh : m ∈ W X := mem_Ico.mpr ⟨hm,by omega⟩
  have hb : (H : ℝ) * Real.exp (-1) ≤ ∑ n ∈ W X, kernel (lg X H) m n := by
    have hs : Ico m (m+H) ⊆ W X := by
      intro n hn
      obtain ⟨hl,hu'⟩ := mem_Ico.mp hn
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    calc
      _ = ∑ _n ∈ Ico m (m+H), Real.exp (-1) := by
        rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]
      _ ≤ ∑ n ∈ Ico m (m+H), kernel (lg X H) m n := by
        refine sum_le_sum ?_
        intro n hn
        obtain ⟨hl,hu'⟩ := mem_Ico.mp hn
        exact near X H m n hX hH hm hl hu'.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (Real.exp_pos _).le)
  have heq : action X H (centered E μ) m =
      action X H (bit E) m - μ * ∑ n ∈ W X, kernel (lg X H) m n := by
    unfold action centered
    simp_rw [sub_mul,sum_sub_distrib,mul_sum]
  rw [heq,bitAction X H E he]
  nlinarith only [(remote X H D m E hX hH hd hh he hg).trans ht,
    mul_le_mul_of_nonneg_left hb hp,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg H)]

theorem chooseRadius (H : ℕ) (hH : 0 < H) (u : ℝ) (hu : 0 < u) :
    ∃ D : ℕ, H ≤ D ∧ 2 * tailBound H D ≤ 66 * u * H := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((64 * (H:ℝ)^2) / (66*u*H))
  refine ⟨H+N,by omega,?_⟩
  unfold tailBound
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh : (64 * (H:ℝ)^2) / (66*u*H) ≤ ((H+N : ℕ) : ℝ) :=
    hN.le.trans (Nat.cast_le.mpr (by omega))
  linarith [(div_le_iff₀ (by positivity : 0 < 66 * u * H)).mp hh]

theorem holeDensity (X H D : ℕ) (hH : 0 < H) (hD : H ≤ D) (hx : D ≤ X)
    (E A : Finset ℕ) (he : E ⊆ W X) (ha : A ⊆ Ico X (2*X))
    (hg : ∀ m ∈ A, ∀ i ≤ 2*D, m+i ∉ E) (μ u δ : ℝ)
    (hu : 0 < u) (hp : 0 ≤ μ) (hr : 132 * u ≤ μ * Real.exp (-1))
    (ht : 2 * tailBound H D ≤ 66 * u * H)
    (hs : energy X H (centered E μ) ≤ (Real.sqrt π * (66*u^2*δ)) * H * X) :
    (A.card : ℝ) ≤ δ * X := by
  let B := A.image (fun m => m+D)
  have hb : B ⊆ W X := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu'⟩ := mem_Ico.mp (ha hn)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hw (m : ℕ) (hm : m ∈ B) :
      action X H (centered E μ) m ≤ -(66 * u * H) := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu'⟩ := mem_Ico.mp (ha hn)
    refine holeAction X H D (n+D) hH hD hx (by omega) (by omega) E he ?_ μ u hu hp hr ht
    intro k hk
    by_contra! h
    apply hg n hn (k-n) (by omega)
    rw [show n + (k-n) = k by omega]
    exact hk
  have hm := budget X H (by omega) hH (centered E μ) B hb u hu hw
  have hcard : B.card = A.card := Finset.card_image_of_injective A (fun _ _ h => Nat.add_right_cancel h)
  rw [hcard] at hm
  rw [formEnergy] at hs
  have hc : 0 < Real.sqrt π * (66*u^2*H) := by positivity
  apply (mul_le_mul_iff_right₀ hc).mp
  nlinarith only [hs,mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg π)]
end GP1201

end
theorem uniqueLargePrime (m M p q : ℕ) (hm : 0 < m) (hcap : m ≤ M ^ 2)
    (hp : p.Prime) (hq : q.Prime) (hMp : M < p) (hMq : M < q)
    (hdp : p ∣ m) (hdq : q ∣ m) : p = q := by
  by_contra hne
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hdiv : p * q ∣ m := hc.mul_dvd_of_dvd_of_dvd hdp hdq
  have hle : p * q ≤ m := Nat.le_of_dvd hm hdiv
  have hpos : 0 < q := hq.pos
  have hlt : M * M < p * q :=
    lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.le_of_lt hMq)) (Nat.mul_lt_mul_of_pos_right hMp hpos)
  rw [pow_two] at hcap
  exact (not_lt_of_ge (hle.trans hcap)) hlt

theorem largePrimeMultiplesCount (X M : ℕ) (ps : Finset ℕ)
    (hX : 0 < X) (hcap : 2 * X ≤ M ^ 2)
    (hps : ∀ p ∈ ps, p.Prime ∧ M < p) :
    (∑ p ∈ ps, ((Finset.Ico X (2 * X)).filter (fun m => p ∣ m)).card) =
      ((Finset.Ico X (2 * X)).filter (fun m => ∃ p ∈ ps, p ∣ m)).card := by
  classical
  let block (p : ℕ) := (Finset.Ico X (2 * X)).filter (fun m => p ∣ m)
  have hd : (↑ps : Set ℕ).PairwiseDisjoint block := by
    intro p hp q hq hne
    change Disjoint (block p) (block q)
    rw [Finset.disjoint_left]
    intro m hmp hmq
    have hm := Finset.mem_filter.mp hmp
    have hm' := Finset.mem_filter.mp hmq
    have hmRange := Finset.mem_Ico.mp hm.1
    have hp' := hps p hp
    have hq' := hps q hq
    exact hne (uniqueLargePrime m M p q (hX.trans_le hmRange.1)
      (hmRange.2.le.trans hcap) hp'.1 hq'.1 hp'.2 hq'.2 hm.2 hm'.2)
  have hunion : ps.biUnion block =
      (Finset.Ico X (2 * X)).filter (fun m => ∃ p ∈ ps, p ∣ m) := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_filter, block]
    constructor
    · rintro ⟨p,hp,hm,hdvd⟩
      exact ⟨hm,p,hp,hdvd⟩
    · rintro ⟨hm,p,hp,hdvd⟩
      exact ⟨p,hp,hm,hdvd⟩
  rw [← hunion, Finset.card_biUnion hd]
open Finset
theorem countMultiplesIoc (a b p : ℕ) (hab : a ≤ b) :
    ((Ioc a b).filter (fun m => p ∣ m)).card = b / p - a / p := by
  have hd : Disjoint ((Ioc 0 a).filter (fun m => p ∣ m))
      ((Ioc a b).filter (fun m => p ∣ m)) :=
    (Ioc_disjoint_Ioc_of_le (a := 0) (d := b) (le_refl a)).mono
      (filter_subset _ _) (filter_subset _ _)
  have he := card_union_of_disjoint hd
  rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab,
    Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at he
  omega

theorem countMultiplesDyadic (X p : ℕ) (hX : 0 < X) :
    ((Ico X (2 * X)).filter (fun m => p ∣ m)).card =
      (2 * X - 1) / p - (X - 1) / p := by
  have e : Ico X (2 * X) = Ioc (X-1) (2*X-1) := by
    ext x
    simp only [mem_Ico, mem_Ioc]
    omega
  rw [e, countMultiplesIoc _ _ _ (by omega)]

theorem countMultiplesDyadicLower (X p : ℕ) (hX : 0 < X) (hp : 0 < p) :
    (X : ℝ) / (p : ℝ) - 1 ≤ (((Ico X (2 * X)).filter (fun m => p ∣ m)).card : ℝ) := by
  let a := X - 1
  let b := 2 * X - 1
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hd : a / p ≤ b / p := Nat.div_le_div_right hab
  rw [countMultiplesDyadic X p hX, Nat.cast_sub hd]
  change (X : ℝ) / (p : ℝ) - 1 ≤ ((b/p : ℕ) : ℝ) - ((a/p : ℕ) : ℝ)
  have hb : (p : ℝ) * ((b/p : ℕ) : ℝ) + ((b%p : ℕ) : ℝ) = (b : ℝ) := by
    exact_mod_cast (add_comm _ _).trans (Nat.mod_add_div b p)
  have ha : (p : ℝ) * ((a/p : ℕ) : ℝ) + ((a%p : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast (add_comm _ _).trans (Nat.mod_add_div a p)
  have hr : ((b%p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt b hp
  have hnr : (0 : ℝ) ≤ ((a%p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hx : (b : ℝ) = (a : ℝ) + (X : ℝ) := by
    exact_mod_cast (show b = a + X by dsimp [a,b]; omega)
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hpr).2
  nlinarith

theorem combinedLargePrimeLower (X M : ℕ) (ps : Finset ℕ)
    (hX : 0 < X) (hcap : 2 * X ≤ M ^ 2)
    (hps : ∀ p ∈ ps, p.Prime ∧ M < p) :
    (X : ℝ) * (∑ p ∈ ps, (p : ℝ)⁻¹) - (ps.card : ℝ) ≤
      (((Finset.Ico X (2 * X)).filter (fun m => ∃ p ∈ ps, p ∣ m)).card : ℝ) := by
  have hb : (∑ p ∈ ps, ((X : ℝ) / (p : ℝ) - 1)) ≤
      ∑ p ∈ ps, (((Finset.Ico X (2 * X)).filter (fun m => p ∣ m)).card : ℝ) := by
    exact Finset.sum_le_sum fun p hp => countMultiplesDyadicLower X p hX (hps p hp).1.pos
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv,
    ← Finset.mul_sum] at hb
  exact_mod_cast hb.trans_eq (by
    norm_cast
    exact largePrimeMultiplesCount X M ps hX hcap hps)

open Filter Real

theorem ratioBandCount :
    ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) * log 2 / log (32 * (n : ℝ)) ≤
      ((32 * n).primeCounting : ℝ) - (n.primeCounting : ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h4 : log 4 = 2 * log 2 := by
    convert log_pow 2 2 using 1 <;> norm_num
  have h32 : log 32 = 5 * log 2 := by
    convert log_pow 2 5 using 1 <;> norm_num
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le h2)
  filter_upwards [eventually_ge_atTop (32 : ℕ), hu] with n hn hu
  rw [Nat.floor_natCast, h4] at hu
  have hx : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hx' : 0 < (n : ℝ) := by linarith
  have hlog : 0 < log n := log_pos (by linarith)
  have hm : log (32 * (n : ℝ)) ≤ 2 * log n := by
    rw [log_mul (by norm_num) hx'.ne']
    linarith [log_le_log (by norm_num : (0 : ℝ) < 32) hx]
  have hi : (n.primeCounting : ℝ) * log (32 * (n : ℝ)) ≤ 6 * (n : ℝ) * log 2 := by
    have hu' := (le_div_iff₀ hlog).mp hu
    linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n.primeCounting)]
  have he : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
  have hl : log (32 * (n : ℝ) + 1) ≤ 6 * (n : ℝ) * log 2 := by
    have ht := log_le_log (by positivity : 0 < 32 * (n : ℝ) + 1)
      (show 32 * (n : ℝ) + 1 ≤ 32 * (2 : ℝ) ^ n by linarith)
    rw [log_mul (by norm_num) (by positivity), log_pow, h32] at ht
    nlinarith
  have hp := Chebyshev.pi_ge (32 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hp
  have hr : 0 < log (32 * (n : ℝ)) := log_pos (by linarith)
  apply (div_le_iff₀ hr).2
  linarith [(div_le_iff₀ hr).1 hp, mul_pos hx' h2]

noncomputable def recipPrimes (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, (p : ℝ)⁻¹

theorem recipPrimes_sub {a b : ℕ} (h : a ≤ b) :
    recipPrimes b - recipPrimes a = ∑ p ∈ b.primesLE \ a.primesLE, (p : ℝ)⁻¹ := by
  exact sub_eq_iff_eq_add.mpr (Finset.sum_sdiff (Nat.primesLE_mono h)).symm

theorem ratioBandSum :
    ∀ᶠ n : ℕ in atTop, log 2 / (2 * log (32 * (n : ℝ))) ≤
      recipPrimes (32 * n) - recipPrimes n := by
  filter_upwards [eventually_ge_atTop (32 : ℕ), ratioBandCount] with n hn hc
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have nx : n ≤ 32 * n := by omega
  rw [recipPrimes_sub nx]
  let S := (32 * n).primesLE \ n.primesLE
  have hcard : (S.card : ℝ) = ((32 * n).primeCounting : ℝ) - (n.primeCounting : ℝ) := by
    have hm := Nat.primesLE_mono nx
    unfold S
    rw [Finset.card_sdiff_of_subset hm, Nat.cast_sub (Finset.card_le_card hm),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  rw [← hcard] at hc
  have ht : 0 < log (32 * (n : ℝ)) := log_pos (by
    have : (32 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  calc
    _ = (16 * (n : ℝ) * log 2 / log (32 * (n : ℝ))) * (32 * (n : ℝ))⁻¹ := by
      field_simp
      ring
    _ ≤ (S.card : ℝ) * (32 * (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _p ∈ S, (32 * (n : ℝ))⁻¹ := by simp
    _ ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hs := (Finset.mem_sdiff.mp hp).1
      have hpo : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hs).pos
      apply (inv_le_inv₀ (by positivity) hpo).2
      exact_mod_cast Nat.le_of_mem_primesLE hs

theorem powerBandSum :
    ∀ᶠ j : ℕ in atTop, 1 / (10 * ((j : ℝ) + 1)) ≤
      recipPrimes (32 ^ (j+1)) - recipPrimes (32 ^ j) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (32 : ℕ) by norm_num)).eventually
    ratioBandSum
  filter_upwards [ht] with j hj
  rw [pow_succ']
  refine le_trans ?_ hj
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', log_pow, Nat.cast_add, Nat.cast_one]
  have h32 : log 32 = 5 * log 2 := by
    convert log_pow 2 5 using 1 <;> norm_num
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [h32]
  apply le_of_eq
  field_simp
  ring

theorem manyBandsSum (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ t : ℕ in atTop, 1 / (10 * ((d : ℝ) + 1)) ≤
      recipPrimes (32 ^ ((d + 1) * t)) - recipPrimes (32 ^ (d * t)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 powerBandSum
  filter_upwards [eventually_ge_atTop (N+1)] with t ht
  have hpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hdt : t ≤ d * t := by simpa using Nat.mul_le_mul_right t hd
  let f (i : ℕ) := recipPrimes (32 ^ (d * t + i))
  have hs : (∑ _i ∈ Finset.range t, 1 / (10 * (((d : ℝ) + 1) * (t : ℝ)))) ≤
      ∑ i ∈ Finset.range t, (f (i+1) - f i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hu := hN (d * t + i) (by omega)
    dsimp [f]
    rw [← Nat.add_assoc]
    refine le_trans ?_ hu
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast (show d * t + i + 1 ≤ (d + 1)*t by rw [Nat.add_mul, one_mul]; omega)
  rw [Finset.sum_range_sub, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hs
  have he : (d+1)*t = d*t+t := by ring
  rw [he]
  refine le_trans ?_ hs
  exact le_of_eq (by field_simp)

theorem powerBandThreshold (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) (d t X : ℕ)
    (hd : 2 ≤ d) (hde : 2 ≤ (d : ℝ) * ε) (ht : d+2 ≤ t)
    (hX : X < 32 ^ ((d+1)*(t+1))) :
    2 * X ≤ (32 ^ (d*t)) ^ 2 ∧
    (2 * (X : ℝ)) ^ (1-ε) ≤ ((32 ^ (d*t) : ℕ) : ℝ) := by
  let k := (d+1)*(t+1)+1
  have hk : k ≤ d*t + 2*t := by
    unfold k
    rw [show (d+1)*(t+1)+1 = d*t+t+d+2 by ring]
    omega
  have hu : 2 * X ≤ 32 ^ k := by
    unfold k
    rw [pow_succ']
    omega
  constructor
  · rw [← pow_mul]
    exact hu.trans (Nat.pow_le_pow_right (by norm_num) (by
      have := Nat.mul_le_mul_right t hd
      omega))
  · have hs : (k : ℝ) ≤ (d : ℝ)*t + 2*t := by exact_mod_cast hk
    have hc : (k : ℝ) * (1-ε) ≤ (d : ℝ) * t := by
      calc
        _ ≤ ((d : ℝ) * t + 2*t) * (1-ε) :=
          mul_le_mul_of_nonneg_right hs (by linarith)
        _ ≤ _ := by
          have hp := mul_le_mul_of_nonneg_right hde (Nat.cast_nonneg (α := ℝ) t)
          nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) t)]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    calc
      _ ≤ ((32 : ℝ) ^ k) ^ (1 - ε) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by linarith)
      _ ≤ _ := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 32), Nat.cast_mul]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc

theorem manyBandsAnyX (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) (d : ℕ)
    (hd : 2 ≤ d) (hde : 2 ≤ (d : ℝ) * ε) :
    ∀ᶠ X : ℕ in atTop, ∃ M B : ℕ, 2 * X ≤ M ^ 2 ∧
      (2 * (X : ℝ)) ^ (1-ε) ≤ (M : ℝ) ∧ M ≤ B ∧ B ≤ X ∧
      1 / (10 * ((d : ℝ)+1)) ≤ recipPrimes B - recipPrimes M := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (manyBandsSum d (by omega))
  let a := 32 ^ (d+1)
  have ha : 1 < a := by
    exact one_lt_pow₀ (by norm_num) (by omega)
  filter_upwards [eventually_ge_atTop (a ^ (N+d+2)), eventually_ge_atTop (1 : ℕ)]
    with X hX hp
  let t := Nat.log a X
  have ht : N+d+2 ≤ t := Nat.le_log_of_pow_le ha hX
  have hu : X < 32 ^ ((d+1)*(t+1)) := by
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self ha X
  have hl : 32 ^ ((d+1)*t) ≤ X := by
    rw [pow_mul]
    exact Nat.pow_log_le_self a (by omega)
  obtain ⟨h1,h2⟩ := powerBandThreshold ε he he' d t X hd hde (by omega) hu
  exact ⟨32 ^ (d*t), 32 ^ ((d+1)*t), h1, h2,
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)), hl, hN t (by omega)⟩

theorem primeCountingSmall (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (X.primeCounting : ℝ) ≤ η * X := by
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop ((log 4 + 1) / η))
  filter_upwards [hp,hl,eventually_ge_atTop (2 : ℕ)] with X hp hl hx
  rw [Nat.floor_natCast] at hp
  have hpos : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  apply hp.trans
  apply (div_le_iff₀ hpos).2
  change (log 4 + 1) / η ≤ log X at hl
  have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).1 hl) (Nat.cast_nonneg (α := ℝ) X)
  linarith

theorem manyLargePrimeMultiples (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ (((Finset.Ico X (2 * X)).filter (fun m =>
        ∃ p ∈ X.primesLE, (2 * (X : ℝ)) ^ (1-ε) < (p : ℝ) ∧ p ∣ m)).card : ℝ) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max (2 : ℝ) (2/ε))
  have hd' : 2 ≤ d := by exact_mod_cast ((le_max_left _ _).trans hd.le : (2 : ℝ) ≤ d)
  have hde : 2 ≤ (d : ℝ)*ε := (div_le_iff₀ he).1 ((le_max_right _ _).trans hd.le)
  let c : ℝ := 1 / (20 * ((d : ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), manyBandsAnyX ε he he' d hd' hde,
    primeCountingSmall c hc] with X hX hb hp
  obtain ⟨M,B,hcap,hth,hmb,hbx,hs⟩ := hb
  let ps := B.primesLE \ M.primesLE
  have hps : ∀ p ∈ ps, p.Prime ∧ M < p := by
    intro p hp
    obtain ⟨hpb,hpm⟩ := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primesLE hpb
    exact ⟨hpp,lt_of_not_ge (fun h => hpm (Nat.mem_primesLE.mpr ⟨h,hpp⟩))⟩
  have hsub : ps ⊆ X.primesLE :=
    fun p h => Nat.primesLE_mono hbx (Finset.mem_sdiff.mp h).1
  have hcard : (ps.card : ℝ) ≤ c * X := by
    refine le_trans ?_ hp
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_le_card hsub
  rw [recipPrimes_sub hmb] at hs
  have hmul := combinedLargePrimeLower X M ps hX hcap hps
  have hsum : 2 * c ≤ ∑ p ∈ ps, (p : ℝ)⁻¹ := by
    refine le_trans ?_ hs
    exact le_of_eq (by unfold c; field_simp; ring)
  apply le_trans _ (le_trans hmul ?_)
  · linarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) X)]
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hm,p,hp,hdiv⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hm,p,hsub hp,hth.trans_lt (by exact_mod_cast (hps p hp).2),hdiv⟩

open scoped Classical
theorem dyadicPrefixBound (a : ℕ → ℝ) (δ : ℝ) (M : ℕ)
    (hδ : 0 ≤ δ) (hsmall : ∀ n, a n ≤ (n : ℝ))
    (hblock : ∀ n, M ≤ n → a n ≤ a (n / 2) + δ * ((n : ℝ) - ((n / 2 : ℕ) : ℝ))) :
    ∀ n, a n ≤ δ * (n : ℝ) + M := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ M
    · have hcast : (n : ℝ) ≤ M := by exact_mod_cast hn
      have hprod : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ (Nat.cast_nonneg n)
      linarith [hsmall n]
    · have hpos : 0 < n := by omega
      have hhalf : n / 2 < n := Nat.div_lt_self hpos (by decide)
      have hb := hblock n (by omega)
      linarith [ih (n / 2) hhalf]

theorem dyadicComplement (a : ℕ → ℝ) (δ : ℝ) (M : ℕ)
    (hδ : 0 ≤ δ) (hsmall : ∀ n, a n ≤ (n : ℝ))
    (hblock : ∀ n, M ≤ n → a n ≤ a (n / 2) + δ * ((n : ℝ) - ((n / 2 : ℕ) : ℝ))) :
    ∀ η > δ, ∀ᶠ n : ℕ in atTop, 1 - η ≤ ((n : ℝ) - a n) / (n : ℝ) := by
  intro η hη
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / (η - δ))
  filter_upwards [eventually_ge_atTop (max 1 K)] with n hn
  have hnK : K ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (K : ℝ) ≤ n := by exact_mod_cast hnK
  have hm : (M : ℝ) ≤ (n : ℝ) * (η - δ) := by
    apply (div_le_iff₀ (sub_pos.mpr hη)).mp
    exact (le_of_lt hK).trans hc
  apply (le_div_iff₀ hpos).mpr
  nlinarith [dyadicPrefixBound a δ M hδ hsmall hblock n]

theorem dyadicToLiminf (P : ℕ → Prop) (η : ℝ) (hη : 0 < η)
    (hbad : ∀ᶠ X : ℕ in atTop,
      (((Finset.Ico X (2 * X)).filter (fun n => ¬ P n)).card : ℝ) ≤ η/4 * X) :
    atTop.liminf (fun x : ℕ ↦ (((Nat.count P x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) := by
  let a (n : ℕ) := ((Finset.range n).filter (fun m => ¬ P m)).card
  have ha (n : ℕ) : (a n : ℝ) ≤ n := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range n) :
      a n ≤ n)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hbad
  obtain ⟨K,hK⟩ := exists_nat_gt (4/η)
  have hh (n : ℕ) (hn : 2 * (N + K) ≤ n) :
      (a n : ℝ) ≤ (a (n / 2) : ℝ) + η/2 * ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) := by
    let X := n/2
    let b := (Finset.Ico X (2 * X)).filter (fun m => ¬ P m)
    have hX : N + K ≤ X := by unfold X; omega
    have hu : (Finset.range n).filter (fun m => ¬ P m) ⊆
        ((Finset.range X).filter (fun m => ¬ P m) ∪ b) ∪ {2 * X} := by
      intro m hm
      obtain ⟨hm,hmp⟩ := Finset.mem_filter.mp hm
      have hn' := Finset.mem_range.mp hm
      by_cases hl : m < X
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hmp⟩))
      by_cases hh : m < 2 * X
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_of_not_gt hl,hh⟩,hmp⟩))
      apply Finset.mem_union_right
      apply Finset.mem_singleton.mpr
      unfold X at *
      omega
    have hi : a n ≤ a X + b.card + 1 := by
      exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_singleton _).le))
    have hr : (a n : ℝ) ≤ (a X : ℝ) + (b.card : ℝ) + 1 := by exact_mod_cast hi
    have hx : 4 ≤ (X : ℝ) * η := by
      apply (div_le_iff₀ hη).1
      exact hK.le.trans (by exact_mod_cast (show K ≤ X by omega))
    have h2 : (2 : ℝ) * X ≤ n := by
      exact_mod_cast (show 2 * X ≤ n by unfold X; omega)
    have hb : (b.card : ℝ) ≤ η/4 * X := hN X (by omega)
    change (a n : ℝ) ≤ (a X : ℝ) + η/2 * ((n : ℝ) - (X : ℝ))
    linarith [mul_le_mul_of_nonneg_right h2 hη.le]
  have hlim := dyadicComplement (fun n => (a n : ℝ)) (η/2) (2 * (N + K))
    (by linarith) ha hh η (by linarith)
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [hlim] with n hn
  have hp : (Nat.count P n : ℝ) + (a n : ℝ) = n := by
    rw [Nat.count_eq_card_filter_range]
    exact_mod_cast ((Finset.card_filter_add_card_filter_not (s := Finset.range n) P).trans
      (Finset.card_range n))
  rw [← EReal.coe_one, ← EReal.coe_sub]
  apply EReal.coe_le_coe_iff.mpr
  rw [show (Nat.count P n : ℝ) = (n : ℝ) - a n by linarith]
  exact hn

open Nat Filter Finset

open Erdos1201

def smoothSet1201 (Y : ℝ) : Set ℕ :=
  { m | ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ Y }

theorem smoothSetMul (Y : ℝ) (a b : ℕ) :
    a * b ∈ smoothSet1201 Y ↔ a ∈ smoothSet1201 Y ∧ b ∈ smoothSet1201 Y := by
  constructor
  · intro h
    exact ⟨fun p hp ha => h p hp (hp.dvd_mul.mpr (.inl ha)),
           fun p hp hb => h p hp (hp.dvd_mul.mpr (.inr hb))⟩
  · rintro ⟨ha,hb⟩ p hp hm
    exact (hp.dvd_mul.mp hm).elim (ha p hp) (hb p hp)

theorem badOnlySmooth (ε : ℝ) (k X n : ℕ) (hn : 1 ≤ n) (hx : n < 2 * X)
    (hbad : n ∉ Erdos1201Set ε k) :
    ∀ i ≤ k, n+i ∈ smoothSet1201 ((2 * (X : ℝ)) ^ (1 - min ε 1)) := by
  intro i hi p hp hdiv
  let A := ∏ j ∈ range (k+1), (n+j)
  have hpos : 0 < A := Finset.prod_pos fun _ _ => by omega
  have hh : p ∣ A :=
    hdiv.trans (Finset.dvd_prod_of_mem (fun j => n+j) (Finset.mem_range.mpr (by omega)))
  have hb : BddAbove {q : ℕ | q.Prime ∧ q ∣ A} := ⟨A, fun q hq => Nat.le_of_dvd hpos hq.2⟩
  have hs : p ≤ sSup {q : ℕ | q.Prime ∧ q ∣ A} := le_csSup hb ⟨hp,hh⟩
  have hneg : ((sSup {q : ℕ | q.Prime ∧ q ∣ A} : ℕ) : ℝ) ≤ (n : ℝ) ^ (1-ε) :=
    le_of_not_gt hbad
  calc
    _ ≤ (n : ℝ) ^ (1-ε) := (Nat.cast_le.mpr hs).trans hneg
    _ ≤ (n : ℝ) ^ (1-min ε 1) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [min_le_left ε 1])
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx.le)
      (by linarith [min_le_right ε 1])


namespace GP1201

noncomputable def exceptionalPrime (ε : ℝ) (X : ℕ) : Finset ℕ :=
  (W X).filter (fun m => m ∉ smoothSet1201 ((2 * (X : ℝ)) ^ (1-ε)))

noncomputable def centerFreq (ε : ℝ) (X : ℕ) : ℝ :=
  ((exceptionalPrime ε X).card : ℝ) / (3 * X)

noncomputable def coeff (ε : ℝ) (X : ℕ) := centered (exceptionalPrime ε X) (centerFreq ε X)

theorem centerGap (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c ≤ centerFreq ε X := by
  obtain ⟨c,hc,hm⟩ := manyLargePrimeMultiples ε he he'
  refine ⟨c/3, by positivity, ?_⟩
  filter_upwards [hm,eventually_ge_atTop (1 : ℕ)] with X hh hX
  have hp : (0 : ℝ) < X := by exact_mod_cast hX
  unfold centerFreq
  apply (le_div_iff₀ (by positivity)).mpr
  rw [show (c / 3) * (3 * X) = c * X by ring]
  refine hh.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro m h
  obtain ⟨hm,p,hp,hgt,hdiv⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ico.mp hm
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,
    fun h => (not_lt_of_ge (h p (Nat.prime_of_mem_primesLE hp) hdiv)) hgt⟩

theorem coeffMeanZero (ε : ℝ) (X : ℕ) (hX : 0 < X) : ∑ n ∈ W X, coeff ε X n = 0 := by
  have he : (W X).filter (fun n => n ∈ exceptionalPrime ε X) = exceptionalPrime ε X := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  have hw : (W X).card = 3 * X := by
    unfold W
    rw [Nat.card_Ico]
    omega
  unfold coeff centered bit centerFreq
  rw [sum_sub_distrib,sum_boole,he,sum_const,hw,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity : 3 * (X:ℝ) ≠ 0),sub_self]

def SmallSpectralMass : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ τ : ℝ, 0 < τ → ∃ H : ℕ, 0 < H ∧
    ∀ᶠ X : ℕ in atTop, energy X H (coeff ε X) ≤ τ * H * X

theorem erdos_1201_of_smallSpectralMass (hspec : SmallSpectralMass) :
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) := by
  intro ε he η' hη'
  by_cases ht : η' = ⊤
  · exact ⟨0, by rw [ht, EReal.sub_top]; exact bot_le⟩
  let η : ℝ := η'.toReal
  have hη : 0 < η := EReal.toReal_pos hη' ht
  have hcoe : (η : EReal) = η' := EReal.coe_toReal ht (ne_of_gt (bot_le.trans_lt hη'))
  rw [← hcoe]
  let e := min ε 1
  obtain ⟨c,hc,hm⟩ := centerGap e (lt_min he zero_lt_one) (min_le_right _ _)
  let u := c * Real.exp (-1) / 132
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨H,hH,hs⟩ := hspec e (lt_min he zero_lt_one) (min_le_right _ _)
    (Real.sqrt π * (66*u^2*(η/4))) (by positivity)
  obtain ⟨D,hD,ht⟩ := chooseRadius H hH u hu
  refine ⟨2*D,dyadicToLiminf (· ∈ Erdos1201Set ε (2*D)) η hη ?_⟩
  filter_upwards [hm,hs,eventually_ge_atTop D] with X hc' hh hx
  have hX : 1 ≤ X := by omega
  have hr : 132*u ≤ centerFreq e X * Real.exp (-1) := by
    unfold u
    linarith [mul_le_mul_of_nonneg_right hc' (Real.exp_pos (-1)).le]
  refine holeDensity X H D hH hD hx (exceptionalPrime e X) _ (filter_subset _ _)
    (filter_subset _ _) ?_ (centerFreq e X) u (η/4) hu (hc.le.trans hc') hr ht hh
  intro m h i hi
  obtain ⟨hm,hb⟩ := mem_filter.mp h
  obtain ⟨hl,hu'⟩ := mem_Ico.mp hm
  intro hbad
  exact (mem_filter.mp hbad).2 (badOnlySmooth ε (2*D) X m (hX.trans hl) hu' hb i hi)
end GP1201

open scoped Classical
noncomputable section
namespace GP1201

def cutoff (ε : ℝ) (X : ℕ) := (2 * (X : ℝ)) ^ (1-ε)
def ps (ε : ℝ) (X : ℕ) := (4*X).primesLE.filter (fun p : ℕ => cutoff ε X < (p : ℝ))
def mass (ε : ℝ) (X : ℕ) := ∑ p ∈ ps ε X, (p : ℝ)⁻¹

theorem cutoffLarge (ε : ℝ) (he : ε ≤ 1/4) (X : ℕ) (hX : 2 ≤ X) :
    4 * (X : ℝ) ≤ (cutoff ε X)^2 := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have he' : (4 * (X : ℝ))^2 ≤ ((cutoff ε X)^2)^2 := by
    calc
      _ ≤ (2 * (X:ℝ))^3 := by nlinarith only [mul_nonneg (sq_nonneg (X:ℝ)) (sub_nonneg.mpr hx)]
      _ = (2 * (X : ℝ))^((3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := by
        unfold cutoff
        rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ 2*(X:ℝ)) (1-ε) 2,
          ←Real.rpow_mul_natCast (by positivity : 0 ≤ 2*(X:ℝ))]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        norm_num
        linarith
  nlinarith only [he',sq_nonneg (cutoff ε X)]

theorem single (ε : ℝ) (he : ε ≤ 1/4) (X : ℕ) (hX : 2 ≤ X) (m p q : ℕ)
    (hm : 0 < m) (hm' : m ≤ 4*X)
    (hp : p ∈ ps ε X) (hq : q ∈ ps ε X) (hdp : p ∣ m) (hdq : q ∣ m) : p = q := by
  by_contra hne
  obtain ⟨hl,hu⟩ := mem_filter.mp hp
  obtain ⟨hl',hu'⟩ := mem_filter.mp hq
  have hpp := Nat.prime_of_mem_primesLE hl
  have hqq := Nat.prime_of_mem_primesLE hl'
  have hc : Nat.Coprime p q := (Nat.coprime_primes hpp hqq).mpr hne
  have hdiv : p * q ∣ m := hc.mul_dvd_of_dvd_of_dvd hdp hdq
  have hle : (p : ℝ) * q ≤ 4*(X:ℝ) := by exact_mod_cast (Nat.le_of_dvd hm hdiv).trans hm'
  have hpos : 0 ≤ cutoff ε X := by unfold cutoff; positivity
  have h := mul_lt_mul_of_pos_right hu (hpos.trans_lt hu')
  nlinarith only [h,hle,cutoffLarge ε he X hX,mul_le_mul_of_nonneg_left hu'.le hpos]

theorem prefixPrimeCount (ε : ℝ) (he : ε ≤ 1/4) (X N : ℕ) (hX : 2 ≤ X)
    (hN : N ≤ 4 * X) :
    (∑ p ∈ ps ε X, ((Ico X N).filter (fun m => p ∣ m)).card) =
      ((Ico X N).filter (fun m => m ∈ exceptionalPrime ε X)).card := by
  classical
  let block (p : ℕ) := (Ico X N).filter (fun m => p ∣ m)
  have hd : (↑(ps ε X) : Set ℕ).PairwiseDisjoint block := by
    intro p hp q hq hne
    change Disjoint (block p) (block q)
    rw [Finset.disjoint_left]
    intro m hmp hmq
    obtain ⟨hm,hpm⟩ := mem_filter.mp hmp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    exact hne (single ε he X hX m p q (by omega) (by omega) hp hq hpm (mem_filter.mp hmq).2)
  have hunion : (ps ε X).biUnion block =
      (Ico X N).filter (fun m => m ∈ exceptionalPrime ε X) := by
    ext m
    constructor
    · intro hm
      obtain ⟨p,hp,hpm⟩ := mem_biUnion.mp hm
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      obtain ⟨hm,hdiv⟩ := mem_filter.mp hpm
      obtain ⟨hml,hmu⟩ := mem_Ico.mp hm
      exact mem_filter.mpr ⟨hm, mem_filter.mpr ⟨mem_Ico.mpr ⟨hml,by omega⟩,
        fun h => (not_lt_of_ge (h p (Nat.prime_of_mem_primesLE hl) hdiv)) hu⟩⟩
    · intro hm
      obtain ⟨hm,hb⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := mem_Ico.mp hm
      have hh := (mem_filter.mp hb).2
      by_contra h
      apply hh
      intro p hp hdiv
      by_contra! hgt
      apply h
      have hle := Nat.le_of_dvd (show 0 < m by omega) hdiv
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,hgt⟩,
        mem_filter.mpr ⟨hm,hdiv⟩⟩
  rw [← hunion, Finset.card_biUnion hd]

theorem singleError (X N p : ℕ) (hX : 0 < X) (hN : X ≤ N) (hp : 0 < p) :
    |(((Ico X N).filter (fun m => p ∣ m)).card : ℝ) -
      ((N : ℝ) - X) * (p : ℝ)⁻¹| ≤ 1 := by
  let a := X - 1
  let b := N - 1
  have hab : a ≤ b := by unfold a b; omega
  have hd : a / p ≤ b / p := Nat.div_le_div_right hab
  have hI : Ico X N = Ioc a b := by
    ext m
    simp only [mem_Ico,mem_Ioc]
    unfold a b
    omega
  rw [hI,countMultiplesIoc _ _ _ hab,Nat.cast_sub hd]
  have hb : (p : ℝ) * ((b/p : ℕ) : ℝ) + ((b%p : ℕ) : ℝ) = (b : ℝ) := by
    exact_mod_cast (add_comm _ _).trans (Nat.mod_add_div b p)
  have ha : (p : ℝ) * ((a/p : ℕ) : ℝ) + ((a%p : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast (add_comm _ _).trans (Nat.mod_add_div a p)
  have hr : ((b%p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt b hp
  have hs : ((a%p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt a hp
  have hx : (b : ℝ) + X = (a : ℝ) + N := by
    exact_mod_cast (show b + X = a + N by unfold a b; omega)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  rw [abs_le]
  constructor <;> field_simp <;>
    linarith [Nat.cast_nonneg (α := ℝ) (a%p),Nat.cast_nonneg (α := ℝ) (b%p)]

theorem massError (ε : ℝ) (he : ε ≤ 1/4) (X N : ℕ) (hX : 2 ≤ X)
    (hl : X ≤ N) (hn : N ≤ 4*X) :
    |(∑ m ∈ Ico X N, bit (exceptionalPrime ε X) m) -
      ((N : ℝ) - X) * mass ε X| ≤ ((4*X).primeCounting : ℝ) := by
  unfold bit mass
  rw [sum_boole,←prefixPrimeCount ε he X N hX hn,Nat.cast_sum,mul_sum,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p ∈ ps ε X, (1 : ℝ) := by
      refine sum_le_sum ?_
      intro p hp
      exact singleError X N p (by omega) hl (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,←Nat.primesLE_card_eq_primeCounting]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem prefixBound (ε : ℝ) (he : ε ≤ 1/4) (X N : ℕ) (hX : 2 ≤ X)
    (hl : X ≤ N) (hn : N ≤ 4*X) :
    |∑ n ∈ Ico X N, coeff ε X n| ≤ 2*((4*X).primeCounting : ℝ) := by
  let r := mass ε X
  let c := centerFreq ε X
  let P := ((4*X).primeCounting : ℝ)
  let A (M : ℕ) := ∑ m ∈ Ico X M, bit (exceptionalPrime ε X) m
  have hh (M : ℕ) (hm : X ≤ M) :
      ∑ m ∈ Ico X M, coeff ε X m = A M - ((M : ℝ) - X)*c := by
    unfold coeff centered
    rw [sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hm]
  have h0 := coeffMeanZero ε X (by omega)
  unfold W at h0
  rw [hh _ (by omega)] at h0
  have hR : |A (4*X) - (((4*X:ℕ):ℝ)-X)*r| ≤ P := massError ε he X _ hX (by omega) le_rfl
  have hL : |A N - ((N:ℝ)-X)*r| ≤ P := massError ε he X _ hX hl hn
  have hB : |((((4*X:ℕ):ℝ)-X) * (r-c))| ≤ P := by
    rw [mul_sub,←sub_eq_zero.mp h0,abs_sub_comm]
    exact hR
  have hm : |(((N:ℝ)-X)*(r-c))| ≤ P := by
    apply le_trans _ hB
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl)),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (show X ≤ 4*X by omega)))]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_le.mpr hn : (N:ℝ) ≤ ((4*X:ℕ):ℝ))]) (abs_nonneg _)
  rw [hh _ hl]
  rw [abs_le] at hL hm ⊢
  change -(2*P) ≤ A N - ((N:ℝ)-X)*c ∧ A N - ((N:ℝ)-X)*c ≤ 2*P
  constructor <;> linarith

def unitPhase (t : ℝ) (n : ℕ) := Complex.exp (↑(t * Real.log (n : ℝ)) * Complex.I)
theorem phaseDelta (t : ℝ) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ‖unitPhase t b - unitPhase t a‖ ≤ |t| * (Real.log (b:ℝ) - Real.log (a:ℝ)) := by
  let d := t * (Real.log (b:ℝ) - Real.log (a:ℝ))
  have he : unitPhase t b - unitPhase t a =
      (Complex.exp (Complex.I * d) - 1) * unitPhase t a := by
    unfold unitPhase d
    rw [sub_mul,one_mul,←Complex.exp_add]
    push_cast
    congr 2
    ring
  have hn : ‖unitPhase t a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [he,norm_mul,hn,mul_one]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  have h : Real.log (a:ℝ) ≤ Real.log (b:ℝ) :=
    Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
  unfold d
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]

theorem phaseTV (t : ℝ) (X : ℕ) (hX : 0 < X) :
    ∑ i ∈ range (3*X-1), ‖unitPhase t (X+(i+1)) - unitPhase t (X+i)‖ ≤ |t| * 3 := by
  let L (i : ℕ) := Real.log ((X+i : ℕ) : ℝ)
  calc
    _ ≤ ∑ i ∈ range (3*X-1), |t| * (L (i+1) - L i) := by
      exact sum_le_sum (fun i _ => phaseDelta t _ _ (by omega) (by omega))
    _ ≤ _ := by
      rw [←mul_sum,sum_range_sub]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      unfold L
      have ha : (0 : ℝ) < X := by exact_mod_cast hX
      have hb : (0 : ℝ) < ((X+(3*X-1):ℕ) : ℝ) := by exact_mod_cast (show 0 < X+(3*X-1) by omega)
      have hd : ((X+(3*X-1):ℕ) : ℝ) ≤ 4 * (X:ℝ) := by exact_mod_cast (show X+(3*X-1) ≤ 4*X by omega)
      rw [Nat.add_zero,←Real.log_div hb.ne' ha.ne']
      have hc := (div_le_iff₀ ha).mpr hd
      linarith [Real.log_le_sub_one_of_pos (div_pos hb ha)]

def specDP (ε : ℝ) (X : ℕ) (t : ℝ) := DP (W X) (fun n => (coeff ε X n : ℂ)) t

theorem lowFreq (ε : ℝ) (he : ε ≤ 1/4) (X : ℕ) (hX : 2 ≤ X) (t : ℝ) :
    ‖specDP ε X t‖ ≤ 6 * |t| * ((4*X).primeCounting : ℝ) := by
  let f (i : ℕ) := unitPhase t (X+i)
  let g (i : ℕ) := (coeff ε X (X+i) : ℂ)
  have hg (j : ℕ) : ∑ i ∈ range j, g i = (↑(∑ m ∈ Ico X (X+j), coeff ε X m) : ℂ) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,Complex.ofReal_sum]
  have h0 : ∑ i ∈ range (3 * X), g i = 0 := by
    rw [hg,show X+3*X = 4*X by omega,show ∑ m ∈ Ico X (4*X), coeff ε X m = 0 from
      coeffMeanZero ε X (by omega),Complex.ofReal_zero]
  have heq : specDP ε X t = ∑ i ∈ range (3*X), f i • g i := by
    unfold specDP DP W
    rw [sum_Ico_eq_sum_range,show 4*X-X = 3*X by omega]
    exact sum_congr rfl (fun i _ => mul_comm (g i) (f i))
  have hAbel := sum_range_by_parts f g (3*X)
  rw [h0,smul_zero,zero_sub] at hAbel
  rw [heq,hAbel,norm_neg]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range (3*X-1), ‖f (i+1)-f i‖ * (2*((4*X).primeCounting : ℝ)) := by
      refine sum_le_sum ?_
      intro i hi
      have := mem_range.mp hi
      rw [norm_smul,hg,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (prefixBound ε he X _ hX (by omega) (by omega)) (norm_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (phaseTV t X (by omega))
        (by positivity : 0 ≤ 2*((4*X).primeCounting : ℝ)))
      exact le_of_eq (by ring)

theorem fixedRange (ε : ℝ) (he : ε ≤ 1/4) (V : ℝ) (hv : 0 < V) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ V → ‖specDP ε X t‖ ≤ δ * X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (primeCountingSmall (δ/(24*V)) (by positivity))
  filter_upwards [eventually_ge_atTop (N+2)] with X hx
  intro t ht
  have hh := hN (4*X) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  apply (lowFreq ε he X (by omega) t).trans
  calc
    _ ≤ 6*V*(δ/(24*V)*(4*X)) := by gcongr
    _ = _ := by field_simp; ring
end GP1201

namespace GP1201
def vCut (X : ℕ) := Real.sqrt ((X:ℝ)/(1+(4*X).primeCounting))

theorem vCutLarge (R : ℝ) (hr : 0 < R) : ∀ᶠ X : ℕ in atTop, R ≤ vCut X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (primeCountingSmall (1/(8*R^2)) (by positivity))
  obtain ⟨M,hM⟩ := exists_nat_gt (2*R^2)
  filter_upwards [eventually_ge_atTop (N+M)] with X hx
  have hh := hN (4*X) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  have hb : 2*R^2 ≤ X := hM.le.trans (Nat.cast_le.mpr (by omega))
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp at hh
  linarith

theorem lowMass (ε : ℝ) (he : ε ≤ 1/4) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop,
    (∫ t in Set.Icc (-(vCut X)) (vCut X), ‖specDP ε X t‖^2) ≤ δ * (X:ℝ)^2 := by
  filter_upwards [vCutLarge (72/δ) (by positivity),eventually_ge_atTop (2:ℕ)] with X hv hX
  let V := vCut X
  let P := ((4*X).primeCounting:ℝ)
  have hp : 0 < V := (show 0 < (72:ℝ)/δ by positivity).trans_le hv
  have hg : V^2 * (1+P) = X := by
    unfold V vCut P
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have heq : 72 ≤ δ * V := by linarith [(div_le_iff₀ hd).mp hv]
  have hcnt : Continuous (fun t => ‖specDP ε X t‖^2) := by unfold specDP DP; fun_prop
  calc
    _ ≤ ∫ _t in Set.Icc (-V) V, (6 * V * (1+P))^2 := by
      refine setIntegral_mono_on hcnt.integrableOn_Icc
        (continuous_const.integrableOn_Icc) measurableSet_Icc ?_
      intro t ht
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (lowFreq ε he X hX t).trans
      have hh : |t| ≤ V := abs_le.mpr ht
      exact mul_le_mul (by gcongr) (show P ≤ 1+P by linarith) (Nat.cast_nonneg _) (by positivity)
    _ = 72 * V^3 * (1+P)^2 := by
      rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,max_eq_left (by linarith)]
      ring
    _ ≤ _ := by
      rw [←hg]
      nlinarith only [mul_le_mul_of_nonneg_right heq
        (show 0 ≤ V^3 * (1+P)^2 by positivity)]
end GP1201

namespace GP1201
theorem absCoeff (ε : ℝ) (X : ℕ) (hX : 0 < X) (n : ℕ) : |coeff ε X n| ≤ 1 := by
  have hh : (exceptionalPrime ε X).card ≤ 3*X := by
    have hc : (exceptionalPrime ε X).card ≤ (W X).card := card_le_card (filter_subset _ _)
    unfold W at hc
    rw [Nat.card_Ico] at hc
    omega
  have h0 : 0 ≤ centerFreq ε X := by unfold centerFreq; positivity
  have h1 : centerFreq ε X ≤ 1 := by
    unfold centerFreq
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hh
  unfold coeff centered bit
  rw [abs_le]
  split <;> constructor <;> linarith

theorem formBound (ε : ℝ) (X H : ℕ) (hX : 0 < X) (hH : 0 < H) :
    form X H (coeff ε X) (coeff ε X) ≤ 198 * H * X := by
  calc
    _ ≤ ∑ _m ∈ W X, 66 * (H:ℝ) := by
      refine sum_le_sum ?_
      intro m hm
      apply le_trans _ (rowAny X H m hX hH hm)
      refine sum_le_sum ?_
      intro n _
      apply mul_le_of_le_one_left (show 0 ≤ kernel (lg X H) m n from (Real.exp_pos _).le)
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_one₀ (absCoeff ε X hX m) (abs_nonneg _) (absCoeff ε X hX n)
    _ = _ := by
      unfold W
      rw [sum_const,Nat.card_Ico,show 4*X-X = 3*X by omega,nsmul_eq_mul]
      push_cast
      ring

def scale (X H : ℕ) : ℝ := 2 * ((X : ℝ) / H)
def weighted (ε : ℝ) (X H : ℕ) (x : ℝ) :=
  gauss x * ‖specDP ε X (scale X H * x)‖^2

theorem eqEnergy (ε : ℝ) (X H : ℕ) :
    energy X H (coeff ε X) = ∫ x : ℝ, weighted ε X H x := by
  unfold energy weighted specDP DP trigSum lg phase scale
  simp_rw [show ∀ x y : ℝ, 2*((X:ℝ)/H)*x*y = 2*((X:ℝ)/H*y)*x by intros; ring]

theorem weightedIntegrable (ε : ℝ) (X H : ℕ) : Integrable (weighted ε X H) :=
  dp_gauss_integrable (W X) (fun n => (coeff ε X n : ℂ)) ((X:ℝ)/H)

theorem weightedBound (ε : ℝ) (X H : ℕ) (hX : 0 < X) (hH : 0 < H) :
    (∫ x : ℝ, weighted ε X H x) ≤ Real.sqrt π * (198 * H * X) := by
  rw [←eqEnergy, formEnergy]
  exact mul_le_mul_of_nonneg_left (formBound ε X H hX hH) (Real.sqrt_nonneg _)

theorem doubleScale (ε : ℝ) (X H : ℕ) (x : ℝ) :
    weighted ε X (2*H) (2*x) = gauss (2*x) * ‖specDP ε X (scale X H * x)‖^2 := by
  unfold weighted
  rw [show scale X (2*H) * (2*x) = scale X H * x by
    unfold scale
    push_cast
    ring]
end GP1201

namespace GP1201

def band (X : ℕ) (L : ℝ) : Set ℝ :=
  Set.Icc (-(X:ℝ)/L) ((X:ℝ)/L) \ Set.Icc (-(vCut X)) (vCut X)
def sqDP (ε : ℝ) (X : ℕ) (t : ℝ) := ‖specDP ε X t‖^2

theorem twoBands (ε : ℝ) (X : ℕ) (L : ℝ) :
    (∫ t in Set.Icc (-(X:ℝ)/L) ((X:ℝ)/L), sqDP ε X t) ≤
      (∫ t in Set.Icc (-(vCut X)) (vCut X), sqDP ε X t) + ∫ t in band X L, sqDP ε X t := by
  let A := Set.Icc (-(X:ℝ)/L) ((X:ℝ)/L)
  let B := Set.Icc (-(vCut X)) (vCut X)
  have hc : Continuous (sqDP ε X) := by
    change Continuous (fun t => ‖specDP ε X t‖^2)
    unfold specDP DP
    fun_prop
  have ha : IntegrableOn (sqDP ε X) A := hc.integrableOn_Icc
  have hb : IntegrableOn (sqDP ε X) B := hc.integrableOn_Icc
  have hd : IntegrableOn (sqDP ε X) (band X L) := ha.mono_set Set.sdiff_subset
  have hm : MeasurableSet (band X L) := measurableSet_Icc.diff measurableSet_Icc
  have hn : Disjoint B (band X L) := Set.disjoint_left.mpr fun t ht h => h.2 ht
  rw [←setIntegral_union hn hm hb hd]
  apply setIntegral_mono_set (hb.union hd)
  · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  · apply Filter.Eventually.of_forall
    intro t ht
    by_cases h : t ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨ht,h⟩

theorem cutoffDominance (ε : ℝ) (X H : ℕ) (L R : ℝ) (hX : 0 < X) (hH : 0 < H)
    (hl : 0 < L) (hr : 0 < R) (hbig : 2*R*L ≤ H) (x : ℝ) :
    weighted ε X (2*H) (2*x) ≤
      (Set.Icc (-(X:ℝ)/L) ((X:ℝ)/L)).indicator (sqDP ε X) (scale X H * x) +
        Real.exp (-(3*R^2)) * weighted ε X H x := by
  have hsc : 0 < scale X H := by unfold scale; positivity
  have hs : scale X H * R ≤ (X:ℝ)/L := by
    have hu : (0 : ℝ) < H := by positivity
    unfold scale
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) X)]
  rw [doubleScale]
  by_cases h : scale X H * x ∈ Set.Icc (-(X:ℝ)/L) ((X:ℝ)/L)
  · rw [Set.indicator_of_mem h]
    apply le_add_of_le_of_nonneg
    · unfold sqDP
      apply mul_le_of_le_one_left (sq_nonneg _)
      unfold gauss
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (sq_nonneg _)
    · unfold weighted gauss
      positivity
  rw [Set.indicator_of_notMem h,zero_add]
  have hx : R < |x| := by
    by_contra! hle
    apply h
    rw [neg_div]
    exact abs_le.mp ((abs_mul _ _).le.trans (by
      rw [abs_of_pos hsc]
      exact (mul_le_mul_of_nonneg_left hle hsc.le).trans hs))
  unfold weighted
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold gauss
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith [sq_abs x]

theorem tailMass (ε : ℝ) (X H : ℕ) (L R : ℝ) (hX : 0 < X) (hH : 0 < H)
    (hl : 0 < L) (hr : 0 < R) (hbig : 2*R*L ≤ H) :
    (2:ℝ)⁻¹ * energy X (2*H) (coeff ε X) ≤
      (scale X H)⁻¹ * (∫ t in Set.Icc (-(X:ℝ)/L) ((X:ℝ)/L), sqDP ε X t) +
      Real.exp (-(3*R^2)) * (Real.sqrt π * (198 * H * X)) := by
  let A := Set.Icc (-(X:ℝ)/L) ((X:ℝ)/L)
  have hsc : 0 < scale X H := by unfold scale; positivity
  have hc : Continuous (sqDP ε X) := by
    change Continuous (fun t => ‖specDP ε X t‖^2)
    unfold specDP DP
    fun_prop
  have hA : IntegrableOn (sqDP ε X) A := hc.integrableOn_Icc
  have hI : Integrable (fun x => A.indicator (sqDP ε X) (scale X H*x)) :=
    (integrable_comp_mul_left_iff _ hsc.ne').mpr (hA.integrable_indicator measurableSet_Icc)
  have hW := (weightedIntegrable ε X H).const_mul (Real.exp (-(3*R^2)))
  have hb := integral_mono_of_nonneg
    (f := fun x => weighted ε X (2*H) (2*x))
    (Filter.Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (hI.add hW) (Filter.Eventually.of_forall (cutoffDominance ε X H L R hX hH hl hr hbig))
  dsimp only [Pi.add_apply] at hb
  rw [integral_add hI hW,Measure.integral_comp_mul_left,Measure.integral_comp_mul_left,
    integral_indicator measurableSet_Icc,integral_const_mul,smul_eq_mul,smul_eq_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)⁻¹),abs_of_pos (inv_pos.mpr hsc)] at hb
  rw [eqEnergy]
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (weightedBound ε X H hX hH) (Real.exp_pos _).le))
end GP1201

namespace GP1201

def MidInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ X : ℕ in atTop, (∫ t in band X L, sqDP ε X t) ≤ δ * (X:ℝ)^2

theorem chooseR (τ : ℝ) (ht : 0 < τ) :
    ∃ R : ℝ, 0 < R ∧ Real.exp (-(3*R^2)) * (Real.sqrt π * 198) ≤ τ/2 := by
  let R := 1 + (Real.sqrt π * 198) / (τ/2)
  have hr : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  refine ⟨R,by linarith,?_⟩
  have hh : (Real.sqrt π * 198) / (τ/2) ≤ Real.exp (3*R^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    change (Real.sqrt π * 198) / (τ/2) ≤ _
    have h : (Real.sqrt π * 198) / (τ/2) = R - 1 := by unfold R; ring
    rw [h]
    nlinarith
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀ (by positivity)).mp hh

theorem smallFromMid (ha : MidInput) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/4)
    (τ : ℝ) (ht : 0 < τ) :
    ∃ J : ℕ, 0 < J ∧ ∀ᶠ X : ℕ in atTop, energy X J (coeff ε X) ≤ τ * J * X := by
  obtain ⟨L,hl,hm⟩ := ha ε he he' (τ/2) (by positivity)
  obtain ⟨R,hr,hR⟩ := chooseR τ ht
  obtain ⟨H,hbig⟩ := exists_nat_gt (2*R*L)
  have hH : 0 < H := by exact_mod_cast ((by positivity : 0 < 2*R*L).trans hbig)
  refine ⟨2*H, by omega, ?_⟩
  filter_upwards [hm,lowMass ε he' (τ/2) (by positivity),
    eventually_ge_atTop (1:ℕ)] with X hm hlow hx
  have hX : 0 < X := hx
  have hall : (∫ t in Set.Icc (-(X:ℝ)/L) ((X:ℝ)/L), sqDP ε X t) ≤ τ * (X:ℝ)^2 :=
    (twoBands ε X L).trans ((add_le_add hlow hm).trans (by exact le_of_eq (by ring)))
  have hb := tailMass ε X H L R hX hH hl hr hbig.le
  have hs : 0 < scale X H := by unfold scale; positivity
  have h1 := mul_le_mul_of_nonneg_left hall (inv_pos.mpr hs).le
  have h2 := mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ (H:ℝ)*X)
  have hh : (scale X H)⁻¹ * (τ * (X:ℝ)^2) = τ / 2 * H * X := by
    unfold scale
    field_simp
  rw [hh] at h1
  push_cast
  linarith

theorem erdos_1201_of_midInput (hmid : MidInput) :
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) := by
  intro ε he η' hη'
  by_cases ht : η' = ⊤
  · exact ⟨0, by rw [ht, EReal.sub_top]; exact bot_le⟩
  let η : ℝ := η'.toReal
  have hη : 0 < η := EReal.toReal_pos hη' ht
  have hcoe : (η : EReal) = η' := EReal.coe_toReal ht (ne_of_gt (bot_le.trans_lt hη'))
  rw [← hcoe]
  let e := min ε (1/4)
  have he1 : 0 < e := lt_min he (by norm_num)
  have he2 : e ≤ 1/4 := min_le_right _ _
  have he3 : e ≤ 1 := by linarith
  obtain ⟨c,hc,hm⟩ := centerGap e he1 he3
  let u := c * Real.exp (-1) / 132
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨H,hH,hs⟩ := smallFromMid hmid e he1 he2
    (Real.sqrt π * (66*u^2*(η/4))) (by positivity)
  obtain ⟨D,hD,ht⟩ := chooseRadius H hH u hu
  refine ⟨2*D,dyadicToLiminf (· ∈ Erdos1201Set ε (2*D)) η hη ?_⟩
  filter_upwards [hm,hs,eventually_ge_atTop D] with X hc' hh hx
  have hX : 1 ≤ X := by omega
  have hr : 132*u ≤ centerFreq e X * Real.exp (-1) := by
    unfold u
    linarith [mul_le_mul_of_nonneg_right hc' (Real.exp_pos (-1)).le]
  refine holeDensity X H D hH hD hx (exceptionalPrime e X) _ (filter_subset _ _)
    (filter_subset _ _) ?_ (centerFreq e X) u (η/4) hu (hc.le.trans hc') hr ht hh
  intro m h i hi
  obtain ⟨hm,hb⟩ := mem_filter.mp h
  obtain ⟨hl,hu'⟩ := mem_Ico.mp hm
  intro hbad
  apply (mem_filter.mp hbad).2
  intro p hp hdiv
  apply (badOnlySmooth ε (2*D) X m (hX.trans hl) hu' hb i hi p hp hdiv).trans
  have hbase : 1 ≤ 2*(X:ℝ) := by exact_mod_cast (show 1 ≤ 2*X by omega)
  have he4 : e ≤ min ε 1 := le_min (min_le_left _ _) he3
  exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
end GP1201

end

noncomputable section
namespace GP1201

def ph (u : ℝ) := Complex.exp (Complex.I * u)
def jump (n : ℕ) := Real.log ((n:ℝ)+1) - Real.log (n:ℝ)
def den (t : ℝ) (n : ℕ) := ph (t * jump n) - 1
def invD (t : ℝ) (n : ℕ) := (den t n)⁻¹

theorem phLip (a b : ℝ) : ‖ph a - ph b‖ ≤ |a-b| := by
  have he : ph a - ph b = (ph (a-b) - 1) * ph b := by
    unfold ph
    rw [sub_mul,one_mul,←Complex.exp_add]
    push_cast
    congr 2
    ring
  have hn : ‖ph b‖ = 1 := by unfold ph; rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
  rw [he,norm_mul,hn,mul_one,←Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem phLower (x : ℝ) (hx : |x| ≤ 1/2) : |x| / 2 ≤ ‖ph x - 1‖ := by
  let z := Complex.I * (x:ℂ)
  have he : ‖z‖ = |x| := by
    unfold z
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hp := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith)
  have hh := norm_sub_norm_le z (Complex.exp z - 1)
  rw [norm_sub_rev z (Complex.exp z - 1)] at hh
  change |x| / 2 ≤ ‖Complex.exp z - 1‖
  nlinarith [abs_nonneg x]

theorem jumpBounds (n : ℕ) (hn : 0 < n) :
    1 / ((n:ℝ)+1) ≤ jump n ∧ jump n ≤ 1 / (n:ℝ) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have h' := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hp.ne' hq.ne'] at h
  rw [Real.log_div hq.ne' hp.ne'] at h'
  unfold jump
  constructor
  · field_simp at h ⊢
    linarith
  · field_simp at h' ⊢
    linarith

theorem denLower (t : ℝ) (X n : ℕ) (hx : 0 < X) (hl : X ≤ n) (hu : n < 4*X)
    (ht : |t| ≤ (X:ℝ)/2) :
    |t| / (8*X) ≤ ‖den t n‖ := by
  have hp : (0 : ℝ) < X := by positivity
  have h1 : (X:ℝ) ≤ n := by exact_mod_cast hl
  have h2 : (n:ℝ) + 1 ≤ 4 * (X:ℝ) := by exact_mod_cast (show n+1 ≤ 4*X by omega)
  have h3 : (0:ℝ) < n := by linarith
  obtain ⟨hl,hu⟩ := jumpBounds n (by omega)
  have hj : 0 ≤ jump n := (by positivity : 0 ≤ 1 / ((n:ℝ)+1)).trans hl
  have he : |t * jump n| = |t| * jump n := by rw [abs_mul,abs_of_nonneg hj]
  have hsmall : |t * jump n| ≤ 1/2 := by
    rw [he]
    apply (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans
    rw [←mul_div_assoc]
    exact (div_le_iff₀ h3).mpr (by linarith)
  apply le_trans _ (phLower _ hsmall)
  rw [he]
  have hb := mul_le_mul_of_nonneg_left
    ((one_div_le_one_div_of_le (by positivity) h2).trans hl) (abs_nonneg t)
  calc
    _ = |t| * (1 / (4 * X)) / 2 := by ring
    _ ≤ _ := by linarith

theorem guardD (t : ℝ) (X n : ℕ) (hx : 0 < X) (hl : X ≤ n) (hu : n < 4*X)
    (ht : |t| ≤ (X:ℝ)/2) (ht0 : 0 < |t|) :
    den t n ≠ 0 ∧ ‖invD t n‖ ≤ 8*X/|t| := by
  have hh := denLower t X n hx hl hu ht
  have hp : (0:ℝ) < |t| / (8*X) := by positivity
  refine ⟨norm_pos_iff.mp (hp.trans_le hh),?_⟩
  unfold invD
  rw [norm_inv, ← inv_div]
  simpa only [one_div] using one_div_le_one_div_of_le hp hh

theorem invVariation (t : ℝ) (X : ℕ) (hx : 0 < X)
    (ht : |t| ≤ (X:ℝ)/2) (ht0 : 0 < |t|) :
    ∑ i ∈ range (3*X-1), ‖invD t (X+(i+1)) - invD t (X+i)‖ ≤ 64*X/|t| := by
  let L (i : ℕ) := jump (X+i)
  let C := (8*(X:ℝ)/|t|)^2 * |t|
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ range (3*X-1), C*(L i - L (i+1)) := by
      refine sum_le_sum ?_
      intro i hi
      have := mem_range.mp hi
      obtain ⟨ha,hb⟩ := guardD t X (X+i) hx (by omega) (by omega) ht ht0
      obtain ⟨hc,hd⟩ := guardD t X (X+(i+1)) hx (by omega) (by omega) ht ht0
      have hm : L (i+1) ≤ L i := by
        have h1 := (jumpBounds (X+i) (by omega)).1
        have h2 := (jumpBounds (X+(i+1)) (by omega)).2
        push_cast at h1 h2
        unfold L
        apply h2.trans
        rw [←add_assoc]
        exact h1
      have he : ‖den t (X+i) - den t (X+(i+1))‖ ≤ |t| * (L i - L (i+1)) := by
        unfold den
        rw [sub_sub_sub_cancel_right]
        apply (phLip _ _).trans
        rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm)]
      unfold invD
      rw [inv_sub_inv' hc ha,norm_mul,norm_mul]
      change ‖invD t (X+(i+1))‖ * _ * ‖invD t (X+i)‖ ≤ _
      apply (mul_le_mul (mul_le_mul hd he (norm_nonneg _) (by positivity)) hb
        (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg ht0.le (sub_nonneg.mpr hm)))).trans
      unfold C
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum,sum_range_sub']
      have hB : L 0 ≤ 1 / (X:ℝ) := (jumpBounds X hx).2
      have hA : 0 ≤ L (3*X-1) :=
        le_trans (by positivity) (jumpBounds (X+(3*X-1)) (by omega)).1
      apply (mul_le_mul_of_nonneg_left (show L 0 - L (3*X-1) ≤ 1/(X:ℝ) by linarith) hC).trans
      unfold C
      exact le_of_eq (by field_simp; ring)

theorem difference (t : ℝ) (n : ℕ) :
    unitPhase t (n+1) - unitPhase t n = den t n * unitPhase t n := by
  unfold unitPhase den ph jump
  rw [sub_mul,one_mul,←Complex.exp_add]
  push_cast
  congr 2
  ring

def plain (X : ℕ) (t : ℝ) := ∑ n ∈ W X, unitPhase t n

theorem plainBound (t : ℝ) (X : ℕ) (hx : 0 < X)
    (ht : |t| ≤ (X:ℝ)/2) (ht0 : 0 < |t|) :
    ‖plain X t‖ ≤ 144 * X / |t| := by
  let f (i : ℕ) := invD t (X+i)
  let a (i : ℕ) := unitPhase t (X+i)
  let g (i : ℕ) := a (i+1)-a i
  have hb (j : ℕ) : ‖∑ i ∈ range j, g i‖ ≤ 2 := by
    have hu (i : ℕ) : ‖a i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    unfold g
    rw [sum_range_sub]
    apply (norm_sub_le _ _).trans
    rw [hu,hu]
    norm_num
  have h : plain X t = ∑ i ∈ range (3*X), f i • g i := by
    unfold plain W
    rw [sum_Ico_eq_sum_range,show 4*X-X = 3*X by omega]
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    have hd := (guardD t X (X+i) hx (by omega) (by omega) ht ht0).1
    unfold f g a invD
    rw [smul_eq_mul,←add_assoc,difference,inv_mul_cancel_left₀ hd]
  rw [h,sum_range_by_parts]
  apply (norm_sub_le _ _).trans
  have h1 : ‖f (3*X-1) • ∑ i ∈ range (3*X), g i‖ ≤ 8*X/|t| * 2 := by
    rw [norm_smul]
    exact mul_le_mul (guardD t X _ hx (by omega) (by omega) ht ht0).2 (hb _) (norm_nonneg _)
      (by positivity)
  have h2 : ‖∑ i ∈ range (3*X-1), (f (i+1)-f i) • ∑ j ∈ range (i+1), g j‖ ≤
      64*X/|t| * 2 := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (invVariation t X hx ht ht0)
      (by norm_num : (0:ℝ) ≤ 2))
    rw [sum_mul]
    refine sum_le_sum ?_
    intro i _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  apply (add_le_add h1 h2).trans
  exact le_of_eq (by ring)

theorem compareCauchy (X : ℕ) (V t : ℝ) (hv : 0 < V) (ht : V ≤ |t|) :
    (144 * (X:ℝ) / |t|)^2 ≤ (2 * (144 * (X:ℝ))^2 / V^2) * (1 + (V⁻¹*t)^2)⁻¹ := by
  have hp := hv.trans_le ht
  have he : |t|^2 = t^2 := sq_abs t
  have hh : V^2 ≤ t^2 := by nlinarith
  have hm : 0 < 1+(V⁻¹*t)^2 := by positivity
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ hm).mpr
  rw [div_pow,he]
  have h0 : 0 < t^2 := by nlinarith
  field_simp
  apply (div_le_iff₀ h0).mpr
  nlinarith only [mul_nonneg (sq_nonneg (X:ℝ)) (sub_nonneg.mpr hh)]

theorem plainMass (X : ℕ) (V : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hx : 0 < X) (hv : 0 < V) (h : ∀ t ∈ s, V ≤ |t| ∧ |t| ≤ (X:ℝ)/2) :
    (∫ t in s, ‖plain X t‖^2) ≤ (2 * 144^2 * π / V) * (X:ℝ)^2 := by
  let f (t : ℝ) := (1+t^2)⁻¹
  let C := (2 * (144 * (X:ℝ))^2 / V^2)
  have hc : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun t => f (V⁻¹*t)) :=
    (integrable_comp_mul_left_iff f (by positivity : V⁻¹ ≠ 0)).mpr integrable_inv_one_add_sq
  rw [←integral_indicator hs]
  apply le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (Set.indicator_nonneg (s := s)
      (f := fun t => ‖plain X t‖^2) (fun _ _ => sq_nonneg _))) (hi.const_mul C) ?_)
  · rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,inv_inv,abs_of_pos hv]
    unfold C f
    rw [integral_univ_inv_one_add_sq]
    exact le_of_eq (by field_simp)
  · refine Filter.Eventually.of_forall ?_
    intro t
    dsimp only
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht]
      obtain ⟨hl,hu⟩ := h t ht
      exact (pow_le_pow_left₀ (norm_nonneg _) (plainBound t X hx hu (hv.trans_le hl)) 2).trans
        (compareCauchy X V t hv hl)
    · rw [Set.indicator_of_notMem ht]
      unfold f
      positivity

theorem plainBand (L : ℝ) (hl : 2 ≤ L) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (∫ t in band X L, ‖plain X t‖^2) ≤ δ * (X:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    vCutLarge ((2 * 144^2 * π)/δ) (by positivity)] with X hx hv
  have hp : 0 < vCut X := (by positivity : 0 < (2 * 144^2 * π)/δ).trans_le hv
  have hh (t : ℝ) (ht : t ∈ band X L) : vCut X ≤ |t| ∧ |t| ≤ (X:ℝ)/2 := by
    have hu := ht.1
    rw [neg_div] at hu
    exact ⟨le_of_not_gt (fun hl' => ht.2 (abs_le.mp hl'.le)),(abs_le.mpr hu).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hl)⟩
  apply (plainMass X _ _ (measurableSet_Icc.diff measurableSet_Icc) hx hp hh).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (div_le_iff₀ hp).mpr (by linarith [(div_le_iff₀ hd).mp hv])

def raw (ε : ℝ) (X : ℕ) (t : ℝ) :=
  ∑ n ∈ exceptionalPrime ε X, unitPhase t n

theorem rawSplit (ε : ℝ) (X : ℕ) (t : ℝ) :
    specDP ε X t = raw ε X t - (centerFreq ε X : ℂ) * plain X t := by
  have hh : (W X).filter (fun n => n ∈ exceptionalPrime ε X) = exceptionalPrime ε X := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  unfold raw plain
  rw [←hh,sum_filter,mul_sum,←sum_sub_distrib]
  unfold specDP DP coeff centered bit unitPhase
  refine sum_congr rfl ?_
  intro n _
  by_cases hn : n ∈ exceptionalPrime ε X <;> simp only [hn,if_pos,if_neg,not_false_eq_true,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_zero,sub_mul,one_mul,zero_mul]

theorem rawComparison (ε : ℝ) (X : ℕ) (hX : 0 < X) (t : ℝ) :
    sqDP ε X t ≤ 2 * ‖raw ε X t‖^2 + 2 * ‖plain X t‖^2 := by
  have hh : (exceptionalPrime ε X).card ≤ 3*X := by
    have hc : (exceptionalPrime ε X).card ≤ (W X).card := card_le_card (filter_subset _ _)
    unfold W at hc
    rw [Nat.card_Ico] at hc
    omega
  have h0 : 0 ≤ centerFreq ε X := by unfold centerFreq; positivity
  have h1 : centerFreq ε X ≤ 1 := by
    unfold centerFreq
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hh
  have hle : ‖specDP ε X t‖ ≤ ‖raw ε X t‖ + ‖plain X t‖ := by
    rw [rawSplit]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) h1)
  unfold sqDP
  apply (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
  nlinarith [sq_nonneg (‖raw ε X t‖ - ‖plain X t‖)]

theorem rawMultiples (ε : ℝ) (he : ε ≤ 1/4) (X : ℕ) (hX : 2 ≤ X) (t : ℝ) :
    raw ε X t =
      ∑ p ∈ ps ε X, ∑ n ∈ (W X).filter (fun n => p ∣ n), unitPhase t n := by
  let N := 4*X
  have hN : N ≤ 4*X := le_rfl
  classical
  let block (p : ℕ) := (Ico X N).filter (fun m => p ∣ m)
  have hd : (↑(ps ε X) : Set ℕ).PairwiseDisjoint block := by
    intro p hp q hq hne
    change Disjoint (block p) (block q)
    rw [Finset.disjoint_left]
    intro m hmp hmq
    obtain ⟨hm,hpm⟩ := mem_filter.mp hmp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    exact hne (single ε he X hX m p q (by omega) (by omega) hp hq hpm (mem_filter.mp hmq).2)
  have hunion : (ps ε X).biUnion block =
      (Ico X N).filter (fun m => m ∈ exceptionalPrime ε X) := by
    ext m
    constructor
    · intro hm
      obtain ⟨p,hp,hpm⟩ := mem_biUnion.mp hm
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      obtain ⟨hm,hdiv⟩ := mem_filter.mp hpm
      obtain ⟨hml,hmu⟩ := mem_Ico.mp hm
      exact mem_filter.mpr ⟨hm, mem_filter.mpr ⟨mem_Ico.mpr ⟨hml,by omega⟩,
        fun h => (not_lt_of_ge (h p (Nat.prime_of_mem_primesLE hl) hdiv)) hu⟩⟩
    · intro hm
      obtain ⟨hm,hb⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := mem_Ico.mp hm
      have hh := (mem_filter.mp hb).2
      by_contra h
      apply hh
      intro p hp hdiv
      by_contra! hgt
      apply h
      have hle := Nat.le_of_dvd (show 0 < m by omega) hdiv
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,hgt⟩,
        mem_filter.mpr ⟨hm,hdiv⟩⟩
  have hh : (Ico X N).filter (fun m => m ∈ exceptionalPrime ε X) = exceptionalPrime ε X := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [hh] at hunion
  unfold raw
  rw [←hunion,sum_biUnion hd]
  rfl

def cof (X p : ℕ) := Ioc ((X-1)/p) ((4*X-1)/p)

theorem cofMem (X p m : ℕ) (hX : 0 < X) (hp : 0 < p) :
    m ∈ cof X p ↔ p*m ∈ W X := by
  unfold cof W
  rw [mem_Ioc,mem_Ico,Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,mul_comm m]
  omega

theorem cofSplit (X p : ℕ) (hX : 0 < X) (hp : 0 < p) (t : ℝ) :
    (∑ n ∈ (W X).filter (fun n => p ∣ n), unitPhase t n) =
      unitPhase t p * ∑ m ∈ cof X p, unitPhase t m := by
  rw [mul_sum]
  symm
  apply sum_bij (fun m _ => p*m)
  · intro m hm
    exact mem_filter.mpr ⟨(cofMem X p m hX hp).mp hm,dvd_mul_right _ _⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro n hn
    obtain ⟨hw,m,rfl⟩ := mem_filter.mp hn
    exact ⟨m,(cofMem X p m hX hp).mpr hw,rfl⟩
  · intro m hm
    have hu : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
    unfold unitPhase
    rw [←Complex.exp_add,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    push_cast
    congr 1
    ring

def bilinearDP (ε : ℝ) (X : ℕ) (t : ℝ) :=
  ∑ p ∈ ps ε X, unitPhase t p * ∑ m ∈ cof X p, unitPhase t m

theorem factor (ε : ℝ) (he : ε ≤ 1/4) (X : ℕ) (hX : 2 ≤ X) (t : ℝ) :
    raw ε X t = bilinearDP ε X t := by
  rw [rawMultiples ε he X hX]
  refine sum_congr rfl ?_
  intro p hp
  exact cofSplit X p (by omega) (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos t

theorem bandCompare (ε : ℝ) (he : ε ≤ 1/4) (X : ℕ) (hX : 2 ≤ X) (L : ℝ) :
    (∫ t in band X L, sqDP ε X t) ≤ 2*(∫ t in band X L, ‖bilinearDP ε X t‖^2) +
      2*(∫ t in band X L, ‖plain X t‖^2) := by
  have hs : MeasurableSet (band X L) := measurableSet_Icc.diff measurableSet_Icc
  have ha : IntegrableOn (fun t => ‖bilinearDP ε X t‖^2) (band X L) := by
    have hc : Continuous (fun t => ‖bilinearDP ε X t‖^2) := by
      unfold bilinearDP unitPhase
      fun_prop
    exact hc.integrableOn_Icc.mono_set Set.sdiff_subset
  have hb : IntegrableOn (fun t => ‖plain X t‖^2) (band X L) := by
    have hc : Continuous (fun t => ‖plain X t‖^2) := by
      unfold plain unitPhase
      fun_prop
    exact hc.integrableOn_Icc.mono_set Set.sdiff_subset
  have hc : IntegrableOn (sqDP ε X) (band X L) := by
    have h : Continuous (fun t => ‖specDP ε X t‖^2) := by
      unfold specDP DP
      fun_prop
    exact h.integrableOn_Icc.mono_set Set.sdiff_subset
  rw [←integral_const_mul,←integral_const_mul,←integral_add (ha.const_mul 2) (hb.const_mul 2)]
  apply setIntegral_mono_on hc ((ha.const_mul 2).add (hb.const_mul 2)) hs
  intro t _
  dsimp only [Pi.add_apply]
  rw [←factor ε he X hX t]
  exact rawComparison ε X (by omega) t

def BilinearInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, 2 ≤ L ∧
    ∀ᶠ X : ℕ in atTop, (∫ t in band X L, ‖bilinearDP ε X t‖^2) ≤ δ * (X:ℝ)^2

theorem midFromBilinear (h : BilinearInput) : MidInput := by
  intro ε he he' δ hd
  obtain ⟨L,hl,hh⟩ := h ε he he' (δ/4) (by positivity)
  refine ⟨L,by linarith,?_⟩
  filter_upwards [hh,plainBand L hl (δ/4) (by positivity),eventually_ge_atTop (2:ℕ)]
    with X hb hp hx
  apply (bandCompare ε he' X hx L).trans
  linarith

theorem erdos_1201_of_bilinear (h : BilinearInput) :
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) :=
  erdos_1201_of_midInput (midFromBilinear h)
end GP1201
end

noncomputable section
namespace GP1201
open scoped Classical

def tiny (X M : ℕ) := (W X).filter (fun n =>
  ∃ m ∈ Icc 1 M, ∃ p : ℕ, p.Prime ∧ n = m*p)
def primeLimit (X m : ℕ) := ⌊4 * (X:ℝ) / m⌋₊

theorem tinyBound (X M : ℕ) :
    (tiny X M).card ≤ ∑ m ∈ Icc 1 M, (primeLimit X m).primeCounting := by
  let A (m : ℕ) := ((primeLimit X m).primesLE).image (fun p => m*p)
  have hs : tiny X M ⊆ (Icc 1 M).biUnion A := by
    intro n hn
    have hd : n ∈ W X ∧ ∃ m ∈ Icc 1 M, ∃ p : ℕ, p.Prime ∧ n = m*p := by
      simpa only [tiny,Finset.mem_filter] using hn
    obtain ⟨hw,m,hm,p,hp,rfl⟩ := hd
    have hu := (mem_Ico.mp hw).2
    have hl := (mem_Icc.mp hm).1
    have hmp : (0:ℝ) < m := by exact_mod_cast hl
    have he : p ≤ primeLimit X m := by
      apply Nat.le_floor
      apply (le_div_iff₀ hmp).mpr
      rw [mul_comm]
      exact_mod_cast hu.le
    exact mem_biUnion.mpr ⟨m,hm,mem_image.mpr
      ⟨p,Nat.mem_primesLE.mpr ⟨he,hp⟩,rfl⟩⟩
  apply (card_le_card hs).trans
  apply (card_biUnion_le).trans
  refine sum_le_sum ?_
  intro m _
  rw [←Nat.primesLE_card_eq_primeCounting]
  exact card_image_le

def chebC := 8 * (Real.log 4 + 1)
theorem chebPos : 0 < chebC := by
  unfold chebC
  have hh : 0 < Real.log 4 := Real.log_pos (by norm_num)
  positivity

theorem tinySingle : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m^2 ≤ X →
    ((primeLimit X m).primeCounting : ℝ) ≤
      (chebC * X / Real.log X) * (m:ℝ)⁻¹ := by
  obtain ⟨B,hB⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  obtain ⟨K,hK⟩ := exists_nat_gt (B^2)
  filter_upwards [eventually_ge_atTop (2+K)] with X hx
  intro m hm he
  let y := 4 * (X:ℝ) / m
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hq : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hy : 0 < y := by unfold y; positivity
  have hd : (m:ℝ)^2 ≤ X := by exact_mod_cast he
  have hz : (X:ℝ) ≤ y^2 := by
    unfold y
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) X)]
  have hle : B ≤ y := by
    have hk : (K:ℝ) ≤ X := by exact_mod_cast (show K ≤ X by omega)
    nlinarith
  have hl := Real.log_le_log (by linarith : 0 < (X:ℝ)) hz
  rw [Real.log_pow] at hl
  norm_num at hl
  have ha := Real.log_pos hq
  have hb : 0 < Real.log y := by linarith
  have hg : 0 < Real.log 4 := Real.log_pos (by norm_num)
  apply (hB y hle).trans
  calc
    _ ≤ (Real.log 4 + 1)*y / (Real.log X/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by unfold chebC y; ring

theorem tinyProportion : ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M^2 ≤ X →
    ((tiny X M).card : ℝ) ≤ (chebC * X / Real.log X) * (1 + Real.log M) := by
  filter_upwards [tinySingle,eventually_ge_atTop (2:ℕ)] with X hh hx
  intro M hm he
  apply (Nat.cast_le (α := ℝ)).mpr (tinyBound X M) |>.trans
  rw [Nat.cast_sum]
  have hc := chebPos
  have hp : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hb := harmonic_le_one_add_log M
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hb
  simp only [Rat.cast_inv,Rat.cast_natCast] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ chebC * X / Real.log X))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro m h
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  exact hh m hl ((Nat.pow_le_pow_left hu 2).trans he)

theorem tinyPower (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1/2) :
    ∀ᶠ X : ℕ in atTop, ((tiny X ⌊(X:ℝ)^α⌋₊).card : ℝ) ≤
      2 * chebC * α * X := by
  have hh := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (1/α))
  filter_upwards [hh,tinyProportion,eventually_ge_atTop (2:ℕ)] with X hh ht hx
  let M := ⌊(X:ℝ)^α⌋₊
  have hp : (1:ℝ) < X := by exact_mod_cast hx
  have hq : (0:ℝ) < X := by positivity
  have hb : 1 ≤ M := Nat.floor_pos.mpr (Real.one_le_rpow hp.le ha.le)
  have he : (M : ℝ) ≤ (X:ℝ)^α := Nat.floor_le (by positivity)
  have hm : M^2 ≤ X := by
    have hu : (M:ℝ)^2 ≤ X := by
      apply (pow_le_pow_left₀ (Nat.cast_nonneg _) he 2).trans
      rw [←Real.rpow_mul_natCast hq.le α 2]
      apply le_trans (Real.rpow_le_rpow_of_exponent_le hp.le (show α*(↑(2:ℕ):ℝ) ≤ 1 by
        norm_num; linarith))
      rw [Real.rpow_one]
    exact_mod_cast hu
  have hl := Real.log_le_log (show (0:ℝ) < M by exact_mod_cast hb) he
  rw [Real.log_rpow hq] at hl
  change 1 / α ≤ Real.log X at hh
  have hu : 1+Real.log M ≤ 2 * (α * Real.log X) := by
    linarith [(div_le_iff₀ ha).mp hh]
  have hc := chebPos
  have hg := Real.log_pos hp
  apply (ht M hb hm).trans
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ chebC * X / Real.log X)).trans
  exact le_of_eq (by field_simp)

def plainSet (E : Finset ℕ) (t : ℝ) := ∑ n ∈ E, unitPhase t n
def thinC := 64 * Real.exp 1 * Real.sqrt π * chebC

theorem tinyMVT (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ tiny X ⌊(X:ℝ)^α⌋₊ →
    ∀ L : ℝ, 2 ≤ L → (∫ t in band X L, ‖plainSet E t‖^2) ≤ thinC * α * (X:ℝ)^2 := by
  filter_upwards [tinyPower α ha ha',eventually_ge_atTop (1:ℕ)] with X hh hx
  intro E he L hl
  have hw : E ⊆ W X := by
    intro n hn
    have h := he hn
    simp only [tiny,Finset.mem_filter] at h
    exact h.1
  have hc : (E.card : ℝ) ≤ 2 * chebC * α * X :=
    (Nat.cast_le.mpr (card_le_card he)).trans hh
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  have hs : ∀ n ∈ E, 0 < n ∧ (n:ℝ) ≤ 4 * (X:ℝ) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hw hn)
    exact ⟨by omega,by exact_mod_cast hu.le⟩
  have hd := dp_interval E (fun _ => 1) (4*X) (4*X) (by positivity) (by linarith) hs
  have heq : ∀ t : ℝ, DP E (fun _ => 1) t = plainSet E t := by
    intro t; unfold DP plainSet unitPhase; simp only [one_mul]
  simp_rw [heq,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hd
  have hh : Continuous (fun t => ‖plainSet E t‖^2) := by unfold plainSet unitPhase; fun_prop
  have hu : (X:ℝ)/L ≤ 4*X := by
    apply (div_le_iff₀ (by linarith : 0 < L)).mpr
    nlinarith
  have hb : band X L ⊆ Set.Icc (-(4*(X:ℝ))) (4*X) := by
    intro t ht
    have hh := ht.1
    rw [neg_div] at hh
    exact ⟨(neg_le_neg hu).trans hh.1, hh.2.trans hu⟩
  apply (setIntegral_mono_set hh.integrableOn_Icc
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (show ∀ x, x ∈ band X L → _ from fun _ h => hb h))).trans
  apply hd.trans
  apply (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ 8 * Real.exp 1 * Real.sqrt π * (4*X))).trans
  unfold thinC
  exact le_of_eq (by ring)

theorem decompositionMVT (E B : Finset ℕ) (X : ℕ) (L : ℝ) :
    (∫ t in band X L, ‖plainSet E t‖^2) ≤
      2*(∫ t in band X L, ‖plainSet (E \ B) t‖^2) +
      2*(∫ t in band X L, ‖plainSet (E ∩ B) t‖^2) := by
  have hh (S : Finset ℕ) : IntegrableOn (fun t => ‖plainSet S t‖^2) (band X L) := by
    have hc : Continuous (fun t => ‖plainSet S t‖^2) := by
      unfold plainSet unitPhase
      fun_prop
    exact hc.integrableOn_Icc.mono_set Set.sdiff_subset
  have hs : MeasurableSet (band X L) := measurableSet_Icc.diff measurableSet_Icc
  have ha := (hh (E \ B)).const_mul (2:ℝ)
  have hb := (hh (E ∩ B)).const_mul (2:ℝ)
  rw [←integral_const_mul,←integral_const_mul,←integral_add ha hb]
  apply setIntegral_mono_on (hh E) (ha.add hb) hs
  intro t _
  dsimp only [Pi.add_apply]
  have he : plainSet (E \ B) t + plainSet (E ∩ B) t = plainSet E t := by
    unfold plainSet
    rw [←sum_union (Finset.disjoint_sdiff_inter E B), Finset.sdiff_union_inter]
  rw [←he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith [sq_nonneg (‖plainSet (E \ B) t‖ - ‖plainSet (E ∩ B) t‖)]

def TrimInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ δ : ℝ, 0 < δ → ∀ α : ℝ, 0 < α → α < ε →
    ∃ L : ℝ, 2 ≤ L ∧ ∀ᶠ X : ℕ in atTop,
      (∫ t in band X L, ‖plainSet (exceptionalPrime ε X \ tiny X ⌊(X:ℝ)^α⌋₊) t‖^2) ≤ δ * (X:ℝ)^2

theorem bilinearFromTrim (h : TrimInput) : BilinearInput := by
  intro ε he he' δ hd
  have hc : 0 < thinC := by
    unfold thinC
    have := chebPos
    positivity
  let α := min (ε/2) ((δ/4)/thinC)
  have ha : 0 < α := lt_min (by positivity) (by positivity)
  have hb : α < ε := (min_le_left _ _).trans_lt (by linarith)
  have hh : thinC*α ≤ δ/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)
  obtain ⟨L,hl,hI⟩ := h ε he he' (δ/4) (by positivity) α ha hb
  refine ⟨L,hl,?_⟩
  filter_upwards [hI,tinyMVT α ha (by linarith),eventually_ge_atTop (2:ℕ)] with X hI hM hx
  let E := exceptionalPrime ε X
  let B := tiny X ⌊(X:ℝ)^α⌋₊
  have ht := (hM (E ∩ B) inter_subset_right L hl).trans
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  have hs : ∀ t : ℝ, bilinearDP ε X t = plainSet E t := fun t => (factor ε he' X hx t).symm
  simp_rw [hs]
  apply (decompositionMVT E B X L).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))).trans
  exact le_of_eq (by ring)

theorem erdos_1201_of_trim (h : TrimInput) :
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) :=
  erdos_1201_of_bilinear (bilinearFromTrim h)
end GP1201
end

noncomputable section
namespace GP1201
theorem invVariationSub (t : ℝ) (X N : ℕ) (hx : 0 < X) (hn : N ≤ 4*X)
    (ht : |t| ≤ (X:ℝ)/2) (ht0 : 0 < |t|) :
    ∑ i ∈ range (N-X-1), ‖invD t (X+(i+1)) - invD t (X+i)‖ ≤ 64*X/|t| := by
  let L (i : ℕ) := jump (X+i)
  let C := (8*(X:ℝ)/|t|)^2 * |t|
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ range (N-X-1), C*(L i - L (i+1)) := by
      refine sum_le_sum ?_
      intro i hi
      have := mem_range.mp hi
      obtain ⟨ha,hb⟩ := guardD t X (X+i) hx (by omega) (by omega) ht ht0
      obtain ⟨hc,hd⟩ := guardD t X (X+(i+1)) hx (by omega) (by omega) ht ht0
      have hm : L (i+1) ≤ L i := by
        have h1 := (jumpBounds (X+i) (by omega)).1
        have h2 := (jumpBounds (X+(i+1)) (by omega)).2
        push_cast at h1 h2
        unfold L
        apply h2.trans
        rw [←add_assoc]
        exact h1
      have he : ‖den t (X+i) - den t (X+(i+1))‖ ≤ |t| * (L i - L (i+1)) := by
        unfold den
        rw [sub_sub_sub_cancel_right]
        apply (phLip _ _).trans
        rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm)]
      unfold invD
      rw [inv_sub_inv' hc ha,norm_mul,norm_mul]
      change ‖invD t (X+(i+1))‖ * _ * ‖invD t (X+i)‖ ≤ _
      apply (mul_le_mul (mul_le_mul hd he (norm_nonneg _) (by positivity)) hb
        (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg ht0.le (sub_nonneg.mpr hm)))).trans
      unfold C
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum,sum_range_sub']
      have hB : L 0 ≤ 1 / (X:ℝ) := (jumpBounds X hx).2
      have hA : 0 ≤ L (N-X-1) :=
        le_trans (by positivity) (jumpBounds (X+(N-X-1)) (by omega)).1
      apply (mul_le_mul_of_nonneg_left (show L 0 - L (N-X-1) ≤ 1/(X:ℝ) by linarith) hC).trans
      unfold C
      exact le_of_eq (by field_simp; ring)

theorem plainBoundSub (t : ℝ) (X N : ℕ) (hx : 0 < X) (hn : N ≤ 4*X)
    (ht : |t| ≤ (X:ℝ)/2) (ht0 : 0 < |t|) :
    ‖(∑ m ∈ Ico X N, unitPhase t m)‖ ≤ 144 * X / |t| := by
  let f (i : ℕ) := invD t (X+i)
  let a (i : ℕ) := unitPhase t (X+i)
  let g (i : ℕ) := a (i+1)-a i
  have hb (j : ℕ) : ‖∑ i ∈ range j, g i‖ ≤ 2 := by
    have hu (i : ℕ) : ‖a i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    unfold g
    rw [sum_range_sub]
    apply (norm_sub_le _ _).trans
    rw [hu,hu]
    norm_num
  have h : (∑ m ∈ Ico X N, unitPhase t m) = ∑ i ∈ range (N-X), f i • g i := by
    rw [sum_Ico_eq_sum_range]
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    have hd := (guardD t X (X+i) hx (by omega) (by omega) ht ht0).1
    unfold f g a invD
    rw [smul_eq_mul,←add_assoc,difference,inv_mul_cancel_left₀ hd]
  rw [h,sum_range_by_parts]
  apply (norm_sub_le _ _).trans
  have h1 : ‖f (N-X-1) • ∑ i ∈ range (N-X), g i‖ ≤ 8*X/|t| * 2 := by
    rw [norm_smul]
    exact mul_le_mul (guardD t X _ hx (by omega) (by omega) ht ht0).2 (hb _) (norm_nonneg _)
      (by positivity)
  have h2 : ‖∑ i ∈ range (N-X-1), (f (i+1)-f i) • ∑ j ∈ range (i+1), g j‖ ≤
      64*X/|t| * 2 := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (invVariationSub t X N hx hn ht ht0)
      (by norm_num : (0:ℝ) ≤ 2))
    rw [sum_mul]
    refine sum_le_sum ?_
    intro i _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  apply (add_le_add h1 h2).trans
  exact le_of_eq (by ring)

theorem cofactorSmallFreq (X p M : ℕ) (hp : 0 < p) (hX : 0 < X)
    (t : ℝ) (ht : |t| ≤ (M:ℝ)/2) (ht0 : 0 < |t|) :
    ‖∑ m ∈ Ioc (max M ((X-1)/p)) ((4*X-1)/p), unitPhase t m‖ ≤
      576 * ((X:ℝ)/p) / |t| := by
  let L := max M ((X-1)/p)+1
  let N := (4*X-1)/p+1
  have he : Ioc (max M ((X-1)/p)) ((4*X-1)/p) = Ico L N := by
    ext x; simp only [mem_Ioc,mem_Ico]; unfold L N; omega
  rw [he]
  by_cases h : L < N
  · have hl : 0 < L := by unfold L; omega
    have ha : (X-1)/p < L := by unfold L; omega
    have hb := (Nat.div_lt_iff_lt_mul hp).mp ha
    have hn : N ≤ 4*L := by
      have hh : (4*X-1)/p < 4*L := by
        apply (Nat.div_lt_iff_lt_mul hp).mpr
        rw [mul_assoc]
        omega
      unfold N; omega
    have hc : L*p ≤ 4*X-1 := (Nat.le_div_iff_mul_le hp).mp (by unfold N at h; omega)
    have hd : (L:ℝ) ≤ 4*((X:ℝ)/p) := by
      rw [←mul_div_assoc]
      exact (le_div_iff₀ (by positivity)).mpr
        (by exact_mod_cast (show L*p ≤ 4*X by omega))
    have hg : (M:ℝ) ≤ L := by exact_mod_cast (show M ≤ L by unfold L; omega)
    apply (plainBoundSub t L N hl hn (by linarith) ht0).trans
    exact div_le_div_of_nonneg_right (by linarith) ht0.le
  · rw [Ico_eq_empty_of_le (le_of_not_gt h),sum_empty,norm_zero]
    positivity

theorem massUpper (ε : ℝ) (he : ε ≤ 1/4) (X : ℕ) (hX : 2 ≤ X) :
    mass ε X ≤ 3 := by
  have hh := (abs_le.mp (massError ε he X (4*X) hX (by omega) le_rfl)).1
  have hc : (∑ m ∈ Ico X (4*X), bit (exceptionalPrime ε X) m) ≤ 3*(X:ℝ) := by
    unfold bit
    rw [sum_boole]
    have hb := Finset.card_filter_le (Ico X (4*X)) (fun n => n ∈ exceptionalPrime ε X)
    rw [Nat.card_Ico] at hb
    exact_mod_cast (show ((Ico X (4*X)).filter (fun n => n ∈ exceptionalPrime ε X)).card ≤ 3*X by omega)
  have hp : ((4*X).primeCounting:ℝ) ≤ 4*(X:ℝ) := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    have hi : (4*X).primesLE ⊆ Ioc 0 (4*X) := by
      intro p hp
      obtain ⟨hl,hu⟩ := Nat.mem_primesLE.mp hp
      exact mem_Ioc.mpr ⟨hu.pos,hl⟩
    have hc := Finset.card_le_card hi
    rw [Nat.card_Ioc,Nat.sub_zero] at hc
    exact_mod_cast hc
  push_cast at hh
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  apply (mul_le_mul_iff_right₀ hx).mp
  linarith

def clipped (ε : ℝ) (X M : ℕ) (t : ℝ) :=
  ∑ p ∈ ps ε X, unitPhase t p * ∑ m ∈ Ioc (max M ((X-1)/p)) ((4*X-1)/p), unitPhase t m

theorem clippedBound (ε : ℝ) (he : ε ≤ 1/4) (X M : ℕ) (hX : 2 ≤ X) (t : ℝ)
    (ht : |t| ≤ (M:ℝ)/2) (ht0 : 0 < |t|) :
    ‖clipped ε X M t‖ ≤ 1728 * X / |t| := by
  unfold clipped
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ ps ε X, (576 * (X:ℝ) / |t|) * (p:ℝ)⁻¹ := by
      refine sum_le_sum ?_
      intro p hp
      have hh : ‖unitPhase t p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul,hh,one_mul]
      apply (cofactorSmallFreq X p M (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
        (by omega) t ht ht0).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]
      apply (mul_le_mul_of_nonneg_left (massUpper ε he X hX)
        (by positivity : 0 ≤ 576 * (X:ℝ) / |t|)).trans
      exact le_of_eq (by ring)

theorem mapRaw (ε : ℝ) (he : ε ≤ 1/4) (X : ℕ) (hX : 2 ≤ X) (f : ℕ → ℂ) :
    (∑ n ∈ exceptionalPrime ε X, f n) =
      ∑ p ∈ ps ε X, ∑ n ∈ (W X).filter (fun n => p ∣ n), f n := by
  let N := 4*X
  have hN : N ≤ 4*X := le_rfl
  classical
  let block (p : ℕ) := (Ico X N).filter (fun m => p ∣ m)
  have hd : (↑(ps ε X) : Set ℕ).PairwiseDisjoint block := by
    intro p hp q hq hne
    change Disjoint (block p) (block q)
    rw [Finset.disjoint_left]
    intro m hmp hmq
    obtain ⟨hm,hpm⟩ := mem_filter.mp hmp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    exact hne (single ε he X hX m p q (by omega) (by omega) hp hq hpm (mem_filter.mp hmq).2)
  have hunion : (ps ε X).biUnion block =
      (Ico X N).filter (fun m => m ∈ exceptionalPrime ε X) := by
    ext m
    constructor
    · intro hm
      obtain ⟨p,hp,hpm⟩ := mem_biUnion.mp hm
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      obtain ⟨hm,hdiv⟩ := mem_filter.mp hpm
      obtain ⟨hml,hmu⟩ := mem_Ico.mp hm
      exact mem_filter.mpr ⟨hm, mem_filter.mpr ⟨mem_Ico.mpr ⟨hml,by omega⟩,
        fun h => (not_lt_of_ge (h p (Nat.prime_of_mem_primesLE hl) hdiv)) hu⟩⟩
    · intro hm
      obtain ⟨hm,hb⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := mem_Ico.mp hm
      have hh := (mem_filter.mp hb).2
      by_contra h
      apply hh
      intro p hp hdiv
      by_contra! hgt
      apply h
      have hle := Nat.le_of_dvd (show 0 < m by omega) hdiv
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,hgt⟩,
        mem_filter.mpr ⟨hm,hdiv⟩⟩
  have hh : (Ico X N).filter (fun m => m ∈ exceptionalPrime ε X) = exceptionalPrime ε X := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [hh] at hunion
  rw [←hunion,sum_biUnion hd]
  rfl


theorem trimFactor (ε : ℝ) (he : ε ≤ 1/4) (X M : ℕ) (hX : 2 ≤ X)
    (hM : (M : ℝ) ≤ cutoff ε X) (t : ℝ) :
    plainSet (exceptionalPrime ε X \ tiny X M) t = clipped ε X M t := by
  let f (n : ℕ) := if n ∉ tiny X M then unitPhase t n else 0
  have hh : plainSet (exceptionalPrime ε X \ tiny X M) t =
      ∑ n ∈ exceptionalPrime ε X, f n := by
    unfold f plainSet
    rw [←sum_filter,filter_notMem_eq_sdiff]
  rw [hh,mapRaw ε he X hX]
  refine sum_congr rfl ?_
  intro p hp
  have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hpm : M < p := by exact_mod_cast hM.trans_lt (mem_filter.mp hp).2
  have hex : ∀ m ∈ cof X p, p*m ∉ tiny X M ↔ M < m := by
    intro m hm
    have hu : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
    have hw := (cofMem X p m (by omega) hpp.pos).mp hm
    constructor
    · intro h
      by_contra! hle
      apply h
      simp only [tiny,Finset.mem_filter]
      exact ⟨hw,m,mem_Icc.mpr ⟨hu,hle⟩,p,hpp,mul_comm _ _⟩
    · intro h hbad
      simp only [tiny,Finset.mem_filter] at hbad
      obtain ⟨_,r,hr,q,hq,heq⟩ := hbad
      obtain ⟨hl,hh⟩ := mem_Icc.mp hr
      have hd : p ∣ r*q := heq ▸ dvd_mul_right p m
      rcases hpp.dvd_mul.mp hd with hd|hd
      · have := Nat.le_of_dvd (show 0 < r by omega) hd
        omega
      · have heq' : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq).mp hd
        subst q
        rw [mul_comm r p] at heq
        have := Nat.eq_of_mul_eq_mul_left hpp.pos heq
        omega
  have heq : (∑ n ∈ (W X).filter (fun n => p ∣ n), f n) = ∑ m ∈ cof X p, f (p*m) := by
    symm
    apply sum_bij (fun m _ => p*m)
    · intro m hm
      exact mem_filter.mpr ⟨(cofMem X p m (by omega) hpp.pos).mp hm,dvd_mul_right _ _⟩
    · intro m _ n _ he
      exact Nat.eq_of_mul_eq_mul_left hpp.pos he
    · intro n hn
      obtain ⟨hw,m,rfl⟩ := mem_filter.mp hn
      exact ⟨m,(cofMem X p m (by omega) hpp.pos).mpr hw,rfl⟩
    · intros; rfl
  have hfilter : Ioc (max M ((X-1)/p)) ((4*X-1)/p) = (cof X p).filter (fun m => M < m) := by
    ext m; simp only [cof,mem_Ioc,mem_filter]; omega
  rw [heq,hfilter,mul_sum,sum_filter]
  refine sum_congr rfl ?_
  intro m hm
  have hu : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
  unfold f
  simp only [hex m hm]
  split
  · have := hpp.pos
    unfold unitPhase
    rw [←Complex.exp_add,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    push_cast
    congr 1
    ring
  · rfl

theorem compareCauchyClip (X : ℕ) (V t : ℝ) (hv : 0 < V) (ht : V ≤ |t|) :
    (1728 * (X:ℝ) / |t|)^2 ≤ (2 * (1728 * (X:ℝ))^2 / V^2) * (1 + (V⁻¹*t)^2)⁻¹ := by
  have hp := hv.trans_le ht
  have he : |t|^2 = t^2 := sq_abs t
  have hh : V^2 ≤ t^2 := by nlinarith
  have hm : 0 < 1+(V⁻¹*t)^2 := by positivity
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ hm).mpr
  rw [div_pow,he]
  have h0 : 0 < t^2 := by nlinarith
  field_simp
  apply (div_le_iff₀ h0).mpr
  nlinarith only [mul_nonneg (sq_nonneg (X:ℝ)) (sub_nonneg.mpr hh)]

theorem clipMass (ε : ℝ) (he : ε ≤ 1/4) (X M : ℕ) (V : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hx : 2 ≤ X) (hv : 0 < V) (h : ∀ t ∈ s, V ≤ |t| ∧ |t| ≤ (M:ℝ)/2) :
    (∫ t in s, ‖clipped ε X M t‖^2) ≤ (2 * 1728^2 * π / V) * (X:ℝ)^2 := by
  let f (t : ℝ) := (1+t^2)⁻¹
  let C := (2 * (1728 * (X:ℝ))^2 / V^2)
  have hc : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun t => f (V⁻¹*t)) :=
    (integrable_comp_mul_left_iff f (by positivity : V⁻¹ ≠ 0)).mpr integrable_inv_one_add_sq
  rw [←integral_indicator hs]
  apply le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (Set.indicator_nonneg (s := s)
      (f := fun t => ‖clipped ε X M t‖^2) (fun _ _ => sq_nonneg _))) (hi.const_mul C) ?_)
  · rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,inv_inv,abs_of_pos hv]
    unfold C f
    rw [integral_univ_inv_one_add_sq]
    exact le_of_eq (by field_simp)
  · refine Filter.Eventually.of_forall ?_
    intro t
    dsimp only
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht]
      obtain ⟨hl,hu⟩ := h t ht
      exact (pow_le_pow_left₀ (norm_nonneg _) (clippedBound ε he X M hx t hu (hv.trans_le hl)) 2).trans
        (compareCauchyClip X V t hv hl)
    · rw [Set.indicator_of_notMem ht]
      unfold f
      positivity

end GP1201
end

noncomputable section
namespace GP1201

def upperBand (X M : ℕ) (L : ℝ) :=
  band X L \ Set.Icc (-(M:ℝ)/2) ((M:ℝ)/2)
def HighInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ δ : ℝ, 0 < δ → ∀ α : ℝ, 0 < α → α < ε →
    ∃ L : ℝ, 2 ≤ L ∧ ∀ᶠ X : ℕ in atTop,
      (∫ t in upperBand X ⌊(X:ℝ)^α⌋₊ L, ‖clipped ε X ⌊(X:ℝ)^α⌋₊ t‖^2) ≤ δ * (X:ℝ)^2

theorem trimFromHigh (h : HighInput) : TrimInput := by
  intro ε he he' δ hd α ha ha'
  obtain ⟨L,hl,hI⟩ := h ε he he' (δ/2) (by positivity) α ha ha'
  refine ⟨L,hl,?_⟩
  filter_upwards [hI, vCutLarge ((2 * 1728^2 * π)/(δ/2)) (by positivity),
    eventually_ge_atTop (2:ℕ)] with X hI hv hx
  let M := ⌊(X:ℝ)^α⌋₊
  have hp : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hc : (M : ℝ) ≤ cutoff ε X := by
    apply (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^α)).trans
    apply (Real.rpow_le_rpow_of_exponent_le hp (by linarith : α ≤ 1-ε)).trans
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hpos : 0 < vCut X := (by positivity : 0 < (2 * 1728^2 * π)/(δ/2)).trans_le hv
  let A := band X L ∩ Set.Icc (-(M:ℝ)/2) ((M:ℝ)/2)
  let B := upperBand X M L
  let f (t : ℝ) := ‖clipped ε X M t‖^2
  have hm : MeasurableSet (band X L) := measurableSet_Icc.diff measurableSet_Icc
  have hA : MeasurableSet A := hm.inter measurableSet_Icc
  have hB : MeasurableSet B := hm.diff measurableSet_Icc
  have hU : A ∪ B = band X L := by
    unfold A B upperBand
    exact Set.inter_union_sdiff _ _
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun t ht hb => hb.2 ht.2
  have hf : Continuous f := by
    change Continuous (fun t => ‖clipped ε X M t‖^2)
    unfold clipped unitPhase
    fun_prop
  have hi : IntegrableOn f (band X L) := hf.integrableOn_Icc.mono_set Set.sdiff_subset
  have hL : (∫ t in A, f t) ≤ δ/2 * (X:ℝ)^2 := by
    apply (clipMass ε he' X M _ A hA hx hpos ?_).trans
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (div_le_iff₀ hpos).mpr (by linarith [(div_le_iff₀ (by positivity : 0 < δ/2)).mp hv])
    · intro t ht
      have hh := ht.2
      rw [neg_div] at hh
      exact ⟨le_of_not_gt (fun hl' => ht.1.2 (abs_le.mp hl'.le)),abs_le.mpr hh⟩
  have heq : ∀ t, plainSet (exceptionalPrime ε X \ tiny X M) t = clipped ε X M t :=
    trimFactor ε he' X M hx hc
  change (∫ t in band X L, ‖plainSet (exceptionalPrime ε X \ tiny X M) t‖^2) ≤ _
  simp_rw [heq]
  change (∫ t in band X L, f t) ≤ _
  rw [← hU,setIntegral_union hdis hB (hi.mono_set Set.inter_subset_left)
    (hi.mono_set Set.sdiff_subset)]
  exact (add_le_add hL hI).trans (by exact le_of_eq (by ring))

theorem erdos_1201_of_high (h : HighInput) :
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) :=
  erdos_1201_of_trim (trimFromHigh h)
end GP1201
end

noncomputable section
namespace GP1201
open scoped BigOperators Real
open Filter

def wheel (S : Finset ℕ) := ∏ q ∈ S, q
theorem wheelPos {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) : 0 < wheel S := by
  exact Finset.prod_pos fun q hq => (hS q hq).pos

theorem wheelCoprime {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (n : ℕ) :
    (wheel S).Coprime n ↔ ∀ q ∈ S, ¬ q ∣ n := by
  rw [wheel,Nat.coprime_prod_left_iff]
  exact forall_congr' fun q => forall_congr' fun hq => (hS q hq).coprime_iff_not_dvd

theorem wheelFactors {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) :
    (wheel S).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    by_contra hn
    have hc : (wheel S).Coprime q := (wheelCoprime hS q).2 fun p hp' h =>
      hn ((Nat.prime_dvd_prime_iff_eq (hS p hp') hp).mp h ▸ hp')
    exact (hp.coprime_iff_not_dvd.mp hc.symm) hd
  · intro hq
    exact ⟨hS q hq, dvd_prod_of_mem _ hq, (wheelPos hS).ne'⟩

theorem wheelTotient {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) :
    ((wheel S).totient : ℝ) / wheel S = ∏ q ∈ S, (1 - (q:ℝ)⁻¹) := by
  apply (div_eq_iff (by exact_mod_cast (wheelPos hS).ne')).2
  rw [mul_comm]
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (wheel S))
  simpa only [Rat.cast_natCast, Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,
    wheelFactors hS] using h

theorem primesTailUnbounded (A : ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q ∧ A ≤ q) ∧ B < ∑ q ∈ S, (1:ℝ) / q := by
  classical
  let f : ℕ → ℝ := {p : ℕ | p.Prime}.indicator (fun q => (1:ℝ)/q)
  have hfn : ∀ q, 0 ≤ f q := by intro q; exact Set.indicator_nonneg (fun _ _ => by positivity) _
  let C := ∑ q ∈ range A, f q
  have ht : ∃ T : Finset ℕ, B + C < T.sum f := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le hfn h)
  obtain ⟨T,ht⟩ := ht
  let S := T.filter (fun q => q.Prime ∧ A ≤ q)
  refine ⟨S,fun q hq => (mem_filter.mp hq).2,?_⟩
  have hl : ∑ q ∈ T.filter (fun q => q < A), f q ≤ C := by
    apply sum_le_sum_of_subset_of_nonneg
      (fun q hq => mem_range.mpr (mem_filter.mp hq).2) (fun q _ _ => hfn q)
  have huv : (∑ q ∈ S, (1:ℝ)/q) + (∑ q ∈ T.filter (fun q => q < A), f q) = T.sum f := by
    simp only [S,sum_filter, f, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    by_cases h : q.Prime <;> by_cases h' : q < A <;>
      simp [h,h',show A ≤ q ↔ ¬ q < A by omega]
  linarith

theorem chooseWheel (A : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q ∧ A ≤ q) ∧
      ((wheel S).totient : ℝ) / wheel S < u := by
  obtain ⟨S,hS,hB⟩ := primesTailUnbounded A (-Real.log u)
  have hP : ∀ q ∈ S, Nat.Prime q := fun q hq => (hS q hq).1
  refine ⟨S,hS,?_⟩
  rw [wheelTotient hP]
  calc
    _ ≤ ∏ q ∈ S, Real.exp (-(1:ℝ)/q) := by
      apply Finset.prod_le_prod
      · intro q hq
        have h : (1:ℝ) ≤ q := by exact_mod_cast (hP q hq).pos
        rw [sub_nonneg,inv_le_one₀ (by linarith : 0 < (q:ℝ))]
        exact h
      · intro q hq
        simpa [sub_eq_add_neg, neg_div, one_div, add_comm] using Real.add_one_le_exp (-(1:ℝ)/q)
    _ = Real.exp (-(∑ q ∈ S, (1:ℝ)/q)) := by rw [←sum_neg_distrib,Real.exp_sum]; simp only [neg_div]
    _ < u := by
      rw [← Real.exp_log hu]
      exact Real.exp_lt_exp.mpr (by linarith)

theorem roughCount (E : Finset ℕ) (R D : ℕ)
    (hD : 0 < D) (hE : E ⊆ range R) :
    ((E.filter (D.Coprime ·)).card : ℝ) ≤ (R+(D:ℝ))*((D.totient:ℝ)/D) := by
  have hC : (E.filter (D.Coprime ·)).card ≤ ((R / D)+1)*D.totient := by
    rw [Nat.totient_eq_card_coprime, ← card_range (R / D + 1), ← card_product]
    refine card_le_card_of_injOn (fun n => (n/D,n%D)) ?_ ?_
    · intro n hn
      obtain ⟨he,hco⟩ := mem_filter.mp (mem_coe.mp hn)
      have hn' := mem_range.mp (hE he)
      have hmod : D.Coprime (n%D) := by
        rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm D (n%D),←Nat.gcd_rec D n]
        exact hco
      exact mem_coe.mpr (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn'.le)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hD),hmod⟩⟩)
    · intro m hm n hn h
      have h' := Prod.mk.inj h
      calc m = D * (m / D) + m % D := (Nat.div_add_mod _ _).symm
           _ = D * (n / D) + n % D := by rw [h'.1,h'.2]
           _ = n := Nat.div_add_mod _ _
  have h0 : (0:ℝ)<D := by exact_mod_cast hD
  calc
    _ ≤ ((R/D:ℕ)+1 : ℝ) * D.totient := by exact_mod_cast hC
    _ ≤ ((R:ℝ)/D + 1) * D.totient :=
      mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_div_le : ((R / D : ℕ) : ℝ) ≤ (R:ℝ) / D) 1) (by positivity)
    _ = (R + (D:ℝ)) * ((D.totient:ℝ)/D) := by field_simp



open Set in
theorem primeSquareTail (u : ℝ) (hu : 0 < u) :
    ∃ A : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, A ≤ q) →
      (∑ q ∈ S, (1:ℝ)/(q:ℝ)^2) < u := by
  let f (q : ℕ) := (1:ℝ)/(q:ℝ)^2
  have hsum : Summable f := by
    convert Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1) using 1
    ext q
    simp [f,Real.rpow_neg (Nat.cast_nonneg q),one_div]
  obtain ⟨A,hA⟩ := hsum.nat_tsum_vanishing (Iio_mem_nhds hu : Iio u ∈ nhds 0)
  refine ⟨A,?_⟩
  intro S hS
  have hh := hA (↑S : Set ℕ) (fun q hq => hS q (mem_coe.mp hq))
  change (∑' (n : ↥S), f n) ∈ Iio u at hh
  rwa [Finset.tsum_subtype,Set.mem_Iio] at hh

theorem squareCount (E : Finset ℕ) (R q : ℕ) (hE : E ⊆ Finset.Ico 1 R) :
    ((E.filter (q^2 ∣ ·)).card : ℝ) ≤ (R:ℝ)/(q:ℝ)^2 := by
  have hh : (E.filter (q^2 ∣ ·)).card ≤ R / q^2 := by
    have hc : (Finset.Icc 1 (R/q^2)).card = R/q^2 := by simp
    rw [← hc]
    refine card_le_card_of_injOn (fun n => n / q^2) ?_ ?_
    · intro n hn
      obtain ⟨hn,hdiv⟩ := mem_filter.mp (mem_coe.mp hn)
      have hn' := mem_Ico.mp (hE hn)
      have he := Nat.div_mul_cancel hdiv
      have hpos : 1 ≤ n/q^2 := by
        apply Nat.one_le_iff_ne_zero.mpr
        intro hz
        rw [hz,zero_mul] at he
        omega
      exact mem_coe.mpr (mem_Icc.mpr ⟨hpos,Nat.div_le_div_right hn'.2.le⟩)
    · intro a ha b hb hab
      have hda := Nat.div_mul_cancel (mem_filter.mp (mem_coe.mp ha)).2
      have hdb := Nat.div_mul_cancel (mem_filter.mp (mem_coe.mp hb)).2
      exact hda.symm.trans ((congrArg (· * q^2) hab).trans hdb)
  exact (Nat.cast_le.mpr hh).trans (by simpa only [Nat.cast_pow] using
    (Nat.cast_div_le : ((R / q^2 : ℕ):ℝ) ≤ (R:ℝ) / ((q^2:ℕ):ℝ)))

def roughOrSquare (S E : Finset ℕ) :=
  E.filter (fun n => (wheel S).Coprime n ∨ ∃ q ∈ S, q^2 ∣ n)



theorem rareCard (S E : Finset ℕ) (R : ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (hE : E ⊆ Finset.Ico 1 R) :
    ((roughOrSquare S E).card : ℝ) ≤
      (R + (wheel S:ℝ)) * ((wheel S).totient / (wheel S:ℝ)) +
        R * (∑ q ∈ S, (1:ℝ)/(q:ℝ)^2) := by
  let A := E.filter ((wheel S).Coprime ·)
  let B := S.biUnion (fun q => E.filter (q^2 ∣ ·))
  have heq : roughOrSquare S E = A ∪ B := by
    ext n
    simp only [roughOrSquare,A,B,mem_filter,mem_union,mem_biUnion]
    aesop
  rw [heq]
  have hR : E ⊆ range R := fun n hn => mem_range.mpr (mem_Ico.mp (hE hn)).2
  have hA := roughCount E R (wheel S) (wheelPos hS) hR
  apply (Nat.cast_le.mpr (card_union_le A B)).trans
  push_cast
  refine add_le_add hA ?_
  apply (Nat.cast_le.mpr (card_biUnion_le : B.card ≤ ∑ q ∈ S, (E.filter (q^2 ∣ ·)).card)).trans
  push_cast
  rw [mul_sum]
  exact sum_le_sum (fun q _ => (squareCount E R q hE).trans_eq (by ring))

theorem chooseRare (u : ℝ) (hu : 0 < u) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ᶠ X : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ Finset.Ico 1 (4*X) →
        ((roughOrSquare S E).card : ℝ) ≤ u * X := by
  obtain ⟨A,hA⟩ := primeSquareTail (u/10) (by positivity)
  obtain ⟨S,hS,hW⟩ := chooseWheel A (u/10) (by positivity)
  have hp : ∀ q ∈ S, Nat.Prime q := fun q hq => (hS q hq).1
  have hs := hA S (fun q hq => (hS q hq).2)
  refine ⟨S,hp,?_⟩
  filter_upwards [eventually_ge_atTop (wheel S)] with X hx
  intro E hE
  have hw : (wheel S:ℝ) ≤ X := by exact_mod_cast hx
  have hb : 0 ≤ (X:ℝ) := by positivity
  apply (rareCard S E (4*X) hp hE).trans
  push_cast
  calc
    _ ≤ (4*(X:ℝ) + wheel S) * (u/10) + 4*(X:ℝ)*(u/10) :=
      add_le_add (mul_le_mul_of_nonneg_left hW.le (by positivity))
        (mul_le_mul_of_nonneg_left hs.le (by positivity))
    _ ≤ u*X := by nlinarith


def sDiv (S : Finset ℕ) (n : ℕ) := S.filter (· ∣ n)
def ramWeight (S : Finset ℕ) (m : ℕ) : ℝ := ((sDiv S m).card + 1 : ℝ)⁻¹
def ramAmp (S : Finset ℕ) (n : ℕ) : ℝ := ∑ q ∈ sDiv S n, ramWeight S (n/q)

theorem sDivInsert {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (q : ℕ) (hq : q ∈ S) (m : ℕ) :
    sDiv S (q*m) = insert q (sDiv S m) := by
  ext p
  simp only [sDiv,mem_filter,mem_insert]
  constructor
  · intro ⟨hp,hd⟩
    rcases (hS p hp).dvd_mul.mp hd with hl|hr
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (hS p hp) (hS q hq)).mp hl)
    · exact Or.inr ⟨hp,hr⟩
  · rintro (rfl | ⟨hp,hd⟩)
    · exact ⟨hq,dvd_mul_right _ _⟩
    · exact ⟨hp,dvd_mul_of_dvd_right hd _⟩

theorem sDivQuot {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (n q : ℕ) (hq : q ∈ sDiv S n) :
    sDiv S n = insert q (sDiv S (n/q)) := by
  obtain ⟨hq',hd⟩ := mem_filter.mp hq
  have heq : q*(n/q)=n := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hd
  nth_rw 1 [← heq]
  exact sDivInsert hS q hq' _

theorem ramBounds {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (n : ℕ) :
    0 ≤ ramAmp S n ∧ ramAmp S n ≤ 1 := by
  constructor
  · exact sum_nonneg fun q _ => by unfold ramWeight; positivity
  unfold ramAmp
  by_cases hn : (sDiv S n).card = 0
  · rw [card_eq_zero.mp hn]; simp
  calc
    _ ≤ ∑ q ∈ sDiv S n, ((sDiv S n).card:ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      unfold ramWeight
      have hh : (sDiv S n).card ≤ (sDiv S (n/q)).card + 1 := by
        nth_rw 1 [sDivQuot hS n q hq]
        exact card_insert_le _ _
      exact inv_anti₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast hh)
    _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by exact_mod_cast hn)]

theorem ramOne {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (n : ℕ)
    (hR : ¬ (wheel S).Coprime n) (hQ : ∀ q ∈ S, ¬ q^2 ∣ n) : ramAmp S n = 1 := by
  have hn : (sDiv S n).card ≠ 0 := by
    intro hz
    apply hR
    apply (wheelCoprime hS n).mpr
    intro q hq hd
    have hh : q ∈ sDiv S n := mem_filter.mpr ⟨hq,hd⟩
    simp [card_eq_zero.mp hz] at hh
  unfold ramAmp
  calc
    _ = ∑ q ∈ sDiv S n, ((sDiv S n).card:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro q hq
      have hq' := mem_filter.mp hq
      have hnot : q ∉ sDiv S (n/q) := by
        intro hbad
        obtain ⟨r, hr⟩ := (mem_filter.mp hbad).2
        apply hQ q hq'.1
        refine ⟨r,?_⟩
        calc
          n = (n/q)*q := (Nat.div_mul_cancel hq'.2).symm
          _ = q^2*r := by rw [hr]; ring
      have hc : (sDiv S n).card = (sDiv S (n/q)).card+1 := by
        nth_rw 1 [sDivQuot hS n q hq]
        exact card_insert_of_notMem hnot
      simp only [ramWeight, hc, Nat.cast_add,Nat.cast_one]
    _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by exact_mod_cast hn)]


def ramApprox (S E : Finset ℕ) (t : ℝ) := DP E (fun n => (ramAmp S n : ℂ)) t
def ramGrouped (S E : Finset ℕ) (R : ℕ) (t : ℝ) :=
  ∑ q ∈ S, unitPhase t q * ∑ m ∈ (range R).filter (fun m => q*m ∈ E),
    (ramWeight S m : ℂ) * unitPhase t m

theorem unitPhaseMul' (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (t : ℝ) :
    unitPhase t (q*m) = unitPhase t q * unitPhase t m := by
  unfold unitPhase
  rw [←Complex.exp_add,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  push_cast
  congr 1
  ring

theorem ramGrouping (S E : Finset ℕ) (R : ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hE : E ⊆ Ico 1 R) (t : ℝ) : ramApprox S E t = ramGrouped S E R t := by
  have heq : ramApprox S E t =
      ∑ n ∈ E, ∑ q ∈ (S.filter (· ∣ n)), (ramWeight S (n/q) : ℂ) * unitPhase t n := by
    unfold ramApprox DP ramAmp sDiv unitPhase
    simp_rw [Complex.ofReal_sum,sum_mul]
  rw [heq]
  simp_rw [sum_filter]
  rw [sum_comm]
  simp_rw [←sum_filter]
  unfold ramGrouped
  refine sum_congr rfl fun q hq => ?_
  rw [mul_sum]
  have hqp := (hS q hq).pos
  symm
  apply sum_bij (fun m _ => q*m)
  · intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).2,dvd_mul_right _ _⟩
  · intro m hm n hn h
    exact Nat.eq_of_mul_eq_mul_left hqp h
  · intro n hn
    obtain ⟨hn,en⟩ := mem_filter.mp hn
    have hu := mem_Ico.mp (hE hn)
    have hID : q*(n/q)=n := by simpa [Nat.mul_comm] using Nat.div_mul_cancel en
    refine ⟨n/q,mem_filter.mpr ⟨mem_range.mpr ?_, by rwa [hID]⟩,hID⟩
    exact (Nat.div_le_self _ _).trans_lt hu.2
  · intro m hm
    have hn := mem_Ico.mp (hE (mem_filter.mp hm).2)
    have hmp : 0 < m := by by_contra! h; simp [show m=0 by omega] at hn
    simp only [Nat.mul_div_cancel_left _ hqp,unitPhaseMul' q m hqp hmp]
    ring


theorem ramDifference (S E : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (t : ℝ) :
    plainSet E t - ramApprox S E t =
      DP (roughOrSquare S E) (fun n => (1 - (ramAmp S n : ℂ))) t := by
  let f (n : ℕ) := (1 - (ramAmp S n : ℂ)) * unitPhase t n
  have he : plainSet E t - ramApprox S E t = ∑ n ∈ E, f n := by
    unfold f plainSet ramApprox DP unitPhase
    simp only [sub_mul,one_mul,sum_sub_distrib]
  rw [he]
  change ∑ n ∈ E, f n = ∑ n ∈ roughOrSquare S E, f n
  unfold roughOrSquare
  rw [sum_filter]
  refine sum_congr rfl fun n hn => ?_
  split
  · rfl
  · rename_i h
    have hc : ¬ (wheel S).Coprime n := fun hc => h (Or.inl hc)
    have hq : ∀ q ∈ S, ¬ q^2 ∣ n := fun q hq hdiv => h (Or.inr ⟨q,hq,hdiv⟩)
    simp [f,ramOne hS n hc hq]

def ramC : ℝ := 32 * Real.exp 1 * Real.sqrt π

theorem ramDiffMVT (S E : Finset ℕ) (X : ℕ) (hX : 0 < X)
    (hS : ∀ q ∈ S, Nat.Prime q) (hE : E ⊆ W X) (U : ℝ) (hU : U ≤ 8*X) :
    (∫ t in Set.Icc (-U) U, ‖plainSet E t - ramApprox S E t‖^2) ≤
      ramC * X * (roughOrSquare S E).card := by
  simp_rw [ramDifference S E hS]
  let F := roughOrSquare S E
  let a (n : ℕ) := (1 - (ramAmp S n : ℂ))
  have hs : ∀ n ∈ F, 0 < n ∧ (n:ℝ) ≤ 4 * (X:ℝ) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hE (mem_filter.mp hn).1)
    exact ⟨by omega,by exact_mod_cast hu.le⟩
  have hd := dp_interval F a U (4*X) (by positivity) (by linarith) hs
  have hc : (∑ n ∈ F, ‖a n‖^2) ≤ (F.card : ℝ) := by
    rw [←mul_one (F.card : ℝ), ←nsmul_eq_mul, ←sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨hb,ha⟩ := ramBounds hS n
    have ha' : ‖a n‖ ≤ 1 := by
      unfold a
      rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 - ramAmp S n)]
      linarith
    nlinarith [norm_nonneg (a n),sq_nonneg (‖a n‖-1)]
  refine hd.trans ?_
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
  unfold ramC F
  ring

theorem ramSmallRemainder (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ᶠ X : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ W X → ∀ U : ℝ, U ≤ 8*X →
        (∫ t in Set.Icc (-U) U, ‖plainSet E t - ramApprox S E t‖^2) ≤ δ * (X:ℝ)^2 := by
  have hC : 0 < ramC := by unfold ramC; positivity
  obtain ⟨S,hS,hI⟩ := chooseRare (δ/ramC) (by positivity)
  refine ⟨S,hS,?_⟩
  filter_upwards [hI,eventually_ge_atTop (1:ℕ)] with X hI hX
  intro E hE U hU
  have hE' : E ⊆ Ico 1 (4*X) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hE hn)
    exact mem_Ico.mpr ⟨hX.trans hl,hu⟩
  apply (ramDiffMVT S E X (by omega) hS hE U hU).trans
  apply (mul_le_mul_of_nonneg_left (hI E hE') (by positivity)).trans_eq
  field_simp


def logCap (X : ℕ) := ⌊Real.log (X:ℝ) / (2*Real.log 4)⌋₊
def logPrimes (A X : ℕ) := (logCap X).primesLE.filter (A ≤ ·)

theorem logPrimesPrime (A X q : ℕ) (hq : q ∈ logPrimes A X) : q.Prime :=
  Nat.prime_of_mem_primesLE (mem_filter.mp hq).1

theorem logPrimesLarge (B : ℕ) : ∀ᶠ X : ℕ in atTop, B ≤ logCap X := by
  have ht := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop)).atTop_div_const
    (show 0 < 2*Real.log 4 from by positivity)
  filter_upwards [ht.eventually_ge_atTop (B:ℝ)] with X hx
  exact Nat.le_floor hx

theorem logPrimesWheel (A X : ℕ) (hX : 0 < X) :
    (wheel (logPrimes A X) : ℝ) ≤ Real.sqrt X := by
  have hL : 0 < Real.log 4 := by positivity
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hxx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hs : 0 < (wheel (logPrimes A X):ℝ) := by
    exact_mod_cast wheelPos (fun q hq => logPrimesPrime A X q hq)
  rw [←Real.exp_log (Real.sqrt_pos.mpr hx)]
  apply (Real.log_le_iff_le_exp hs).mp
  rw [Real.log_sqrt (by positivity)]
  have heq : Real.log (wheel (logPrimes A X):ℝ) = ∑ q ∈ logPrimes A X, Real.log (q:ℝ) := by
    unfold wheel
    rw [Nat.cast_prod,Real.log_prod]
    intro q hq
    exact_mod_cast (logPrimesPrime A X q hq).ne_zero
  rw [heq]
  calc
    _ ≤ ∑ q ∈ (logCap X).primesLE, Real.log (q:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => Real.log_natCast_nonneg q)
    _ = Chebyshev.theta (logCap X) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * (logCap X) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ Real.log 4 * (Real.log (X:ℝ)/(2*Real.log 4)) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ Real.log (X:ℝ)/(2*Real.log 4))) hL.le
    _ = Real.log (X:ℝ)/2 := by field_simp

theorem logPrimesRatio (A : ℕ) (u : ℝ) (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ((wheel (logPrimes A X)).totient : ℝ) / wheel (logPrimes A X) < u := by
  obtain ⟨S,hS,hR⟩ := chooseWheel A u hu
  filter_upwards [logPrimesLarge (S.sup id)] with X hX
  have hp : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  have hsub : S ⊆ logPrimes A X := fun q hq =>
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(le_sup (f:=id) hq).trans hX,hp q hq⟩,(hS q hq).2⟩
  apply lt_of_le_of_lt ?_ hR
  simp only [wheelTotient hp,wheelTotient (fun q hq => logPrimesPrime A X q hq)]
  apply prod_le_prod_of_subset_of_le_one hsub
  · intro q hq
    have h : (1:ℝ) ≤ q := by exact_mod_cast (logPrimesPrime A X q hq).pos
    rw [sub_nonneg,inv_le_one₀ (by linarith : 0 < (q:ℝ))]
    exact h
  · intro q _ _
    have : 0 ≤ (q:ℝ)⁻¹ := by positivity
    linarith

theorem logRare (u : ℝ) (hu : 0 < u) :
    ∃ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ Ico 1 (4*X) →
        ((roughOrSquare (logPrimes A X) E).card : ℝ) ≤ u * X := by
  obtain ⟨A,hA⟩ := primeSquareTail (u/10) (by positivity)
  refine ⟨A,?_⟩
  filter_upwards [logPrimesRatio A (u/10) (by positivity),eventually_ge_atTop (1:ℕ)] with X hR hX
  intro E hE
  let S := logPrimes A X
  have hp : ∀ q ∈ S, q.Prime := fun q hq => logPrimesPrime A X q hq
  have hw : (wheel S:ℝ) ≤ X := (logPrimesWheel A X (by omega)).trans
    ((Real.sqrt_le_iff).mpr ⟨by positivity,by
      have hr : (1:ℝ) ≤ X := by exact_mod_cast hX
      have hmul := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (X:ℝ))
      nlinarith only [hmul]⟩)
  have hs := hA S (fun q hq => (mem_filter.mp hq).2)
  apply (rareCard S E (4*X) hp hE).trans
  push_cast
  calc
    _ ≤ (4*(X:ℝ) + wheel S) * (u/10) + 4*(X:ℝ)*(u/10) :=
      add_le_add (mul_le_mul_of_nonneg_left hR.le (by positivity))
        (mul_le_mul_of_nonneg_left hs.le (by positivity))
    _ ≤ u*X := by nlinarith


def clipE (ε : ℝ) (X M : ℕ) := exceptionalPrime ε X \ tiny X M
def goodM (X M p : ℕ) := (cof X p).filter (M < ·)
def goodK (X M q p : ℕ) := (range (4*X)).filter (fun k => q*k ∈ goodM X M p)
def ramTrip (ε : ℝ) (X M : ℕ) (S : Finset ℕ) (t : ℝ) :=
  ∑ q ∈ S, unitPhase t q * ∑ p ∈ ps ε X, unitPhase t p * ∑ k ∈ goodK X M q p,
    (ramWeight S k : ℂ) * unitPhase t k

theorem clipWeighted (ε : ℝ) (he : ε ≤ 1/4) (X M : ℕ) (hX : 2 ≤ X)
    (hM : (M : ℝ) ≤ cutoff ε X) (f : ℕ → ℂ) (t : ℝ) :
    DP (clipE ε X M) f t =
      ∑ p ∈ ps ε X, unitPhase t p * ∑ m ∈ goodM X M p, f (p*m) * unitPhase t m := by
  let g (n : ℕ) := if n ∉ tiny X M then f n * unitPhase t n else 0
  have hh : DP (clipE ε X M) f t = ∑ n ∈ exceptionalPrime ε X, g n := by
    unfold clipE DP g unitPhase
    rw [←sum_filter,filter_notMem_eq_sdiff]
  rw [hh,mapRaw ε he X hX]
  refine sum_congr rfl ?_
  intro p hp
  have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hpm : M < p := by exact_mod_cast hM.trans_lt (mem_filter.mp hp).2
  have hex : ∀ m ∈ cof X p, p*m ∉ tiny X M ↔ M < m := by
    intro m hm
    have hu : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
    have hw := (cofMem X p m (by omega) hpp.pos).mp hm
    constructor
    · intro h
      by_contra! hle
      apply h
      simp only [tiny,Finset.mem_filter]
      exact ⟨hw,m,mem_Icc.mpr ⟨hu,hle⟩,p,hpp,mul_comm _ _⟩
    · intro h hbad
      simp only [tiny,Finset.mem_filter] at hbad
      obtain ⟨_,r,hr,q,hq,heq⟩ := hbad
      have ⟨hl,hh⟩ := mem_Icc.mp hr
      have hd : p ∣ r*q := heq ▸ dvd_mul_right p m
      rcases hpp.dvd_mul.mp hd with hd|hd
      · have := Nat.le_of_dvd (show 0 < r by omega) hd
        omega
      · have heq' : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq).mp hd
        subst q
        rw [mul_comm r p] at heq
        have := Nat.eq_of_mul_eq_mul_left hpp.pos heq
        omega
  have heq : (∑ n ∈ (W X).filter (fun n => p ∣ n), g n) = ∑ m ∈ cof X p, g (p*m) := by
    symm
    apply sum_bij (fun m _ => p*m)
    · intro m hm
      exact mem_filter.mpr ⟨(cofMem X p m (by omega) hpp.pos).mp hm,dvd_mul_right _ _⟩
    · intro m _ n _ he
      exact Nat.eq_of_mul_eq_mul_left hpp.pos he
    · intro n hn
      obtain ⟨hw,m,rfl⟩ := mem_filter.mp hn
      exact ⟨m,(cofMem X p m (by omega) hpp.pos).mpr hw,rfl⟩
    · intros; rfl
  rw [heq,goodM,mul_sum,sum_filter]
  refine sum_congr rfl ?_
  intro m hm
  have hu : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
  unfold g
  simp only [hex m hm]
  split
  · rw [unitPhaseMul' _ _ hpp.pos hu]
    ring
  · rfl

theorem sDivForeign (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (p : ℕ) (hp : p.Prime)
    (hp' : p ∉ S) (m : ℕ) : sDiv S (p*m) = sDiv S m := by
  ext q
  simp only [sDiv,mem_filter]
  constructor
  · intro ⟨hq, hd⟩
    refine ⟨hq,?_⟩
    rcases (hS q hq).dvd_mul.mp hd with hl|hr
    · exact (hp' ((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp hl ▸ hq)).elim
    · exact hr
  · exact fun ⟨hq,hd⟩ => ⟨hq,dvd_mul_of_dvd_right hd _⟩

theorem ramAmpForeign (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (p : ℕ) (hp : p.Prime)
    (hp' : p ∉ S) (m : ℕ) : ramAmp S (p*m) = ramAmp S m := by
  unfold ramAmp
  rw [sDivForeign S hS p hp hp' m]
  apply sum_congr rfl
  intro q hq
  have hdiv := (mem_filter.mp hq).2
  rw [Nat.mul_div_assoc _ hdiv]
  simp only [ramWeight,sDivForeign S hS p hp hp']

theorem ramTripEq (ε : ℝ) (he : ε ≤ 1/4) (X M : ℕ) (hX : 2 ≤ X)
    (hM : (M : ℝ) ≤ cutoff ε X) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ (q:ℝ) ≤ cutoff ε X) (t : ℝ) :
    ramApprox S (clipE ε X M) t = ramTrip ε X M S t := by
  unfold ramApprox
  rw [clipWeighted ε he X M hX hM]
  have hps : ∀ p ∈ ps ε X, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hpS : ∀ p ∈ ps ε X, p ∉ S := fun p hp hq => (not_lt_of_ge (hS p hq).2) (mem_filter.mp hp).2
  have hA (p : ℕ) (hp : p ∈ ps ε X) : ∀ m, ramAmp S (p*m) = ramAmp S m :=
    ramAmpForeign S (fun q hq => (hS q hq).1) p (hps p hp) (hpS p hp)
  calc
    _ = ∑ p ∈ ps ε X, unitPhase t p * ∑ m ∈ goodM X M p, (ramAmp S m : ℂ) * unitPhase t m := by
      apply sum_congr rfl
      intro p hp
      simp only [hA p hp]
    _ = ∑ p ∈ ps ε X, ∑ q ∈ S, unitPhase t p *
        ∑ m ∈ (goodM X M p).filter (q ∣ ·), (ramWeight S (m/q) : ℂ) * unitPhase t m := by
      apply sum_congr rfl
      intro p hp
      unfold ramAmp sDiv
      simp_rw [Complex.ofReal_sum,sum_mul,sum_filter]
      rw [sum_comm]
      simp only [←sum_filter,mul_sum]
    _ = ramTrip ε X M S t := by
      rw [sum_comm]
      unfold ramTrip
      apply sum_congr rfl
      intro q hq
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      simp only [mul_sum]
      have hqp := (hS q hq).1.pos
      symm
      apply sum_bij (fun k _ => q*k)
      · intro m hm
        exact mem_filter.mpr ⟨(mem_filter.mp hm).2,dvd_mul_right _ _⟩
      · intro m hm n hn h
        exact Nat.eq_of_mul_eq_mul_left hqp h
      · intro n hn
        obtain ⟨hn,en⟩ := mem_filter.mp hn
        have hNC := (mem_filter.mp hn).1
        have hu := mem_Ico.mp ((cofMem X p n (by omega) (hps p hp).pos).mp hNC)
        have hID : q*(n/q)=n := by simpa [Nat.mul_comm] using Nat.div_mul_cancel en
        refine ⟨n/q,mem_filter.mpr ⟨mem_range.mpr ?_,by rwa [hID]⟩,hID⟩
        have hpN := (Nat.le_mul_of_pos_left n (hps p hp).pos)
        exact (Nat.div_le_self _ _).trans_lt (hpN.trans_lt hu.2)
      · intro m hm
        have hn := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).2).1
        have hmp : 0 < m := by by_contra! h; simp [show m=0 by omega] at hn
        simp only [Nat.mul_div_cancel_left _ hqp,unitPhaseMul' q m hqp hmp]
        ring


theorem logPrimesBelowCutoff (ε : ℝ) (he : ε ≤ 1/4) (A X q : ℕ) (hX : 2 ≤ X)
    (hq : q ∈ logPrimes A X) : (q:ℝ) ≤ cutoff ε X := by
  let S := logPrimes A X
  have hp := (wheelPos (S:=S) (fun p hp => logPrimesPrime A X p hp))
  have hd : q ∣ wheel S := dvd_prod_of_mem _ hq
  have hq' : (q:ℝ) ≤ wheel S := by exact_mod_cast Nat.le_of_dvd hp hd
  refine hq'.trans ((logPrimesWheel A X (by omega)).trans ?_)
  exact Real.sqrt_le_iff.mpr ⟨by unfold cutoff; positivity,
    (by linarith : (X:ℝ) ≤ 4*(X:ℝ)).trans (cutoffLarge ε he X hX)⟩

def LogRamInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∀ δ : ℝ, 0 < δ → ∀ α : ℝ, 0 < α → α < ε →
    ∀ A : ℕ, ∃ L : ℝ, 2 ≤ L ∧ ∀ᶠ X : ℕ in atTop,
      (∫ t in upperBand X ⌊(X:ℝ)^α⌋₊ L, ‖ramTrip ε X ⌊(X:ℝ)^α⌋₊ (logPrimes A X) t‖^2) ≤ δ * (X:ℝ)^2

theorem highOfLogRam (h : LogRamInput) : HighInput := by
  intro ε he he' δ hd α ha ha'
  have hC : 0 < ramC := by unfold ramC; positivity
  obtain ⟨A,hRare⟩ := logRare (δ/(4*ramC)) (by positivity)
  obtain ⟨L,hL,hMain⟩ := h ε he he' (δ/4) (by positivity) α ha ha' A
  refine ⟨L,hL,?_⟩
  filter_upwards [hRare,hMain,eventually_ge_atTop (2:ℕ)] with X hRare hMain hX
  let M := ⌊(X:ℝ)^α⌋₊
  let S := logPrimes A X
  let E := clipE ε X M
  let U := (X:ℝ)/L
  let B := upperBand X M L
  let f (t : ℝ) := plainSet E t - ramApprox S E t
  let g (t : ℝ) := ramTrip ε X M S t
  have hL' : 0 < L := by linarith
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hc : (M : ℝ) ≤ cutoff ε X := by
    apply (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^α)).trans
    apply (Real.rpow_le_rpow_of_exponent_le hx (by linarith : α ≤ 1-ε)).trans
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hS : ∀ q ∈ S, q.Prime ∧ (q:ℝ) ≤ cutoff ε X := fun q hq =>
    ⟨logPrimesPrime A X q hq,logPrimesBelowCutoff ε he' A X q hX hq⟩
  have hE : E ⊆ W X := fun n hn => (mem_filter.mp (mem_sdiff.mp hn).1).1
  have hE' : E ⊆ Ico 1 (4*X) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hE hn)
    exact mem_Ico.mpr ⟨by omega,hu⟩
  have hU : U ≤ 8*(X:ℝ) := (div_le_iff₀ hL').mpr (by nlinarith)
  have hB : B ⊆ Set.Icc (-U) U := by
    intro t ht
    simpa [U,neg_div] using ht.1.1
  have hm : MeasurableSet B := (measurableSet_Icc.diff measurableSet_Icc).diff measurableSet_Icc
  have hf : Continuous (fun t => ‖f t‖^2) := by
    unfold f plainSet ramApprox DP unitPhase
    fun_prop
  have hg : Continuous (fun t => ‖g t‖^2) := by
    unfold g ramTrip unitPhase
    fun_prop
  have hf' : IntegrableOn (fun t => ‖f t‖^2) B := hf.integrableOn_Icc.mono_set hB
  have hg' : IntegrableOn (fun t => ‖g t‖^2) B := hg.integrableOn_Icc.mono_set hB
  have hfg : ∀ t, clipped ε X M t = f t + g t := by
    intro t
    rw [← trimFactor ε he' X M hX hc]
    change plainSet E t = plainSet E t - ramApprox S E t + ramTrip ε X M S t
    rw [←ramTripEq ε he' X M hX hc S hS]
    abel
  have herr : (∫ t in B, ‖f t‖^2) ≤ δ/4 * (X:ℝ)^2 := by
    apply (setIntegral_mono_set hf.integrableOn_Icc
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall (show ∀ x, x ∈ B → _ from fun _ h => hB h))).trans
    apply (ramDiffMVT S E X (by omega) (fun q hq => (hS q hq).1) hE U hU).trans
    apply (mul_le_mul_of_nonneg_left (hRare E hE') (by positivity)).trans_eq
    field_simp
  have hI : IntegrableOn (fun t => ‖clipped ε X M t‖^2) B := by
    have hcont : Continuous (fun t => ‖clipped ε X M t‖^2) := by
      unfold clipped unitPhase
      fun_prop
    exact hcont.integrableOn_Icc.mono_set hB
  change (∫ t in B, ‖clipped ε X M t‖^2) ≤ δ*(X:ℝ)^2
  calc
    _ ≤ ∫ t in B, 2 * ‖f t‖^2 + 2 * ‖g t‖^2 := by
      apply setIntegral_mono_on hI ((hf'.const_mul 2).add (hg'.const_mul 2)) hm
      intro t _
      dsimp only [Pi.add_apply]
      rw [hfg]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      nlinarith [sq_nonneg (‖f t‖- ‖g t‖)]
    _ = 2*(∫ t in B, ‖f t‖^2) + 2*(∫ t in B, ‖g t‖^2) := by
      rw [integral_add (hf'.const_mul (2:ℝ)) (hg'.const_mul (2:ℝ)),integral_const_mul,integral_const_mul]
    _ ≤ δ*(X:ℝ)^2 := by
      change (∫ t in B, ‖g t‖^2) ≤ δ/4 * (X:ℝ)^2 at hMain
      linarith
theorem erdos_1201_of_logRam (h : LogRamInput) :
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) :=
  erdos_1201_of_high (highOfLogRam h)


def primeTupleProd (S : Finset ℕ) {k : ℕ} (f : Fin k → ↥S) : ℕ := ∏ i, (f i:ℕ)
def primeProducts (S : Finset ℕ) (k : ℕ) : Finset ℕ := univ.image (primeTupleProd S (k:=k))
def primeRep (S : Finset ℕ) (k n : ℕ) : ℕ :=
  (univ.filter (fun f : Fin k → ↥S => primeTupleProd S f = n)).card

theorem finitePhaseProd (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) (t : ℝ) :
    unitPhase t (∏ i ∈ s, a i) = ∏ i ∈ s, unitPhase t (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitPhase]
  | insert j u hj ih =>
    rw [prod_insert hj,prod_insert hj,unitPhaseMul' _ _ (ha j (mem_insert_self _ _))
      (prod_pos (fun i hi => ha i (mem_insert_of_mem hi)))]
    rw [ih (fun i hi => ha i (mem_insert_of_mem hi))]

theorem primeProductPower (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (k : ℕ) (t : ℝ) :
    (plainSet S t)^k = DP (primeProducts S k) (fun n => (primeRep S k n : ℂ)) t := by
  unfold plainSet
  rw [←sum_coe_sort, Fintype.sum_pow]
  simp_rw [←finitePhaseProd univ _ (fun i _ => (hS _ (Subtype.mem _)).pos) t]
  have hm : ∀ f ∈ (univ : Finset (Fin k → ↥S)), primeTupleProd S f ∈ primeProducts S k :=
    fun f hf => mem_image.mpr ⟨f,hf,rfl⟩
  change (∑ f : Fin k → ↥S, unitPhase t (primeTupleProd S f)) =
    DP (primeProducts S k) (fun n => (primeRep S k n : ℂ)) t
  rw [←sum_fiberwise_of_maps_to hm]
  unfold DP primeRep
  change (∑ n ∈ primeProducts S k, ∑ f ∈ univ with primeTupleProd S f = n, unitPhase t (primeTupleProd S f)) =
    ∑ n ∈ primeProducts S k, (↑(univ.filter (fun f : Fin k → ↥S => primeTupleProd S f = n)).card : ℂ) * unitPhase t n
  apply sum_congr rfl
  intro n hn
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]

theorem primeRepBound (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (k n : ℕ)
    (hn : n ∈ primeProducts S k) : primeRep S k n ≤ k.factorial := by
  obtain ⟨f,_,hf⟩ := mem_image.mp hn
  let l := List.ofFn (fun j => (f j:ℕ))
  have hl : l.Perm n.primeFactorsList := Nat.primeFactorsList_unique
    (by simpa only [l,List.prod_ofFn,primeTupleProd] using hf)
    (fun p hp => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp; exact hS _ (Subtype.mem _))
  have hcard : primeRep S k n ≤ l.permutations.toFinset.card := by
    unfold primeRep
    refine card_le_card_of_injOn (fun g => List.ofFn fun i => (g i:ℕ)) ?_ ?_
    · intro g hg
      apply mem_coe.mpr
      apply List.mem_toFinset.mpr
      apply List.mem_permutations.mpr
      apply List.Perm.trans ?_ hl.symm
      exact Nat.primeFactorsList_unique
        (by simpa only [List.prod_ofFn,primeTupleProd] using (mem_filter.mp (mem_coe.mp hg)).2)
        (fun p hp => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp; exact hS _ (Subtype.mem _))
    · intro g hg g' hg' he
      have hh := List.ofFn_injective he
      funext i
      exact Subtype.ext (congrFun hh i)
  apply hcard.trans
  simpa only [List.length_permutations,l,List.length_ofFn] using List.toFinset_card_le l.permutations

theorem primeRepSum (S : Finset ℕ) (k : ℕ) :
    (∑ n ∈ primeProducts S k, primeRep S k n) = S.card^k := by
  have hm : Set.MapsTo (primeTupleProd S (k:=k)) (↑(univ : Finset (Fin k → ↥S))) (↑(primeProducts S k)) :=
    fun f hf => mem_coe.mpr (mem_image.mpr ⟨f,mem_coe.mp hf,rfl⟩)
  unfold primeRep
  rw [←card_eq_sum_card_fiberwise hm]
  simp

theorem primeRepEnergy (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (k : ℕ) :
    (∑ n ∈ primeProducts S k, ‖(primeRep S k n : ℂ)‖^2) ≤ (k.factorial : ℝ) * (S.card:ℝ)^k := by
  simp only [Complex.norm_natCast]
  rw [←Nat.cast_pow,←primeRepSum S k,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast primeRepBound S hS k n hn) (by positivity)


open MeasureTheory
def primeMomentC := 8 * Real.exp 1 * Real.sqrt π

theorem primeMomentMVT (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (k N : ℕ) (hN : 0 < N)
    (hSN : ∀ q ∈ S, q ≤ N) (U : ℝ) :
    (∫ t in Set.Icc (-U) U, ‖plainSet S t‖^(2*k)) ≤
      primeMomentC * max U ((N:ℝ)^k) * k.factorial * (S.card:ℝ)^k := by
  let T := max U ((N:ℝ)^k)
  have hT : 0 < T := (by positivity : 0 < (N:ℝ)^k).trans_le (le_max_right _ _)
  have hU : U ≤ 2*T := (le_max_left _ _).trans (by linarith)
  have hs : ∀ n ∈ primeProducts S k, 0 < n ∧ (n:ℝ) ≤ T := by
    intro n hn
    obtain ⟨f,_,rfl⟩ := mem_image.mp hn
    unfold primeTupleProd
    constructor
    · exact prod_pos fun i _ => (hS _ (Subtype.mem _)).pos
    · apply (le_trans ?_ (le_max_right U ((N:ℝ)^k)))
      have hh : ∏ i : Fin k, (f i:ℕ) ≤ ∏ _i : Fin k, N :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hSN _ (Subtype.mem _))
      simpa using (show (((∏ i : Fin k, (f i:ℕ)) : ℕ) : ℝ) ≤ ((∏ _i : Fin k, N : ℕ) : ℝ) by exact_mod_cast hh)
  have hm := dp_interval (primeProducts S k) (fun n => (primeRep S k n : ℂ)) U T hT hU hs
  simp_rw [←primeProductPower S hS k, norm_pow, ←pow_mul, mul_comm k 2] at hm
  refine hm.trans ?_
  apply ((mul_le_mul_of_nonneg_left (primeRepEnergy S hS k) (by positivity))).trans_eq
  unfold primeMomentC T
  ring

theorem primeLargeValues (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (k N : ℕ) (hN : 0 < N)
    (hSN : ∀ q ∈ S, q ≤ N) (U B : ℝ) (hB : 0 < B) :
    (volume (Set.Icc (-U) U ∩ {t | B ≤ ‖plainSet S t‖})).toReal ≤
      primeMomentC * max U ((N:ℝ)^k) * k.factorial * (S.card:ℝ)^k / B^(2*k) := by
  let A := Set.Icc (-U) U ∩ {t | B ≤ ‖plainSet S t‖}
  let f (t : ℝ) := ‖plainSet S t‖^(2*k)
  have hf : Continuous f := by unfold f plainSet unitPhase; fun_prop
  have ha : MeasurableSet A := measurableSet_Icc.inter (isClosed_le continuous_const (by fun_prop [plainSet,unitPhase])).measurableSet
  have hs : A ⊆ Set.Icc (-U) U := Set.inter_subset_left
  have hI : IntegrableOn f (Set.Icc (-U) U) := hf.integrableOn_Icc
  have hI' : IntegrableOn f A := hI.mono_set hs
  have hconst : IntegrableOn (fun _ : ℝ => B^(2*k)) A :=
    continuous_const.integrableOn_Icc.mono_set hs
  have hm := setIntegral_mono_on hconst hI' ha
    (by intro t ht; exact pow_le_pow_left₀ hB.le ht.2 (2*k))
  have hsub := setIntegral_mono_set hI (Filter.Eventually.of_forall (fun t => by unfold f; positivity))
    (Filter.Eventually.of_forall (show ∀ x, x ∈ A → _ from fun _ h => hs h))
  rw [setIntegral_const,smul_eq_mul] at hm
  change (volume A).toReal ≤ _
  apply (le_div_iff₀ (by positivity : 0 < B^(2*k))).mpr
  exact hm.trans (hsub.trans (primeMomentMVT S hS k N hN hSN U))


def mulDom (S R : Finset ℕ) (k : ℕ) := (univ : Finset (Fin k → ↥S)) ×ˢ R
def mulFreq (S : Finset ℕ) {k : ℕ} (x : (Fin k → ↥S) × ℕ) : ℕ :=
  (primeTupleProd S x.1) * x.2
def mulSupport (S R : Finset ℕ) (k : ℕ) := (mulDom S R k).image (mulFreq S (k:=k))
def mulFiber (S R : Finset ℕ) (k n : ℕ) := (mulDom S R k).filter (fun x => mulFreq S x = n)
def mulCoeff (S R : Finset ℕ) (k : ℕ) (b : ℕ → ℂ) (n : ℕ) :=
  ∑ x ∈ mulFiber S R k n, b x.2
def writtenPrimes (S : Finset ℕ) {k : ℕ} (f : Fin k → ↥S) : Finset (↥S) := univ.image f
def newPrime (S : Finset ℕ) {k : ℕ} (f : Fin k → ↥S) (q : ↥S) : ℕ :=
  if q ∈ writtenPrimes S f then 1 else q
def newDenom (S : Finset ℕ) {k : ℕ} (f g : Fin k → ↥S) :=
  ∏ i, newPrime S f (g i)

theorem newDenomDvd (S : Finset ℕ) {k : ℕ} (f g : Fin k → ↥S) :
    newDenom S f g ∣ primeTupleProd S g := by
  apply Finset.prod_dvd_prod_of_dvd _ _
  intro i hi
  unfold newPrime
  split
  · exact one_dvd _
  · exact dvd_refl _

theorem newDenomCoprime (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {k : ℕ} (f g : Fin k → ↥S) :
    (newDenom S f g).Coprime (primeTupleProd S f) := by
  unfold newDenom primeTupleProd
  rw [Nat.coprime_prod_left_iff]
  intro i hi
  rw [Nat.coprime_prod_right_iff]
  intro j hj
  unfold newPrime
  split
  · exact Nat.coprime_one_left _
  · rename_i h
    apply (Nat.coprime_primes (hS _ (g i).2) (hS _ (f j).2)).mpr
    intro he
    exact h (mem_image.mpr ⟨j,mem_univ _,Subtype.ext he.symm⟩)

theorem divisorCofactorCount (R : Finset ℕ) (N d : ℕ) (hR : R ⊆ Icc 1 N) :
    ((R.filter (d ∣ ·)).card : ℝ) ≤ (N:ℝ)/(d:ℝ) := by
  have hh : (R.filter (d ∣ ·)).card ≤ N / d := by
    have hc : (Icc 1 (N/d)).card = N/d := by simp
    rw [← hc]
    refine card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      obtain ⟨hn,hdiv⟩ := mem_filter.mp (mem_coe.mp hn)
      have hn' := mem_Icc.mp (hR hn)
      have he := Nat.div_mul_cancel hdiv
      have hpos : 1 ≤ n/d := by
        apply Nat.one_le_iff_ne_zero.mpr
        intro hz
        rw [hz,zero_mul] at he
        omega
      exact mem_coe.mpr (mem_Icc.mpr ⟨hpos,Nat.div_le_div_right hn'.2⟩)
    · intro a ha b hb hab
      have hda := Nat.div_mul_cancel (mem_filter.mp (mem_coe.mp ha)).2
      have hdb := Nat.div_mul_cancel (mem_filter.mp (mem_coe.mp hb)).2
      exact hda.symm.trans ((congrArg (· * d) hab).trans hdb)
  exact (Nat.cast_le.mpr hh).trans Nat.cast_div_le

theorem mulPairBound (S R : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N k : ℕ)
    (hR : R ⊆ Icc 1 N) (f g : Fin k → ↥S) :
    (∑ r ∈ R, ∑ s ∈ R, if mulFreq S (f,r) = mulFreq S (g,s) then (1:ℝ) else 0) ≤
      N * ∏ i, ((newPrime S f (g i):ℝ)⁻¹) := by
  let d := newDenom S f g
  have hC : d.Coprime (primeTupleProd S f) := newDenomCoprime S hS f g
  have hp : 0 < primeTupleProd S g := Finset.prod_pos fun i _ => (hS _ (g i).2).pos
  have hr (r s : ℕ) (h : mulFreq S (f,r) = mulFreq S (g,s)) : d ∣ r := by
    have hv : d ∣ (primeTupleProd S f)*r := by
      change primeTupleProd S f * r = primeTupleProd S g * s at h
      rw [h]
      exact dvd_mul_of_dvd_left (newDenomDvd S f g) s
    exact hC.dvd_of_dvd_mul_left hv
  calc
    _ ≤ ∑ r ∈ R, if d ∣ r then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro r hr'
      rw [sum_boole]
      split
      · have hh : (R.filter (fun s => mulFreq S (f,r) = mulFreq S (g,s))).card ≤ 1 := by
          apply card_le_one.mpr
          intro u hu v hv
          have he := ((mem_filter.mp hu).2).symm.trans (mem_filter.mp hv).2
          exact Nat.eq_of_mul_eq_mul_left hp he
        exact_mod_cast hh
      · rename_i hn
        have hh : R.filter (fun s => mulFreq S (f,r) = mulFreq S (g,s)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          exact fun s hs => hn (hr r s (mem_filter.mp hs).2)
        simp [hh]
    _ ≤ (N:ℝ)/d := by rw [sum_boole]; exact divisorCofactorCount R N d hR
    _ = _ := by unfold d newDenom; rw [div_eq_mul_inv,Nat.cast_prod,prod_inv_distrib]

theorem newPrimeSum (S : Finset ℕ) {k : ℕ} (f : Fin k → ↥S) :
    (∑ q : ↥S, ((newPrime S f q:ℝ)⁻¹)) ≤ k + ∑ q ∈ S, (q:ℝ)⁻¹ := by
  have hK : ((writtenPrimes S f).card:ℝ) ≤ k := by
    exact_mod_cast (Finset.card_image_le (s:=univ) (f:=f)).trans (by simp)
  have heq : (∑ q : ↥S, if q ∈ writtenPrimes S f then (1:ℝ) else 0) =
      ((writtenPrimes S f).card:ℝ) := by
    rw [sum_boole,filter_mem_eq_inter,univ_inter]
  calc
    _ ≤ ∑ q : ↥S, ((if q ∈ writtenPrimes S f then (1:ℝ) else 0) + ((q:ℕ):ℝ)⁻¹) := by
      apply sum_le_sum
      intro q hq
      unfold newPrime
      split <;> simp_all
    _ ≤ _ := by rw [sum_add_distrib,heq,Finset.sum_coe_sort S (fun q : ℕ => (q:ℝ)⁻¹)]; linarith

theorem mulProductPower (S R : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (hR : ∀ r ∈ R, 0 < r)
    (k : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    (plainSet S t)^k * DP R b t = DP (mulSupport S R k) (mulCoeff S R k b) t := by
  unfold plainSet
  rw [←sum_coe_sort, Fintype.sum_pow]
  simp_rw [←finitePhaseProd univ _ (fun i _ => (hS _ (Subtype.mem _)).pos) t]
  have hA : (∑ f : Fin k → ↥S, unitPhase t (primeTupleProd S f)) * DP R b t =
      ∑ x ∈ mulDom S R k, b x.2 * unitPhase t (mulFreq S x) := by
    unfold mulDom
    rw [sum_mul,sum_product]
    apply sum_congr rfl
    intro f hf
    change unitPhase t (primeTupleProd S f) * (∑ r ∈ R, b r * unitPhase t r) =
      ∑ r ∈ R, b r * unitPhase t (mulFreq S (f,r))
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    have hp : 0 < primeTupleProd S f := Finset.prod_pos fun i _ => (hS _ (f i).2).pos
    rw [mulFreq,unitPhaseMul' _ _ hp (hR r hr)]
    ring
  change (∑ f : Fin k → ↥S, unitPhase t (primeTupleProd S f)) * DP R b t = _
  rw [hA,←sum_fiberwise_of_maps_to (t:=mulSupport S R k) (fun x hx =>
    mem_image.mpr ⟨x,hx,rfl⟩)]
  unfold DP mulCoeff mulFiber
  apply sum_congr rfl
  intro n hn
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]; rfl

theorem mulFiberEnergy (S R : Finset ℕ) (k : ℕ) :
    (∑ n ∈ mulSupport S R k, ((mulFiber S R k n).card : ℝ)^2) =
      ∑ f : Fin k → ↥S, ∑ g : Fin k → ↥S, ∑ r ∈ R, ∑ s ∈ R,
        if mulFreq S (f,r) = mulFreq S (g,s) then 1 else 0 := by
  let D := mulDom S R k
  let v := mulFreq S (k:=k)
  let T := mulSupport S R k
  calc
    _ = ∑ n ∈ T, ∑ x ∈ D.filter (fun x => v x = n), ∑ y ∈ D,
        if v x = v y then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      change ((D.filter (fun x => v x = n)).card : ℝ)^2 = _
      rw [pow_two,←nsmul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro x hx
      simp only [(mem_filter.mp hx).2, eq_comm (a:=n),sum_boole]
    _ = ∑ x ∈ D, ∑ y ∈ D, if v x = v y then (1:ℝ) else 0 :=
      sum_fiberwise_of_maps_to (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩) _
    _ = _ := by simp only [D,mulDom,sum_product]; congr 1; funext f; exact sum_comm

theorem mulEnergy (S R : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (N k : ℕ)
    (hR : R ⊆ Icc 1 N) (b : ℕ → ℂ) (hb : ∀ r ∈ R, ‖b r‖ ≤ 1) :
    (∑ n ∈ mulSupport S R k, ‖mulCoeff S R k b n‖^2) ≤
      N * (S.card:ℝ)^k * ((k:ℝ) + ∑ q ∈ S, (q:ℝ)⁻¹)^k := by
  have hn (n : ℕ) : ‖mulCoeff S R k b n‖ ≤ (mulFiber S R k n).card := by
    unfold mulCoeff
    apply (norm_sum_le _ _).trans
    rw [←mul_one ((mulFiber S R k n).card : ℝ), ←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro x hx
    exact hb x.2 (mem_product.mp (mem_filter.mp hx).1).2
  calc
    _ ≤ ∑ n ∈ mulSupport S R k, ((mulFiber S R k n).card : ℝ)^2 :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hn n) 2
    _ ≤ ∑ f : Fin k → ↥S, ∑ g : Fin k → ↥S, N * ∏ i, ((newPrime S f (g i):ℝ)⁻¹) := by
      rw [mulFiberEnergy]
      exact sum_le_sum fun f _ => sum_le_sum fun g _ => mulPairBound S R hS N k hR f g
    _ = ∑ f : Fin k → ↥S, N * (∑ q : ↥S, ((newPrime S f q:ℝ)⁻¹))^k := by
      simp only [← mul_sum,Fintype.sum_pow]
    _ ≤ ∑ _f : Fin k → ↥S, N * ((k:ℝ) + ∑ q ∈ S, (q:ℝ)⁻¹)^k := by
      apply sum_le_sum
      intro f hf
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (newPrimeSum S f) k) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

open MeasureTheory
theorem mulMomentMVT (S R : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (k P N : ℕ)
    (hP : 0 < P) (hN : 0 < N) (hSN : ∀ q ∈ S, q ≤ P) (hR : R ⊆ Icc 1 N)
    (b : ℕ → ℂ) (hb : ∀ r ∈ R, ‖b r‖ ≤ 1) (U : ℝ) :
    (∫ t in Set.Icc (-U) U, ‖(plainSet S t)^k * DP R b t‖^2) ≤
      primeMomentC * max U ((P:ℝ)^k * N) * N * (S.card:ℝ)^k *
        ((k:ℝ) + ∑ q ∈ S, (q:ℝ)⁻¹)^k := by
  let T := max U ((P:ℝ)^k * N)
  have hT : 0 < T := (by positivity : 0 < (P:ℝ)^k * N).trans_le (le_max_right _ _)
  have hU : U ≤ 2*T := (le_max_left _ _).trans (by linarith)
  have hp (f : Fin k → ↥S) : primeTupleProd S f ≤ P^k := by
    unfold primeTupleProd
    simpa using (Finset.prod_le_prod (s:=univ) (g:=fun _ : Fin k => P)
      (fun i _ => Nat.zero_le (f i:ℕ)) (fun i _ => hSN _ (f i).2))
  have hs : ∀ n ∈ mulSupport S R k, 0 < n ∧ (n:ℝ) ≤ T := by
    intro n hn
    obtain ⟨⟨f,r⟩,hf,rfl⟩ := mem_image.mp hn
    have hr := mem_Icc.mp (hR (mem_product.mp hf).2)
    unfold mulFreq
    have hf' : 0 < primeTupleProd S f := Finset.prod_pos fun i _ => (hS _ (f i).2).pos
    exact ⟨Nat.mul_pos hf' (by omega), (by
      exact_mod_cast Nat.mul_le_mul (hp f) hr.2 : ((primeTupleProd S f * r : ℕ) : ℝ) ≤ (P:ℝ)^k*N).trans
      (le_max_right _ _)⟩
  have hm := dp_interval (mulSupport S R k) (mulCoeff S R k b) U T hT hU hs
  simp_rw [←mulProductPower S R hS (fun r hr => (mem_Icc.mp (hR hr)).1) k b] at hm
  refine hm.trans ?_
  apply ((mul_le_mul_of_nonneg_left (mulEnergy S R hS N k hR b hb) (by positivity))).trans_eq
  unfold primeMomentC T
  ring

theorem mulMomentLargeValues (S R : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (k P N : ℕ)
    (hP : 0 < P) (hN : 0 < N) (hSN : ∀ q ∈ S, q ≤ P) (hR : R ⊆ Icc 1 N)
    (b : ℕ → ℂ) (hb : ∀ r ∈ R, ‖b r‖ ≤ 1) (U B : ℝ) (hB : 0 < B) :
    (∫ t in Set.Icc (-U) U ∩ {t | B ≤ ‖plainSet S t‖}, ‖DP R b t‖^2) ≤
      primeMomentC * max U ((P:ℝ)^k * N) * N * (S.card:ℝ)^k *
        ((k:ℝ) + ∑ q ∈ S, (q:ℝ)⁻¹)^k / B^(2*k) := by
  let A := Set.Icc (-U) U ∩ {t | B ≤ ‖plainSet S t‖}
  let f (t : ℝ) := ‖DP R b t‖^2
  let g (t : ℝ) := ‖(plainSet S t)^k * DP R b t‖^2
  have hf : Continuous f := by unfold f DP; fun_prop
  have hg : Continuous g := by unfold g DP plainSet unitPhase; fun_prop
  have ha : MeasurableSet A := measurableSet_Icc.inter (isClosed_le continuous_const (by fun_prop [plainSet,unitPhase])).measurableSet
  have hs : A ⊆ Set.Icc (-U) U := Set.inter_subset_left
  have hf' : IntegrableOn f A := hf.integrableOn_Icc.mono_set hs
  have hg' : IntegrableOn g A := hg.integrableOn_Icc.mono_set hs
  have hm := setIntegral_mono_on (hf'.const_mul (B^(2*k))) hg' ha ?_
  · rw [integral_const_mul] at hm
    change (∫ t in A, f t) ≤ _
    apply (le_div_iff₀ (by positivity : 0 < B^(2*k))).mpr
    rw [mul_comm _ (B^(2*k))]
    apply hm.trans
    have hgI : IntegrableOn g (Set.Icc (-U) U) := hg.integrableOn_Icc
    have hsub := setIntegral_mono_set hgI (Filter.Eventually.of_forall (fun t => by unfold g; positivity))
      (Filter.Eventually.of_forall (show ∀ x, x ∈ A → _ from fun _ h => hs h))
    exact hsub.trans (mulMomentMVT S R hS k P N hP hN hSN hR b hb U)
  · intro t ht
    have h1 := pow_le_pow_left₀ hB.le ht.2 (2*k)
    calc
      _ ≤ ‖plainSet S t‖^(2*k) * f t := mul_le_mul_of_nonneg_right h1 (by unfold f; positivity)
      _ = g t := by unfold f g; rw [norm_mul,norm_pow,mul_pow,←pow_mul,mul_comm k 2]


def nMean (S : Finset ℕ) : ℝ := ∑ q ∈ S, (q:ℝ)⁻¹
def nOmega (S : Finset ℕ) (n : ℕ) : ℝ := ((sDiv S n).card:ℝ)

theorem nOmegaExpand (S : Finset ℕ) (n : ℕ) :
    nOmega S n = ∑ q ∈ S, if q ∣ n then (1:ℝ) else 0 := by
  rw [sum_boole]; rfl

theorem dvdWeightSum (N p : ℕ) :
    (∑ n ∈ Ioc 0 N, if p ∣ n then (1:ℝ) else 0) = ((N/p:ℕ):ℝ) := by
  rw [sum_boole,Nat.Ioc_filter_dvd_card_eq_div]

theorem nOmegaFirst (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (N : ℕ) :
    (N:ℝ)*nMean S - S.card ≤ ∑ n ∈ Ioc 0 N, nOmega S n := by
  unfold nMean
  have hconst : (∑ _p ∈ S, (1:ℝ)) = S.card := by simp
  rw [mul_sum,←hconst]
  simp_rw [nOmegaExpand]
  rw [sum_comm,←sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  rw [dvdWeightSum,←div_eq_mul_inv]
  have h := (Nat.div_lt_iff_lt_mul (hS p hp).pos).mp (Nat.lt_succ_self (N/p))
  have hr : (N:ℝ) < (((N/p:ℕ):ℝ)+1)*(p:ℝ) := by exact_mod_cast h
  linarith [(div_lt_iff₀ (by exact_mod_cast (hS p hp).pos : 0 < (p:ℝ))).mpr hr]

theorem dvdTwoWeightSum (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Ioc 0 N, if p ∣ n ∧ q ∣ n then (1:ℝ) else 0) ≤
      ((N:ℝ)/p)/q + if p=q then (N:ℝ)/p else 0 := by
  by_cases he : p=q
  · subst q
    simp only [and_self,ite_true]
    rw [dvdWeightSum]
    exact (Nat.cast_div_le : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ)).trans (by linarith [show 0 ≤ ((N:ℝ)/p)/p by positivity])
  · have hh (n : ℕ) : (p ∣ n ∧ q ∣ n) ↔ p*q ∣ n :=
      ⟨fun ⟨h₁,h₂⟩ => ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd h₁ h₂,
        fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩⟩
    simp_rw [hh,dvdWeightSum,if_neg he,add_zero,div_div]
    simpa only [Nat.cast_mul] using (Nat.cast_div_le : ((N/(p*q):ℕ):ℝ) ≤ (N:ℝ)/((p*q:ℕ):ℝ))

theorem nOmegaSecond (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (nOmega S n)^2) ≤ N * (nMean S)^2 + N * nMean S := by
  have heq : (∑ n ∈ Ioc 0 N, (nOmega S n)^2) =
      ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ Ioc 0 N, if p ∣ n ∧ q ∣ n then (1:ℝ) else 0 := by
    have hh (n : ℕ) : (nOmega S n)^2 =
        ∑ p ∈ S, ∑ q ∈ S, if p ∣ n ∧ q ∣ n then (1:ℝ) else 0 := by
      rw [nOmegaExpand,pow_two,sum_mul]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hp',hq']
    simp only [hh]
    rw [sum_comm]
    exact sum_congr rfl fun p hp => sum_comm
  rw [heq]
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (((N:ℝ)/p)/q + if p=q then (N:ℝ)/p else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => dvdTwoWeightSum N p q (hS p hp) (hS q hq)
    _ = _ := by
      unfold nMean
      simp only [sum_add_distrib,div_eq_mul_inv,←mul_sum,
        Finset.sum_ite_eq]
      have hsum : (∑ p ∈ S, (N:ℝ) * (p:ℝ)⁻¹ * ∑ q ∈ S, (q:ℝ)⁻¹) =
          (N:ℝ) * (∑ q ∈ S, (q:ℝ)⁻¹)^2 := by rw [←sum_mul,←mul_sum]; ring
      rw [hsum]
      congr 1
      refine (sum_congr rfl fun p hp => ?_).trans (by rw [mul_sum])
      simp [hp]

theorem nOmegaVariance (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (nOmega S n - nMean S)^2) ≤ N*nMean S + 2*nMean S*S.card := by
  have heq : (∑ n ∈ Ioc 0 N, (nOmega S n - nMean S)^2) =
      (∑ n ∈ Ioc 0 N, (nOmega S n)^2) - 2*nMean S*(∑ n ∈ Ioc 0 N, nOmega S n) + N*(nMean S)^2 := by
    have hh : ∀ n : ℕ, (nOmega S n - nMean S)^2 =
        (nOmega S n)^2 - 2*nMean S*nOmega S n + (nMean S)^2 := fun n => by ring
    simp only [hh,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  rw [heq]
  have hL := nOmegaFirst S hS N
  have hU := nOmegaSecond S hS N
  have hM : 0 ≤ nMean S := sum_nonneg fun p _ => by positivity
  have h := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2*nMean S)
  linarith

theorem roughVariance (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (N : ℕ) (hν : 0 < nMean S) :
    (((Ioc 0 N).filter ((wheel S).Coprime ·)).card : ℝ) ≤
      (N + 2*(S.card:ℝ)) / nMean S := by
  apply (le_div_iff₀ hν).mpr
  apply (mul_le_mul_iff_right₀ hν).mp
  have hr (n : ℕ) (hn : (wheel S).Coprime n) : nOmega S n = 0 := by
    have hh := (wheelCoprime hS n).mp hn
    rw [nOmegaExpand]
    exact sum_eq_zero fun q hq => if_neg (hh q hq)
  rw [mul_comm (nMean S) (N + 2*(S.card:ℝ))]
  calc
    _ = ∑ n ∈ (Ioc 0 N).filter ((wheel S).Coprime ·), (nOmega S n - nMean S)^2 := by
      have hh := sum_congr (s₁:=(Ioc 0 N).filter ((wheel S).Coprime ·)) rfl
        (fun n hn => congrArg (fun x => (x-nMean S)^2) (hr n (mem_filter.mp hn).2))
      rw [hh]
      simp only [zero_sub,neg_sq,sum_const,nsmul_eq_mul]
      ring
    _ ≤ ∑ n ∈ Ioc 0 N, (nOmega S n - nMean S)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (N + 2*(S.card:ℝ))*nMean S := (nOmegaVariance S hS N).trans_eq (by ring)


theorem rareCardVariance (S E : Finset ℕ) (N : ℕ) (hS : ∀ q ∈ S, q.Prime)
    (hE : E ⊆ Ioc 0 N) (hν : 0 < nMean S) :
    ((roughOrSquare S E).card : ℝ) ≤
      (N + 2*(S.card:ℝ)) / nMean S + N * ∑ q ∈ S, (1:ℝ)/(q:ℝ)^2 := by
  let A := E.filter ((wheel S).Coprime ·)
  let B := S.biUnion (fun q => E.filter (q^2 ∣ ·))
  have heq : roughOrSquare S E = A ∪ B := by
    ext n
    simp only [roughOrSquare,A,B,mem_filter,mem_union,mem_biUnion]
    aesop
  rw [heq]
  have hA : (A.card:ℝ) ≤ (N + 2*(S.card:ℝ)) / nMean S :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hE))).trans (roughVariance S hS N hν)
  have he' : E ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (hE hn)
    exact mem_Icc.mpr ⟨hl,hu⟩
  apply (Nat.cast_le.mpr (card_union_le A B)).trans
  push_cast
  refine add_le_add hA ?_
  apply (Nat.cast_le.mpr (card_biUnion_le : B.card ≤ ∑ q ∈ S, (E.filter (q^2 ∣ ·)).card)).trans
  push_cast
  rw [mul_sum]
  exact sum_le_sum (fun q _ => (divisorCofactorCount E N (q^2) he').trans_eq (by push_cast; ring))


def scaleSet (K t : ℕ) := (32^(2^K*t)).primesLE \ (32^t).primesLE

theorem widePrimeBand (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, (K:ℝ)/20 ≤ nMean (scaleSet K t) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (manyBandsSum 1 (by decide))
  filter_upwards [eventually_ge_atTop (A:ℕ)] with t ht
  let f (i : ℕ) := recipPrimes (32^(2^i*t))
  have h₁ (i : ℕ) : 1/20 ≤ f (i+1)-f i := by
    have hg : (1:ℕ) ≤ 2^i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    have h₀ := hA (2^i*t) (ht.trans (by simpa using Nat.mul_le_mul_right t hg))
    unfold f
    rw [_root_.pow_succ']
    norm_num at h₀ ⊢
    simpa [Nat.mul_assoc] using h₀
  have hh : (∑ _i ∈ range K, (1/20:ℝ)) ≤ ∑ i ∈ range K, (f (i+1)-f i) :=
    sum_le_sum fun i _ => h₁ i
  rw [sum_range_sub,sum_const,nsmul_eq_mul,card_range] at hh
  have hle : t ≤ 2^K*t := by
    have h : (1:ℕ) ≤ 2^K := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    simpa using Nat.mul_le_mul_right t h
  have hle' : (32:ℕ)^t ≤ 32^(2^K*t) := Nat.pow_le_pow_right (by decide) hle
  unfold nMean scaleSet
  rw [←recipPrimes_sub hle']
  simpa [f,div_eq_mul_inv] using hh

theorem wideRare (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ X : ℕ, 32^(2^K*t) ≤ X →
      ∀ E : Finset ℕ, E ⊆ W X →
        ((roughOrSquare (scaleSet K t) E).card : ℝ) ≤ δ * X := by
  obtain ⟨K,hK⟩ := exists_nat_ge (320/δ)
  obtain ⟨A,hA⟩ := primeSquareTail (δ/8) (by positivity)
  have htend := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (32:ℕ) by decide)
  refine ⟨K,?_⟩
  filter_upwards [widePrimeBand K,htend.eventually_ge_atTop A] with t ht htA
  intro X hx E he
  let S := scaleSet K t
  have hp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hA' : ∀ p ∈ S, A ≤ p := by
    intro p hp'
    have hbad := (mem_sdiff.mp hp').2
    have hh : 32^t < p := by by_contra! h; exact hbad (Nat.mem_primesLE.mpr ⟨h,hp p hp'⟩)
    exact htA.trans hh.le
  have hν : 16/δ ≤ nMean S := by
    apply le_trans ?_ ht
    have hh := div_le_div_of_nonneg_right hK (show (0:ℝ) ≤ 20 by norm_num)
    calc 16/δ = (320/δ)/20 := by ring
         _ ≤ (K:ℝ)/20 := hh
  have hn : 0 < nMean S := (by positivity : 0 < 16/δ).trans_le hν
  have hX : 0 < X := (pow_pos (by decide : 0 < (32:ℕ)) _).trans_le hx
  have hc : S.card ≤ X := by
    have hsub : S ⊆ Ioc 0 X := by
      intro q hq
      exact mem_Ioc.mpr ⟨(hp q hq).pos,(Nat.mem_primesLE.mp (mem_sdiff.mp hq).1).1.trans hx⟩
    simpa using card_le_card hsub
  have he' : E ⊆ Ioc 0 (4*X) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (he hn)
    exact mem_Ioc.mpr ⟨by omega,hu.le⟩
  have hC : (S.card:ℝ) ≤ X := by exact_mod_cast hc
  have hS := hA S hA'
  apply (rareCardVariance S E (4*X) hp he' hn).trans
  push_cast
  have hI : (4*(X:ℝ) + 2*(S.card:ℝ)) / nMean S ≤ δ/2 * X := by
    have hp : 16 ≤ nMean S * δ := (div_le_iff₀ hd).mp hν
    have hx' : 0 ≤ (X:ℝ) := by positivity
    apply (div_le_iff₀ hn).mpr
    have hh := mul_le_mul_of_nonneg_right hp hx'
    nlinarith only [hh,hC,hx']
  have hJ : 4*(X:ℝ) * (∑ q ∈ S, (1:ℝ)/(q:ℝ)^2) ≤ δ/2*X :=
    (mul_le_mul_of_nonneg_left hS.le (by positivity)).trans_eq (by ring)
  linarith

end GP1201
end

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate Real
namespace GP1201

def vdPad (A B : ℤ) (H : ℕ) := Ico (A-(H:ℤ)) B
def vdExt (A B : ℤ) (z : ℤ → ℂ) (n : ℤ) := if n ∈ Ico A B then z n else 0
def vdShift (A B : ℤ) (z : ℤ → ℂ) (d : ℤ) :=
  ∑ r ∈ Ico A (B-d), z (r+d) * conj (z r)
def vdCross (A B : ℤ) (z : ℤ → ℂ) (H h k : ℕ) :=
  ∑ n ∈ vdPad A B H, vdExt A B z (n+k) * conj (vdExt A B z (n+h))

theorem vdShiftSum (A B : ℤ) (z : ℤ → ℂ) (H h : ℕ) (hh : h < H) :
    (∑ n ∈ vdPad A B H, vdExt A B z (n+h)) = ∑ n ∈ Ico A B, z n := by
  unfold vdExt
  rw [←sum_filter]
  apply sum_bij (fun n _ => n+(h:ℤ))
  · exact fun n hn => (mem_filter.mp hn).2
  · intro a ha b hb he
    omega
  · intro r hr
    obtain ⟨hl,hu⟩ := mem_Ico.mp hr
    refine ⟨r-(h:ℤ),mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    simpa using hr
  · intro n hn
    rfl

theorem vdCrossOfLE (A B : ℤ) (z : ℤ → ℂ) (H h k : ℕ) (_hh : h < H) (hk : k < H)
    (hle : h ≤ k) :
    vdCross A B z H h k = vdShift A B z ((k:ℤ)-h) := by
  let f (n : ℤ) := z (n+k) * conj (z (n+h))
  let C := (vdPad A B H).filter (fun n => n+(h:ℤ) ∈ Ico A B ∧ n+(k:ℤ) ∈ Ico A B)
  have heq : vdCross A B z H h k = ∑ n ∈ C, f n := by
    unfold vdCross C
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    unfold vdExt f
    by_cases h₁ : n+(h:ℤ) ∈ Ico A B <;> by_cases h₂ : n+(k:ℤ) ∈ Ico A B <;> simp [h₁,h₂]
  rw [heq]
  unfold vdShift
  apply sum_bij (fun n _ => n+(h:ℤ))
  · intro n hn
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hn
    have h₁' := mem_Ico.mp h₁
    have h₂' := mem_Ico.mp h₂
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro l hl m hm h
    omega
  · intro r hr
    have hr' := mem_Ico.mp hr
    refine ⟨r-(h:ℤ),mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  · intro n hn
    unfold f
    congr 2
    omega

theorem vdCrossConj (A B : ℤ) (z : ℤ → ℂ) (H h k : ℕ) :
    vdCross A B z H k h = conj (vdCross A B z H h k) := by
  unfold vdCross
  rw [map_sum]
  apply sum_congr rfl
  intro n hn
  simp only [map_mul,Complex.conj_conj]
  ring

theorem vdCrossNorm (A B : ℤ) (z : ℤ → ℂ) (H h k : ℕ) (hh : h < H) (hk : k < H) :
    ‖vdCross A B z H h k‖ = ‖vdShift A B z (((k:ℤ)-h).natAbs:ℤ)‖ := by
  rcases le_total h k with hl|hl
  · rw [vdCrossOfLE A B z H h k hh hk hl,Int.natCast_natAbs,abs_of_nonneg (by omega)]
  · rw [vdCrossConj A B z H k h,Complex.norm_conj,vdCrossOfLE A B z H k h hk hh hl,
      Int.natCast_natAbs,abs_of_nonpos (by omega)]
    simp only [neg_sub]
end GP1201


namespace GP1201

theorem vdExpand (A B : ℤ) (z : ℤ → ℂ) (H : ℕ) :
    (∑ n ∈ vdPad A B H, ‖∑ h ∈ range H, vdExt A B z (n+h)‖^2) =
      ∑ h ∈ range H, ∑ k ∈ range H, (vdCross A B z H h k).re := by
  have hh (n : ℤ) : ‖∑ h ∈ range H, vdExt A B z (n+h)‖^2 =
      ∑ h ∈ range H, ∑ k ∈ range H,
        (vdExt A B z (n+k) * conj (vdExt A B z (n+h))).re := by
    have hc : ((‖∑ h ∈ range H, vdExt A B z (n+h)‖^2 : ℝ):ℂ) =
        ∑ h ∈ range H, ∑ k ∈ range H, vdExt A B z (n+k) * conj (vdExt A B z (n+h)) := by
      rw [Complex.sq_norm,←Complex.mul_conj,map_sum,mul_sum]
      apply sum_congr rfl
      intro h hh
      rw [sum_mul]
    simpa only [Complex.ofReal_re,Complex.re_sum] using congrArg Complex.re hc
  simp only [hh,vdCross,Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun h hh => sum_comm

theorem vdCauchy (A B : ℤ) (z : ℤ → ℂ) (H : ℕ) :
    (H:ℝ)^2 * ‖∑ n ∈ Ico A B, z n‖^2 ≤
      ((vdPad A B H).card:ℝ) * ∑ h ∈ range H, ∑ k ∈ range H,
        ‖vdShift A B z (((k:ℤ)-h).natAbs:ℤ)‖ := by
  let G (n : ℤ) := ∑ h ∈ range H, vdExt A B z (n+h)
  have heq : ∑ n ∈ vdPad A B H, G n = (H:ℂ)*(∑ n ∈ Ico A B, z n) := by
    unfold G
    rw [sum_comm]
    have hh : ∀ h ∈ range H, (∑ n ∈ vdPad A B H, vdExt A B z (n+h)) = ∑ n ∈ Ico A B, z n :=
      fun h hh => vdShiftSum A B z H h (mem_range.mp hh)
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_range]
  have hc : ‖∑ n ∈ vdPad A B H, G n‖^2 ≤
        ((vdPad A B H).card:ℝ) * (∑ n ∈ vdPad A B H, ‖G n‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq (vdPad A B H) (fun _ => (1:ℝ)) (fun n => ‖G n‖)
  rw [heq,norm_mul,Complex.norm_natCast,mul_pow] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold G
  rw [vdExpand]
  apply sum_le_sum
  intro h hh
  apply sum_le_sum
  intro k hk
  exact (Complex.re_le_norm _).trans_eq (vdCrossNorm A B z H h k (mem_range.mp hh) (mem_range.mp hk))

theorem vdShiftSingle (A B : ℤ) (z : ℤ → ℂ) (d : ℤ) (hd : 0 ≤ d)
    (hu : ∀ n ∈ Ico A B, ‖z n‖ ≤ 1) :
    ‖vdShift A B z d‖ ≤ ((Ico A B).card:ℝ) := by
  unfold vdShift
  apply (norm_sum_le _ _).trans
  have hx : ∀ n ∈ Ico A (B-d), n ∈ Ico A B ∧ n+d ∈ Ico A B := by
    intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨mem_Ico.mpr ⟨hl,by omega⟩,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun n hn => ?_)).trans
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun n hn => (hx n hn).1)
  · rw [norm_mul,Complex.norm_conj]
    simpa using mul_le_mul (hu _ (hx n hn).2) (hu _ (hx n hn).1) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

end GP1201


namespace GP1201

theorem vdBadCard (H h D : ℕ) :
    ((range H).filter (fun k : ℕ => ((k:ℤ)-(h:ℤ)).natAbs < D)).card ≤ 2*D := by
  let C := (range H).filter (fun k : ℕ => ((k:ℤ)-(h:ℤ)).natAbs < D)
  have he : (Ico ((h:ℤ)-D) ((h:ℤ)+D)).card = 2*D := by rw [Int.card_Ico]; omega
  rw [←he]
  refine card_le_card_of_injOn (fun k : ℕ => (k:ℤ)) ?_ ?_
  · intro k hk
    have hh := (mem_filter.mp (mem_coe.mp hk)).2
    have hh' : |(k:ℤ)-h| < (D:ℤ) := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast hh
    exact mem_coe.mpr (mem_Ico.mpr ⟨by linarith [(abs_lt.mp hh').1],by linarith [(abs_lt.mp hh').2]⟩)
  · intro i hi j hj h
    change (i:ℤ) = (j:ℤ) at h
    exact_mod_cast h

theorem vdStep (A B : ℤ) (z : ℤ → ℂ) (N H D : ℕ) (hH : 0 < H)
    (hu : ∀ n ∈ Ico A B, ‖z n‖ ≤ 1) (hN : (Ico A B).card ≤ N)
    (R : ℝ) (hR : 0 ≤ R) (hc : ∀ d : ℕ, D ≤ d → d < H → ‖vdShift A B z d‖ ≤ R) :
    ‖∑ n ∈ Ico A B, z n‖^2 ≤ ((N:ℝ)+H) * (2*(D:ℝ)*N/H+R) := by
  have hPad : ((vdPad A B H).card:ℝ) ≤ (N:ℝ)+H := by
    have h : (vdPad A B H).card ≤ N+H := by
      unfold vdPad
      rw [Int.card_Ico]
      rw [Int.card_Ico] at hN
      omega
    exact_mod_cast h
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hs : (∑ h ∈ range H, ∑ k ∈ range H,
      ‖vdShift A B z (((k:ℤ)-h).natAbs:ℤ)‖) ≤ H*(2*(D:ℝ)*N+(H:ℝ)*R) := by
    have he : (∑ _h ∈ range H, (2*(D:ℝ)*N+(H:ℝ)*R)) = H*(2*(D:ℝ)*N+(H:ℝ)*R) := by simp [nsmul_eq_mul,mul_add]
    rw [←he]
    apply sum_le_sum
    intro h hh
    have hh' := mem_range.mp hh
    let bad := fun k : ℕ => ((k:ℤ)-h).natAbs < D
    let f := fun k : ℕ => ‖vdShift A B z (((k:ℤ)-h).natAbs:ℤ)‖
    have hBad : (∑ k ∈ (range H).filter bad, f k) ≤ 2*(D:ℝ)*N := by
      apply (sum_le_sum (g:=fun _ => (N:ℝ)) (fun k hk =>
        (vdShiftSingle A B z _ (by positivity) hu).trans (by exact_mod_cast hN))).trans
      rw [sum_const,nsmul_eq_mul]
      have hhB : ((range H).filter bad).card ≤ 2*D := vdBadCard H h D
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhB) (by positivity)
    have hGood : (∑ k ∈ (range H).filter (fun k => ¬bad k), f k) ≤ (H:ℝ)*R := by
      apply (sum_le_sum (g:=fun _ => R) (fun k hk => ?_)).trans
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_filter_le _ _).trans_eq (card_range H)) hR
      · obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
        have h₁' := mem_range.mp h₁
        have hl : ((k:ℤ)-h).natAbs < H := by
          have ha : |(k:ℤ)-h| < (H:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
          rw [←Int.natCast_natAbs] at ha
          exact_mod_cast ha
        exact hc _ (Nat.le_of_not_gt h₂) hl
    have hs := sum_filter_add_sum_filter_not (range H) bad f
    change ∑ k ∈ range H, f k ≤ _
    rw [←hs]
    exact add_le_add hBad hGood
  have hC := vdCauchy A B z H
  have hSum : 0 ≤ ∑ h ∈ range H, ∑ k ∈ range H,
        ‖vdShift A B z (((k:ℤ)-h).natAbs:ℤ)‖ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have h := hC.trans (mul_le_mul hPad hs hSum (by positivity : 0 ≤ (N:ℝ)+H))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (H:ℝ)^2)).mp
  calc
    _ = (H:ℝ)^2 * ‖∑ n ∈ Ico A B, z n‖^2 := by ring
    _ ≤ _ := h.trans_eq (by field_simp)

end GP1201


namespace GP1201
def vdPhaseSum (A B : ℤ) (F : ℤ → ℝ) : ℂ := ∑ n ∈ Ico A B, ph (F n)
def vdDiff (d : ℤ) (F : ℤ → ℝ) (n : ℤ) := F (n+d)-F n
def vdDiffSeq : List ℕ → (ℤ → ℝ) → (ℤ → ℝ)
  | [], F => F
  | d::l, F => vdDiffSeq l (vdDiff d F)
def vdShiftTot : List ℕ → ℤ
  | [] => 0
  | d::l => (d:ℤ)+vdShiftTot l

theorem phConj (x : ℝ) : conj (ph x) = ph (-x) := by
  unfold ph
  rw [←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  congr 1
  ring

theorem phDifference (x y : ℝ) : ph x * conj (ph y) = ph (x-y) := by
  rw [phConj]
  unfold ph
  rw [←Complex.exp_add]
  push_cast
  congr 1
  ring

theorem vdPhaseCorr (A B : ℤ) (F : ℤ → ℝ) (d : ℤ) :
    vdShift A B (fun n => ph (F n)) d = vdPhaseSum A (B-d) (vdDiff d F) := by
  simp only [vdShift,vdPhaseSum,vdDiff,phDifference]

def vdRootBudget (N H D : ℕ) (R : ℝ) : ℕ → ℝ
  | 0 => R
  | r+1 => Real.sqrt (((N:ℝ)+H) * (2*(D:ℝ)*N/H+vdRootBudget N H D R r))

theorem vdRootNonneg (N H D : ℕ) (R : ℝ) (hR : 0 ≤ R) (r : ℕ) :
    0 ≤ vdRootBudget N H D R r := by
  cases r
  · exact hR
  · exact Real.sqrt_nonneg _

theorem vdIter (A B : ℤ) (F : ℤ → ℝ) (N H D r : ℕ) (hH : 0 < H)
    (hN : (Ico A B).card ≤ N) (R : ℝ) (hR : 0 ≤ R)
    (hLeaf : ∀ l : List ℕ, l.length = r → (∀ d ∈ l, D ≤ d ∧ d < H) →
      ‖vdPhaseSum A (B-vdShiftTot l) (vdDiffSeq l F)‖ ≤ R) :
    ‖vdPhaseSum A B F‖ ≤ vdRootBudget N H D R r := by
  induction r generalizing B F with
  | zero =>
    simpa [vdRootBudget,vdDiffSeq,vdShiftTot] using
      hLeaf [] rfl (fun d hd => (List.not_mem_nil hd).elim)
  | succ r ih =>
    have hCorr (d : ℕ) (hD : D ≤ d) (hd : d < H) :
        ‖vdShift A B (fun n => ph (F n)) (d:ℤ)‖ ≤ vdRootBudget N H D R r := by
      rw [vdPhaseCorr]
      have hN' : (Ico A (B-(d:ℤ))).card ≤ N := by
        apply (card_le_card ?_).trans hN
        intro n hn
        obtain ⟨hl,hu⟩ := mem_Ico.mp hn
        exact mem_Ico.mpr ⟨hl,by omega⟩
      apply ih (B-(d:ℤ)) (vdDiff d F) hN'
      intro l hl hg
      have hh := hLeaf (d::l) (by simp [hl]) (fun e he => by
        rcases List.mem_cons.mp he with h|h
        · exact h ▸ ⟨hD,hd⟩
        · exact hg e h)
      simpa only [vdDiffSeq,vdShiftTot,sub_add_eq_sub_sub] using hh
    have hu : ∀ n ∈ Ico A B, ‖ph (F n)‖ ≤ (1:ℝ) := fun n _ => by
      unfold ph
      rw [Complex.norm_exp_I_mul_ofReal]
    have h := vdStep A B (fun n => ph (F n)) N H D hH hu hN
      (vdRootBudget N H D R r) (vdRootNonneg N H D R hR r) hCorr
    unfold vdPhaseSum
    rw [vdRootBudget]
    exact (Real.le_sqrt (norm_nonneg _) (by positivity [vdRootNonneg N H D R hR r])).mpr h

end GP1201


namespace GP1201

def vdLogDer : ℕ → ℝ → ℝ
  | 0, x => Real.log x
  | r+1, x => (-1:ℝ)^r * r.factorial * (x^(r+1))⁻¹

theorem vdLogHasDeriv (r : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (vdLogDer r) (vdLogDer (r+1) x) x := by
  cases r with
  | zero =>
    change HasDerivAt Real.log (vdLogDer (0+1) x) x
    simpa [vdLogDer,one_div] using Real.hasDerivAt_log hx.ne'
  | succ r =>
    let C : ℝ := (-1:ℝ)^r * r.factorial
    have hh : HasDerivAt (fun y : ℝ => C * (y^(r+1))⁻¹)
        (C * (-(↑(r+1 : ℕ) * x^r)/(x^(r+1))^2)) x := by
      simpa only [id_eq,Pi.pow_apply,Pi.inv_apply,Nat.add_sub_cancel,mul_one] using
        ((((hasDerivAt_id x).pow (r+1)).inv (show (id x)^(r+1) ≠ 0 by positivity)).const_mul C)
    have he : vdLogDer (r+1+1) x = C * (-(↑(r+1 : ℕ) * x^r)/(x^(r+1))^2) := by
      unfold vdLogDer C
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp
    change HasDerivAt (fun y : ℝ => C * (y^(r+1))⁻¹) (vdLogDer (r+1+1) x) x
    rwa [he]

def vdRD : List ℝ → (ℝ → ℝ) → (ℝ → ℝ)
  | [], F => F
  | d::l, F => fun x => vdRD l F (x+d) - vdRD l F x

theorem vdRDLogDeriv (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (r : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (vdRD l (vdLogDer r)) (vdRD l (vdLogDer (r+1)) x) x := by
  induction l generalizing x with
  | nil => exact vdLogHasDeriv r x hx
  | cons h l ih =>
    have hh : 0 ≤ h := hl h List.mem_cons_self
    have htail : ∀ h' ∈ l, 0 ≤ h' := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have h₁ := ih htail (x+h) (by linarith)
    have h₂ := ih htail x hx
    have h₁' := h₁.comp x ((hasDerivAt_id x).add_const h)
    have hh' : HasDerivAt (fun y : ℝ => vdRD l (vdLogDer r) (y+h)) (vdRD l (vdLogDer (r+1)) (x+h)) x := by
      convert h₁' using 1 <;> first | rfl | simp
    change HasDerivAt (fun y => vdRD l (vdLogDer r) (y+h)-vdRD l (vdLogDer r) y)
      (vdRD l (vdLogDer (r+1)) (x+h)-vdRD l (vdLogDer (r+1)) x) x
    exact hh'.sub h₂

theorem vdRDLogMean (l : List ℝ) (hl : ∀ h ∈ l, 0 ≤ h) (r : ℕ) (x : ℝ) (hx : 0 < x) :
    ∃ c ∈ Set.Icc x (x+l.sum), vdRD l (vdLogDer r) x = l.prod * vdLogDer (r+l.length) c := by
  induction l generalizing r x with
  | nil => exact ⟨x,by simp,by simp [vdRD]⟩
  | cons h l ih =>
    have hh : 0 ≤ h := hl h List.mem_cons_self
    have htail : ∀ h' ∈ l, 0 ≤ h' := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rcases eq_or_lt_of_le hh with hh'|hh'
    · subst h
      refine ⟨x,Set.mem_Icc.mpr ⟨le_rfl,?_⟩,by simp [vdRD]⟩
      have hsum : 0 ≤ l.sum := List.sum_nonneg htail
      simpa using hsum
    let g := vdRD l (vdLogDer r)
    let g' := vdRD l (vdLogDer (r+1))
    have hg : ContinuousOn g (Set.Icc x (x+h)) := fun y hy =>
      (vdRDLogDeriv l htail r y (hx.trans_le hy.1)).continuousAt.continuousWithinAt
    have hg' : ∀ y ∈ Set.Ioo x (x+h), HasDerivAt g (g' y) y := fun y hy =>
      vdRDLogDeriv l htail r y (hx.trans hy.1)
    obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x < x+h) hg hg'
    have hY : g (x+h) - g x = h * g' y := by
      have hz := (eq_div_iff (by linarith : x+h-x ≠ 0)).mp hy'
      linarith [hz,show g' y * (x+h-x) = h * g' y by ring]
    obtain ⟨c,hc,hcz⟩ := ih htail (r+1) y (hx.trans hy.1)
    refine ⟨c,Set.mem_Icc.mpr ⟨hy.1.le.trans hc.1,?_⟩,?_⟩
    · simp only [List.sum_cons]
      linarith [hc.2,hy.2]
    · change g (x+h) - g x = _
      rw [hY]
      unfold g'
      rw [hcz,List.length_cons,List.prod_cons,show r+(l.length+1) = r+1+l.length by omega]
      ring

theorem vdRDTranslate (l : List ℝ) (F : ℝ → ℝ) (d x : ℝ) :
    vdRD l (fun y => F (y+d)-F y) x = vdRD l F (x+d)-vdRD l F x := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih =>
    simp only [vdRD,ih]
    rw [add_right_comm x h d]
    ring

theorem vdRDScale (l : List ℝ) (F : ℝ → ℝ) (t x : ℝ) :
    vdRD l (fun y => t * F y) x = t * vdRD l F x := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih => simp only [vdRD,ih,mul_sub]

theorem vdDiffReal (l : List ℕ) (F : ℝ → ℝ) (n : ℤ) :
    vdDiffSeq l (fun n => F (n:ℝ)) n = vdRD (l.map (fun d : ℕ => (d:ℝ))) F (n:ℝ) := by
  induction l generalizing F n with
  | nil => rfl
  | cons d l ih =>
    change vdDiffSeq l (fun n : ℤ => F ((n+(d:ℤ):ℤ):ℝ)-F (n:ℝ)) n = _
    simp only [Int.cast_add,Int.cast_natCast,List.map_cons,vdRD]
    rw [←vdRDTranslate]
    exact ih (fun y : ℝ => F (y+(d:ℝ))-F y) n
    
theorem vdShiftTotCast (l : List ℕ) :
    ((vdShiftTot l:ℤ):ℝ) = (l.map (fun d : ℕ => (d:ℝ))).sum := by
  induction l with
  | nil => simp [vdShiftTot]
  | cons d l ih => simp only [vdShiftTot,Int.cast_add,Int.cast_natCast,ih,List.map_cons,List.sum_cons]

end GP1201


namespace GP1201

def vdJ (F : ℕ → ℝ) (i : ℕ) := F (i+1)-F i
def vdDen (F : ℕ → ℝ) (i : ℕ) := ph (vdJ F i)-1
def vdInv (F : ℕ → ℝ) (i : ℕ) := (vdDen F i)⁻¹

theorem vdGuard (F : ℕ → ℝ) (i : ℕ) (u v : ℝ) (hu : 0 < u) (hv : v ≤ 1/2)
    (hj : u ≤ vdJ F i ∧ vdJ F i ≤ v) : vdDen F i ≠ 0 ∧ ‖vdInv F i‖ ≤ 2/u := by
  have ha : 0 < vdJ F i := hu.trans_le hj.1
  have hh := phLower (vdJ F i) (by rw [abs_of_pos ha]; exact hj.2.trans hv)
  rw [abs_of_pos ha] at hh
  have hb : u/2 ≤ ‖vdDen F i‖ := by unfold vdDen; linarith
  have hc : 0 < ‖vdDen F i‖ := (by positivity : 0 < u/2).trans_le hb
  refine ⟨norm_pos_iff.mp hc,?_⟩
  unfold vdInv
  rw [norm_inv, ←one_div]
  simpa only [one_div_div,mul_one] using one_div_le_one_div_of_le (show 0 < u/2 by positivity) hb

theorem vdInvVar (F : ℕ → ℝ) (k : ℕ) (u v : ℝ) (hu : 0 < u) (hv : v ≤ 1/2)
    (hk : 0 < k) (hJ : ∀ i < k, u ≤ vdJ F i ∧ vdJ F i ≤ v)
    (hM : ∀ i : ℕ, i+1 < k → vdJ F (i+1) ≤ vdJ F i) :
    (∑ i ∈ range (k-1), ‖vdInv F (i+1)-vdInv F i‖) ≤ 4*v/u^2 := by
  calc
    _ ≤ ∑ i ∈ range (k-1), (2/u)^2*(vdJ F i-vdJ F (i+1)) := by
      apply sum_le_sum
      intro i hi
      have hh := mem_range.mp hi
      obtain ⟨ha,hb⟩ := vdGuard F i u v hu hv (hJ i (by omega))
      obtain ⟨hc,hd⟩ := vdGuard F (i+1) u v hu hv (hJ (i+1) (by omega))
      have hM' := hM i (by omega)
      have hd' : ‖vdDen F i-vdDen F (i+1)‖ ≤ vdJ F i-vdJ F (i+1) := by
        unfold vdDen
        rw [sub_sub_sub_cancel_right]
        exact (phLip _ _).trans_eq (abs_of_nonneg (by linarith))
      unfold vdInv
      rw [inv_sub_inv' hc ha,norm_mul,norm_mul]
      change ‖vdInv F (i+1)‖ * _ * ‖vdInv F i‖ ≤ _
      apply (mul_le_mul (mul_le_mul hd hd' (norm_nonneg _) (by positivity)) hb
        (norm_nonneg _) (by positivity [sub_nonneg.mpr hM'])).trans_eq
      ring
    _ ≤ _ := by
      rw [←mul_sum,sum_range_sub']
      have hA := (hJ 0 hk).2
      have hB := (hJ (k-1) (by omega)).1
      apply (mul_le_mul_of_nonneg_left (show vdJ F 0-vdJ F (k-1) ≤ v by linarith) (by positivity)).trans_eq
      ring

theorem vdJumpIdentity (F : ℕ → ℝ) (i : ℕ) (h : vdDen F i ≠ 0) :
    vdInv F i * (ph (F (i+1)) - ph (F i)) = ph (F i) := by
  have he : ph (F (i+1)) - ph (F i) = vdDen F i * ph (F i) := by
    unfold vdDen vdJ ph
    rw [sub_mul,one_mul,←Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he,vdInv,inv_mul_cancel_left₀ h]

theorem vdFirstNat (F : ℕ → ℝ) (k : ℕ) (u v : ℝ) (hu : 0 < u) (hv : v ≤ 1/2) (hk : 0 < k)
    (hJ : ∀ i < k, u ≤ vdJ F i ∧ vdJ F i ≤ v)
    (hM : ∀ i : ℕ, i+1 < k → vdJ F (i+1) ≤ vdJ F i) :
    ‖∑ n ∈ range k, ph (F n)‖ ≤ 4/u + 8*v/u^2 := by
  let f := vdInv F
  let g (i : ℕ) := ph (F (i+1))-ph (F i)
  have hg (j : ℕ) : ‖∑ i ∈ range j, g i‖ ≤ 2 := by
    unfold g
    rw [sum_range_sub (fun n : ℕ => ph (F n)) j]
    apply (norm_sub_le _ _).trans
    unfold ph
    rw [Complex.norm_exp_I_mul_ofReal,Complex.norm_exp_I_mul_ofReal]
    norm_num
  have he : (∑ n ∈ range k, ph (F n)) = ∑ n ∈ range k, f n • g n := by
    apply sum_congr rfl
    intro i hi
    rw [smul_eq_mul]
    exact (vdJumpIdentity F i (vdGuard F i u v hu hv (hJ i (mem_range.mp hi))).1).symm
  rw [he,sum_range_by_parts]
  apply (norm_sub_le _ _).trans
  have h1 : ‖f (k-1) • ∑ i ∈ range k, g i‖ ≤ 2/u * 2 := by
    rw [norm_smul]
    exact mul_le_mul (vdGuard F (k-1) u v hu hv (hJ (k-1) (by omega))).2 (hg _) (norm_nonneg _) (by positivity)
  have h2 : ‖∑ i ∈ range (k-1), (f (i+1)-f i) • ∑ j ∈ range (i+1), g j‖ ≤ 4*v/u^2 * 2 := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (vdInvVar F k u v hu hv hk hJ hM) (by norm_num : (0:ℝ) ≤ 2))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
  apply (add_le_add h1 h2).trans_eq
  ring

theorem vdFirstInt (A B : ℤ) (F : ℤ → ℝ) (u v : ℝ) (hu : 0 < u) (hv : v ≤ 1/2)
    (hv' : 0 ≤ v)
    (hJ : ∀ n ∈ Ico A B, u ≤ F (n+1)-F n ∧ F (n+1)-F n ≤ v)
    (hM : ∀ n, A ≤ n → n+1 < B → F (n+2)-F (n+1) ≤ F (n+1)-F n) :
    ‖vdPhaseSum A B F‖ ≤ 4/u+8*v/u^2 := by
  by_cases hab : A < B
  · let k := (B-A).toNat
    let G (i : ℕ) := F (A+i)
    have hK : (k:ℤ) = B-A := Int.toNat_of_nonneg (by omega)
    have he : vdPhaseSum A B F = ∑ i ∈ range k, ph (G i) := by
      unfold vdPhaseSum
      symm
      apply sum_bij (fun (i : ℕ) _ => A+(i:ℤ))
      · intro i hi
        have h := mem_range.mp hi
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      · intro i hi j hj h
        omega
      · intro n hn
        obtain ⟨hl,hh⟩ := mem_Ico.mp hn
        have he : (↑(n-A).toNat : ℤ) = n-A := Int.toNat_of_nonneg (by omega)
        exact ⟨(n-A).toNat,mem_range.mpr (by omega),by omega⟩
      · intros
        rfl
    rw [he]
    apply vdFirstNat G k u v hu hv (by omega)
    · intro i hi
      have h := hJ (A+i) (mem_Ico.mpr ⟨by omega,by omega⟩)
      simpa only [vdJ,G,Nat.cast_add,Nat.cast_one,add_assoc] using h
    · intro i hi
      have h := hM (A+i) (by omega) (by omega)
      simpa only [vdJ,G,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,Nat.cast_ofNat] using h
  · have he : Ico A B = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro n hn
      have h := mem_Ico.mp hn
      omega
    unfold vdPhaseSum
    rw [he,sum_empty,norm_zero]
    positivity

end GP1201


namespace GP1201
theorem vdLogDerZero : vdLogDer 0 = Real.log := rfl

def vdLogF (t : ℝ) (n : ℤ) := t * Real.log (n:ℝ)
def vdShiftProd (l : List ℕ) : ℝ := (l.map (fun d : ℕ => (d:ℝ))).prod
def vdSignedLog (t : ℝ) (l : List ℕ) (n : ℤ) := (-1:ℝ)^l.length * vdDiffSeq l (vdLogF t) n

theorem vdShiftProdNonneg (l : List ℕ) : 0 ≤ vdShiftProd l := by
  induction l with
  | nil => simp [vdShiftProd]
  | cons d l ih =>
    change 0 ≤ (d:ℝ)*vdShiftProd l
    exact mul_nonneg (by positivity) ih

theorem vdLogSignedTerm (t : ℝ) (l : List ℕ) (n : ℤ) :
    vdSignedLog t l n =
      (-1:ℝ)^l.length*t*vdRD (l.map (fun d : ℕ => (d:ℝ))) Real.log (n:ℝ) := by
  unfold vdSignedLog vdLogF
  rw [vdDiffReal l (fun x : ℝ => t*Real.log x) n,vdRDScale]
  ring

theorem vdLogJumpValue (t : ℝ) (l : List ℕ) (n : ℤ) (hn : 0 < n) :
    ∃ c ∈ Set.Icc (n:ℝ) ((n:ℝ)+1+vdShiftTot l),
      vdSignedLog t l (n+1)-vdSignedLog t l n =
        t*(l.length.factorial:ℝ)*vdShiftProd l/c^(l.length+1) := by
  let L : List ℝ := l.map (fun d : ℕ => (d:ℝ))
  have hl : ∀ h ∈ (1::L), 0 ≤ h := by simp [L]
  obtain ⟨c,hc,he⟩ := vdRDLogMean (1::L) hl 0 (n:ℝ) (by exact_mod_cast hn)
  have hc' : c ∈ Set.Icc (n:ℝ) ((n:ℝ)+1+vdShiftTot l) := by
    simpa [L,List.sum_cons,vdShiftTotCast,add_assoc] using hc
  refine ⟨c,hc',?_⟩
  have he' : vdRD L Real.log ((n:ℝ)+1)-vdRD L Real.log (n:ℝ) =
      vdShiftProd l * ((-1:ℝ)^l.length * l.length.factorial * (c^(l.length+1))⁻¹) := by
    simpa [vdRD,vdLogDerZero,vdLogDer,L,vdShiftProd] using he
  rw [vdLogSignedTerm,vdLogSignedTerm,Int.cast_add,Int.cast_one,←mul_sub,he']
  have hs : (-1:ℝ)^l.length * (-1:ℝ)^l.length = 1 := by rw [←pow_add,←two_mul,pow_mul]; norm_num
  rw [div_eq_mul_inv]
  calc
    _ = ((-1:ℝ)^l.length * (-1:ℝ)^l.length) * (t * l.length.factorial * vdShiftProd l * (c^(l.length+1))⁻¹) := by ring
    _ = _ := by rw [hs,one_mul]

theorem vdLogJumpMonotone (t : ℝ) (ht : 0 ≤ t) (l : List ℕ) (n : ℤ) (hn : 0 < n) :
    vdSignedLog t l (n+2)-vdSignedLog t l (n+1) ≤ vdSignedLog t l (n+1)-vdSignedLog t l n := by
  let L : List ℝ := l.map (fun d : ℕ => (d:ℝ))
  have hl : ∀ h ∈ (1::1::L), 0 ≤ h := by simp [L]
  obtain ⟨c,hc,he⟩ := vdRDLogMean (1::1::L) hl 0 (n:ℝ) (by exact_mod_cast hn)
  have hc' : 0 < c := (by exact_mod_cast hn : 0 < (n:ℝ)).trans_le hc.1
  let g (x : ℝ) := vdRD L Real.log x
  have he' : (g ((n:ℝ)+2)-g ((n:ℝ)+1))-(g ((n:ℝ)+1)-g (n:ℝ)) =
      vdShiftProd l*((-1:ℝ)^(l.length+1) * (l.length+1).factorial * (c^(l.length+2))⁻¹) := by
    simp only [vdRD,vdLogDerZero,vdLogDer,List.prod_cons,one_mul,List.length_cons,Nat.zero_add,L,List.length_map] at he
    simpa [g,L,vdShiftProd,add_assoc,one_add_one_eq_two] using he
  have hs : (-1:ℝ)^l.length * (-1:ℝ)^(l.length+1) = -1 := by
    rw [pow_succ,←mul_assoc,←pow_add,←two_mul,pow_mul]
    norm_num
  have hD : ((vdSignedLog t l (n+2)-vdSignedLog t l (n+1))-(vdSignedLog t l (n+1)-vdSignedLog t l n)) ≤ 0 := by
    simp only [vdLogSignedTerm,Int.cast_add,Int.cast_one,Int.cast_ofNat,←mul_sub]
    change (-1:ℝ)^l.length*t*((g ((n:ℝ)+2)-g ((n:ℝ)+1))-(g ((n:ℝ)+1)-g (n:ℝ))) ≤ 0
    rw [he']
    have hq : 0 ≤ t * (l.length+1).factorial * vdShiftProd l * (c^(l.length+2))⁻¹ :=
      by positivity [vdShiftProdNonneg l]
    calc
      _ = ((-1:ℝ)^l.length * (-1:ℝ)^(l.length+1)) *
          (t * (l.length+1).factorial * vdShiftProd l * (c^(l.length+2))⁻¹) := by ring
      _ ≤ _ := by rw [hs]; linarith
  linarith

theorem vdLogJumpBounds (t : ℝ) (ht : 0 ≤ t) (l : List ℕ) (n : ℤ) (a b : ℝ)
    (ha : 0 < a) (hn : a ≤ (n:ℝ)) (hb : (n:ℝ)+1+vdShiftTot l ≤ b) :
    t*(l.length.factorial:ℝ)*vdShiftProd l/b^(l.length+1) ≤ vdSignedLog t l (n+1)-vdSignedLog t l n ∧
    vdSignedLog t l (n+1)-vdSignedLog t l n ≤ t*(l.length.factorial:ℝ)*vdShiftProd l/a^(l.length+1) := by
  have hn' : 0 < n := by exact_mod_cast ha.trans_le hn
  obtain ⟨c,hc,he⟩ := vdLogJumpValue t l n hn'
  have hca : a ≤ c := hn.trans hc.1
  have hcb : c ≤ b := hc.2.trans hb
  have hC : 0 < c := ha.trans_le hca
  have hh : 0 ≤ t*(l.length.factorial:ℝ)*vdShiftProd l := by positivity [vdShiftProdNonneg l]
  rw [he]
  exact ⟨div_le_div_of_nonneg_left hh (by positivity) (pow_le_pow_left₀ hC.le hcb _),
    div_le_div_of_nonneg_left hh (by positivity) (pow_le_pow_left₀ ha.le hca _)⟩

end GP1201


namespace GP1201
def vdLogU (N D r : ℕ) (t : ℝ) :=
  t*(r.factorial:ℝ)*(D:ℝ)^r/(4*(N:ℝ))^(r+1)
def vdLogV (N H r : ℕ) (t : ℝ) :=
  t*(r.factorial:ℝ)*(H:ℝ)^r/(N:ℝ)^(r+1)

theorem vdShiftProdRange (D H : ℕ) (l : List ℕ) (hl : ∀ d ∈ l, D≤d ∧ d<H) :
    (D:ℝ)^l.length ≤ vdShiftProd l ∧ vdShiftProd l ≤ (H:ℝ)^l.length := by
  induction l with
  | nil => simp [vdShiftProd]
  | cons d l ih =>
    obtain ⟨hd,hD⟩ := hl d List.mem_cons_self
    obtain ⟨hl',hu'⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have h₁ : (D:ℝ) ≤ d := by exact_mod_cast hd
    have h₂ : (d:ℝ) ≤ H := by exact_mod_cast hD.le
    have hprod : 0 ≤ vdShiftProd l := vdShiftProdNonneg l
    change (D:ℝ)^(l.length+1) ≤ (d:ℝ)*vdShiftProd l ∧
        (d:ℝ)*vdShiftProd l ≤ (H:ℝ)^(l.length+1)
    rw [_root_.pow_succ',_root_.pow_succ']
    exact ⟨mul_le_mul h₁ hl' (by positivity) (by positivity),
      mul_le_mul h₂ hu' hprod (by positivity)⟩

theorem vdPhaseNeg (A B : ℤ) (F : ℤ → ℝ) :
    ‖vdPhaseSum A B (fun n => -F n)‖ = ‖vdPhaseSum A B F‖ := by
  unfold vdPhaseSum
  simp_rw [←phConj]
  rw [←map_sum,Complex.norm_conj]

theorem vdSignedNorm (A B : ℤ) (t : ℝ) (l : List ℕ) :
    ‖vdPhaseSum A B (vdSignedLog t l)‖ = ‖vdPhaseSum A B (vdDiffSeq l (vdLogF t))‖ := by
  rcases neg_one_pow_eq_or ℝ l.length with h|h
  · have hh : vdSignedLog t l = vdDiffSeq l (vdLogF t) := by
      funext n
      unfold vdSignedLog
      rw [h,one_mul]
    rw [hh]
  · have hh : vdSignedLog t l = fun n => -vdDiffSeq l (vdLogF t) n := by
      funext n
      unfold vdSignedLog
      rw [h,neg_one_mul]
    rw [hh,vdPhaseNeg]

theorem vdLogWindowAux (A B : ℤ) (N H D r : ℕ) (hN : 0 < N) (hD : 0 < D) (hH : 0 < H)
    (hA : (N:ℤ) ≤ A) (hB : B ≤ 4*(N:ℤ)) (t : ℝ) (ht : 0 < t)
    (hv : vdLogV N H r t ≤ 1/2) :
    ‖vdPhaseSum A B (vdLogF t)‖ ≤ vdRootBudget (3*N) H D
      (4/vdLogU N D r t + 8*vdLogV N H r t/(vdLogU N D r t)^2) r := by
  let u := vdLogU N D r t
  let v := vdLogV N H r t
  have hu : 0 < u := by unfold u vdLogU; positivity
  have hv' : 0 ≤ v := by unfold v vdLogV; positivity
  have hL : (Ico A B).card ≤ 3*N := by rw [Int.card_Ico]; omega
  apply vdIter A B (vdLogF t) (3*N) H D r hH hL _ (by positivity : 0 ≤ 4/u + 8*v/u^2)
  intro l hl hq
  rw [←vdSignedNorm]
  apply vdFirstInt A (B-vdShiftTot l) (vdSignedLog t l) u v hu hv hv'
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
    obtain ⟨hD',hH'⟩ := vdShiftProdRange D H l hq
    have hx : (N:ℝ) ≤ n := by exact_mod_cast hA.trans h₁
    have hX : (n:ℝ)+1+vdShiftTot l ≤ 4*(N:ℝ) := by
      exact_mod_cast (show n+1+vdShiftTot l ≤ 4*(N:ℤ) by omega)
    have h := vdLogJumpBounds t ht.le l n N (4*(N:ℝ)) (by positivity) hx hX
    have hconst : 0 ≤ t*(r.factorial:ℝ) := by positivity
    rw [hl] at h hD' hH'
    refine ⟨?_,?_⟩
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD' hconst)
        (by positivity)).trans h.1
    · exact h.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH' hconst) (by positivity))
  · intro n hn hu'
    exact vdLogJumpMonotone t ht.le l n (by omega)

theorem vdLogWindow (A B : ℤ) (N H D r : ℕ) (hN : 0 < N) (hD : 0 < D) (hH : 0 < H)
    (hA : (N:ℤ) ≤ A) (hB : B ≤ 4*(N:ℤ)) (t : ℝ) (ht : 0 < |t|)
    (hv : vdLogV N H r |t| ≤ 1/2) :
    ‖vdPhaseSum A B (vdLogF t)‖ ≤ vdRootBudget (3*N) H D
      (4/vdLogU N D r |t| + 8*vdLogV N H r |t|/(vdLogU N D r |t|)^2) r := by
  have h := vdLogWindowAux A B N H D r hN hD hH hA hB |t| ht hv
  rcases le_total 0 t with hp|hp
  · simpa only [abs_of_nonneg hp] using h
  · rw [abs_of_nonpos hp] at h ⊢
    convert h using 1
    have he : vdLogF (-t) = fun n => -vdLogF t n := funext (fun n => by simp [vdLogF])
    rw [he,vdPhaseNeg]

theorem vdRootBudgetSave (N H D r : ℕ) (hH : H ≤ N) (R : ℝ) (η : ℝ)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hD : (D:ℝ)/H ≤ η^(2^r)) (hR : R ≤ 4*(N:ℝ)*η^(2^r)) :
    vdRootBudget N H D R r ≤ 4*(N:ℝ)*η := by
  induction r generalizing η with
  | zero => simpa [vdRootBudget] using hR
  | succ r ih =>
    have hpow : (η^2)^(2^r) = η^(2^(r+1)) := by rw [←pow_mul,pow_succ']
    have hη₂ : η^2 ≤ 1 := by nlinarith
    have hB := ih (η^2) (sq_nonneg _) hη₂ (by rwa [hpow]) (by rwa [hpow])
    have hD₂ : (D:ℝ)/H ≤ η^2 := hD.trans
      (pow_le_pow_of_le_one hη hη' (by
        rw [_root_.pow_succ']
        have h : 0 < (2:ℕ)^r := by positivity
        omega))
    have hN : 0 ≤ (N:ℝ) := by positivity
    have hHN : (H:ℝ) ≤ N := by exact_mod_cast hH
    rw [vdRootBudget]
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hInner : 2*(D:ℝ)*N/H + vdRootBudget N H D R r ≤ 6*(N:ℝ)*η^2 := by
      have hh := mul_le_mul_of_nonneg_left hD₂ (show (0:ℝ) ≤ 2*N by positivity)
      rw [←mul_div_assoc] at hh
      have he : (2*(N:ℝ)*D/H) = 2*(D:ℝ)*N/H := by ring
      rw [he] at hh
      linarith only [hh,hB]
    calc
      _ ≤ ((N:ℝ)+H) * (6*(N:ℝ)*η^2) := mul_le_mul_of_nonneg_left hInner (by positivity)
      _ ≤ (2*(N:ℝ)) * (6*(N:ℝ)*η^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg ((N:ℝ)*η)]

end GP1201


namespace GP1201
open Filter
def vdKappa (r : ℕ) : ℝ := 1/(16*(r:ℝ))
def vdSlopeC (r : ℕ) : ℝ := (2:ℝ)^r * 4^(r+1)
def vdTailC (r : ℕ) : ℝ := 4 * vdSlopeC r + 8*(r.factorial:ℝ)*(vdSlopeC r)^2

theorem vdFloorLower (a : ℝ) (ha : 2 ≤ a) : a/2 ≤ (⌊a⌋₊:ℝ) := by
  have hh : a < (⌊a⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

theorem vdKappaPos (r : ℕ) (hr : 0 < r) : 0 < vdKappa r := by unfold vdKappa; positivity
theorem vdKappaEq (r : ℕ) (hr : 0 < r) : vdKappa r * r = 1/16 := by
  have h : (0:ℝ) < r := by exact_mod_cast hr
  unfold vdKappa
  field_simp

theorem vdPowerWindowAux (r : ℕ) (hr : 0 < r) (N : ℕ) (hN : 1 ≤ N)
    (b : ℝ) (hb : 1/(4*(r:ℝ)) ≤ b) (hb' : b ≤ 1) (t : ℝ)
    (ht₁ : (N:ℝ)^((r:ℝ)+5/8-(r:ℝ)*b) ≤ |t|)
    (ht₂ : |t| ≤ (N:ℝ)^((r:ℝ)+3/4-(r:ℝ)*b))
    (hN₁ : 2 ≤ (N:ℝ)^(vdKappa r/2))
    (hN₂ : (r.factorial:ℝ) ≤ (N:ℝ)^(1/4:ℝ)/2)
    (hN₃ : vdTailC r ≤ 12*(N:ℝ)^(3/8-vdKappa r/2))
    (A B : ℤ) (hA : (N:ℤ) ≤ A) (hB : B ≤ 4*(N:ℤ)) :
    ‖vdPhaseSum A B (vdLogF t)‖ ≤ 12 * (N:ℝ)^(1-vdKappa r/(2*(2:ℝ)^r)) := by
  let P : ℝ := N
  let κ := vdKappa r
  let C := vdSlopeC r
  let H : ℕ := ⌊P^b⌋₊
  let D : ℕ := ⌊P^(b-κ)⌋₊
  have hP : (1:ℝ) ≤ P := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hP' : 0 < P := by linarith
  have hκ : 0 < κ := vdKappaPos r hr
  have hκr : κ * r = 1/16 := vdKappaEq r hr
  have hκ' : (0:ℝ) < r := by exact_mod_cast hr
  have hb₀ : 4*κ ≤ b := by
    refine le_trans ?_ hb
    unfold κ vdKappa
    field_simp
    norm_num
  have hC : 0 < C := by unfold C vdSlopeC; positivity
  have hD₁ : (P^(b-κ))/2 ≤ (D:ℝ) :=
    vdFloorLower _ (hN₁.trans (Real.rpow_le_rpow_of_exponent_le hP (by linarith)))
  have hD₂ : (D:ℝ) ≤ P^(b-κ) := Nat.floor_le (by positivity)
  have hH₁ : (P^b)/2 ≤ (H:ℝ) :=
    vdFloorLower _ (hN₁.trans (Real.rpow_le_rpow_of_exponent_le hP (by linarith)))
  have hH₂ : (H:ℝ) ≤ P^b := Nat.floor_le (by positivity)
  have hH : 0 < H := by exact_mod_cast ((show (0:ℝ) < P^b/2 by positivity).trans_le hH₁)
  have hD : 0 < D := by exact_mod_cast ((show (0:ℝ) < P^(b-κ)/2 by positivity).trans_le hD₁)
  have hHN : H ≤ N := by
    have hh : (H:ℝ) ≤ (N:ℝ) := hH₂.trans ((Real.rpow_le_rpow_of_exponent_le hP hb').trans_eq (Real.rpow_one _))
    exact_mod_cast hh
  have ht : 0 < |t| := (by positivity : 0 < P^((r:ℝ)+5/8-(r:ℝ)*b)).trans_le ht₁
  let u := vdLogU N D r |t|
  let v := vdLogV N H r |t|
  have hu : 0 < u := by unfold u vdLogU; positivity
  have hv : 0 ≤ v := by unfold v vdLogV; positivity
  have hDb : 0 ≤ P^(b-κ)/2 := by positivity
  have hDb' : P^((b-κ)*r)/(2:ℝ)^r ≤ (D:ℝ)^r := by
    have hh := pow_le_pow_left₀ hDb hD₁ r
    rwa [div_pow,←Real.rpow_mul_natCast hP'.le] at hh
  have hHb : (H:ℝ)^r ≤ P^(b*r) := by
    rw [Real.rpow_mul_natCast hP'.le]
    exact pow_le_pow_left₀ (by positivity) hH₂ r
  have hpx (a : ℝ) : 0 ≤ P^a := by positivity
  have hf : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hUL : P^(-(7/16):ℝ)/C ≤ u := by
    have hh : P^((r:ℝ)+5/8-(r:ℝ)*b) * (P^((b-κ)*r)/(2:ℝ)^r) ≤ |t| * (r.factorial:ℝ)*(D:ℝ)^r := by
      exact mul_le_mul (by simpa using mul_le_mul ht₁ hf (by norm_num : (0:ℝ) ≤ 1) ht.le)
        hDb' (by positivity) (by positivity)
    apply le_trans ?_ (div_le_div_of_nonneg_right hh (show 0 ≤ (4*P)^(r+1) by positivity))
    apply le_of_eq
    unfold C vdSlopeC
    rw [mul_pow,←Real.rpow_natCast P (r+1),Nat.cast_add,Nat.cast_one]
    rw [mul_div_assoc,div_div,←mul_div_assoc,←Real.rpow_add hP']
    rw [show (r:ℝ)+5/8-r*b+(b-κ)*r = (r:ℝ)+5/8-1/16 by nlinarith only [hκr]]
    have he : P^((r:ℝ)+5/8-1/16) = P^(-(7/16):ℝ)*P^((r:ℝ)+1) := by
      rw [←Real.rpow_add hP']
      congr 1
      ring
    rw [he]
    field_simp
  have hVU : v ≤ (r.factorial:ℝ)*P^(-(1/4):ℝ) := by
    unfold v vdLogV
    apply (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right ht₂ (by positivity : 0 ≤ (r.factorial:ℝ))) hHb
       (by positivity) (by positivity)) (by positivity : 0 ≤ P^(r+1))).trans_eq
    rw [mul_comm (P^((r:ℝ)+3/4-r*b)) (r.factorial:ℝ),mul_assoc,←Real.rpow_add hP',mul_div_assoc,
      ←Real.rpow_natCast P (r+1),Nat.cast_add,Nat.cast_one,←Real.rpow_sub hP']
    congr 2
    ring
  have hvSmall : v ≤ 1/2 := by
    apply hVU.trans
    have hN₂' : (r.factorial:ℝ) ≤ P^(1/4:ℝ)/2 := hN₂
    have hh := mul_le_mul_of_nonneg_right hN₂' (hpx (-(1/4)))
    refine hh.trans_eq ?_
    rw [Real.rpow_neg hP'.le]
    field_simp
  have huInv : u⁻¹ ≤ C*P^(7/16:ℝ) := by
    apply (inv_anti₀ (by positivity : 0 < P^(-(7/16):ℝ)/C) hUL).trans_eq
    rw [inv_div,Real.rpow_neg hP'.le,div_inv_eq_mul]
  have hLeaf : 4/u + 8*v/u^2 ≤ vdTailC r*P^(5/8:ℝ) := by
    have h₁ : 4/u ≤ 4*C*P^(5/8:ℝ) := by
      rw [div_eq_mul_inv]
      have hh : P^(7/16:ℝ) ≤ P^(5/8:ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      exact (mul_le_mul_of_nonneg_left huInv (by norm_num)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*C by positivity))
    have h₂ : 8*v/u^2 ≤ 8*(r.factorial:ℝ)*C^2*P^(5/8:ℝ) := by
      rw [div_eq_mul_inv,←inv_pow]
      apply (mul_le_mul
        (mul_le_mul_of_nonneg_left hVU (by norm_num : 0 ≤ (8:ℝ)))
        (pow_le_pow_left₀ (by positivity) huInv 2) (by positivity) (by positivity)).trans_eq
      rw [mul_pow,←Real.rpow_mul_natCast hP'.le]
      norm_num
      rw [show 8*((r.factorial:ℝ)*P^(-(1/4):ℝ))*(C^2*P^(7/8:ℝ)) =
        8*(r.factorial:ℝ)*C^2*(P^(-(1/4):ℝ)*P^(7/8:ℝ)) by ring,←Real.rpow_add hP']
      congr 2
      norm_num
    apply (add_le_add h₁ h₂).trans_eq
    unfold vdTailC C
    ring
  let η := P^(-κ/(2*(2:ℝ)^r))
  have hη : 0 ≤ η := by unfold η; positivity
  have hη' : η ≤ 1 := by
    unfold η
    apply (Real.rpow_le_rpow_of_exponent_le hP (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (by positivity))).trans_eq
    exact Real.rpow_zero _
  have hηpow : η^(2^r) = P^(-κ/2) := by
    unfold η
    rw [←Real.rpow_mul_natCast hP'.le, Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    have hp : (2:ℝ)^r ≠ 0 := by positivity
    field_simp
  have hDH : (D:ℝ)/H ≤ η^(2^r) := by
    rw [hηpow]
    apply (div_le_div₀ (by positivity) hD₂ (by positivity : 0 < P^b/2) hH₁).trans
    have hDval : P^(b-κ)/(P^b/2) = 2*P^(-κ) := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc,←Real.rpow_sub hP']
      congr 2
      ring
    rw [hDval]
    apply le_of_le_of_eq (mul_le_mul_of_nonneg_right hN₁ (hpx (-κ))) ?_
    rw [←Real.rpow_add hP']
    congr 1
    ring
  have hTail' : 4/u + 8*v/u^2 ≤ 4*((3*N:ℕ):ℝ)*η^(2^r) := by
    rw [hηpow]
    apply hLeaf.trans
    apply (mul_le_mul_of_nonneg_right hN₃ (hpx (5/8))).trans_eq
    push_cast
    rw [mul_assoc,←Real.rpow_add hP']
    rw [show 3/8-κ/2+5/8 = 1 + (-κ/2) by ring,Real.rpow_add hP',Real.rpow_one]
    change 12 * (P * P ^ (-κ / 2)) = 4 * (3 * P) * P ^ (-κ / 2)
    ring
  apply (vdLogWindow A B N H D r (by omega) hD hH hA hB t ht hvSmall).trans
  apply (vdRootBudgetSave (3*N) H D r (hHN.trans (by omega)) (4/u+8*v/u^2) η hη hη' hDH hTail').trans_eq
  push_cast
  unfold η
  rw [show 1-κ/(2*(2:ℝ)^r) = 1+(-κ/(2*(2:ℝ)^r)) by ring,Real.rpow_add hP',Real.rpow_one]
  change 4*(3*P)*P^(-κ/(2*(2:ℝ)^r)) = 12*(P*P^(-κ/(2*(2:ℝ)^r)))
  ring

end GP1201


namespace GP1201
open Filter

def vdPowerProperty (r N : ℕ) : Prop :=
  ∀ b : ℝ, 1/(4*(r:ℝ)) ≤ b → b ≤ 1 → ∀ t : ℝ,
      (N:ℝ)^((r:ℝ)+5/8-(r:ℝ)*b) ≤ |t| →
      |t| ≤ (N:ℝ)^((r:ℝ)+3/4-(r:ℝ)*b) →
      ∀ A B : ℤ, (N:ℤ) ≤ A → B ≤ 4*(N:ℤ) →
        ‖vdPhaseSum A B (vdLogF t)‖ ≤ 12*(N:ℝ)^(1-vdKappa r/(2*(2:ℝ)^r))

theorem vdPowerWindow (r : ℕ) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, vdPowerProperty r N := by
  have hc : 0 < vdKappa r := vdKappaPos r hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk : vdKappa r ≤ 1/16 := by
    have hh := mul_le_mul_of_nonneg_left hr' hc.le
    rw [mul_one,vdKappaEq r hr] at hh
    exact hh
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun N : ℕ => (N:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (ht _ (show 0 < vdKappa r/2 by positivity)).eventually_ge_atTop (2:ℝ),
    (ht _ (by norm_num : 0 < (1/4:ℝ))).eventually_ge_atTop (2*(r.factorial:ℝ)),
    (ht _ (show 0 < 3/8-vdKappa r/2 by linarith)).eventually_ge_atTop (vdTailC r/12)] with N hN h₁ h₂ h₃
  intro b hb hb' t ht₁ ht₂ A B ha hz
  exact vdPowerWindowAux r hr N hN b hb hb' t ht₁ ht₂ h₁ (by linarith) (by linarith) A B ha hz

theorem vdPowerFinite (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r ≤ R, 0 < r → vdPowerProperty r N := by
  induction R with
  | zero => filter_upwards with N r hr hp; omega
  | succ R ih =>
    filter_upwards [ih,vdPowerWindow (R+1) (by omega)] with N hh hY
    intro r hr hp
    by_cases h : r ≤ R
    · exact hh r h hp
    · have he : r = R+1 := by omega
      exact he ▸ hY

theorem vdSmallLog (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 < |t|) (hT : |t| ≤ (N:ℝ)/2)
    (A B : ℤ) (ha : (N:ℤ) ≤ A) (hb : B ≤ 4*(N:ℤ)) :
    ‖vdPhaseSum A B (vdLogF t)‖ ≤ 144*N/|t| := by
  have hh : vdLogV N 1 0 |t| ≤ 1/2 := by
    unfold vdLogV
    simp only [Nat.factorial_zero,Nat.cast_one,pow_zero,pow_one,mul_one,Nat.zero_add]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h := vdLogWindow A B N 1 1 0 hN (by decide) (by decide) ha hb t ht hh
  unfold vdRootBudget vdLogU vdLogV at h
  simp only [Nat.factorial_zero,Nat.cast_one,pow_zero,pow_one,mul_one,Nat.zero_add] at h
  apply h.trans_eq
  field_simp
  ring

theorem vdUniformPower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, (N:ℝ)^a ≤ |t| → |t| ≤ (N:ℝ)^b →
        ∀ A B : ℤ, (N:ℤ) ≤ A → B ≤ 4*(N:ℤ) →
          ‖vdPhaseSum A B (vdLogF t)‖ ≤ 144 * (N:ℝ)^(1-c) := by
  let R : ℕ := ⌈b+1⌉₊
  have hR : 0 < R := by
    have hh : (1:ℝ) ≤ R := (by linarith : 1 ≤ b+1).trans (Nat.le_ceil _)
    exact_mod_cast hh
  let c := min a (vdKappa R/(2*(2:ℝ)^R))
  have hc : 0 < c := lt_min ha (by positivity [vdKappaPos R hR])
  refine ⟨c,hc,?_⟩
  have htend : Tendsto (fun N : ℕ => (N:ℝ)^(1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/10:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),htend.eventually_ge_atTop (2:ℝ),vdPowerFinite R] with N hN hN₁ hW
  intro t ht₁ ht₂ A B hA hB
  have hP : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hP' : (0:ℝ) < N := by positivity
  have ht : 0 < |t| := (by positivity : 0 < (N:ℝ)^a).trans_le ht₁
  by_cases hs : |t| ≤ (N:ℝ)^(9/10:ℝ)
  · have hT : |t| ≤ (N:ℝ)/2 := by
      apply hs.trans
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      calc
        _ ≤ (N:ℝ)^(9/10:ℝ)*(N:ℝ)^(1/10:ℝ) := mul_le_mul_of_nonneg_left hN₁ (by positivity)
        _ = _ := by rw [←Real.rpow_add hP']; norm_num
    apply (vdSmallLog N (by omega) t ht hT A B hA hB).trans
    apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ (144:ℝ)*N) (by positivity : 0 < (N:ℝ)^a) ht₁).trans
    have he : (N:ℝ)/(N:ℝ)^a = (N:ℝ)^(1-a) := by
      conv_lhs => arg 1; rw [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_sub hP']
    rw [mul_div_assoc,he]
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP ?_) (by norm_num)
    exact sub_le_sub_left (min_le_left _ _) _
  · let τ := Real.log |t| / Real.log (N:ℝ)
    have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hτ : (9/10:ℝ) < τ := by
      have hh := Real.log_lt_log (by positivity : 0 < (N:ℝ)^(9/10:ℝ)) (lt_of_not_ge hs)
      rw [Real.log_rpow hP'] at hh
      exact (lt_div_iff₀ hlog).mpr hh
    have hτ₂ : τ ≤ b := by
      have hh := Real.log_le_log ht ht₂
      rw [Real.log_rpow hP'] at hh
      exact (div_le_iff₀ hlog).mpr hh
    let r : ℕ := ⌊τ+1/2⌋₊
    have hr : 0 < r := Nat.le_floor (show (↑(1:ℕ):ℝ) ≤ τ+1/2 by norm_num; linarith)
    have hrL : (r:ℝ) ≤ τ+1/2 := Nat.floor_le (by linarith)
    have hrH : τ+1/2 < (r:ℝ)+1 := Nat.lt_floor_add_one _
    have hrR : r ≤ R := by
      have hR' : b+1 ≤ (R:ℝ) := Nat.le_ceil _
      have hh : (r:ℝ) ≤ R := by linarith
      exact_mod_cast hh
    let w := ((r:ℝ)+3/4-τ)/(r:ℝ)
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hw : 1/(4*(r:ℝ)) ≤ w := by
      unfold w
      refine le_trans ?_ (div_le_div_of_nonneg_right (show (1/4:ℝ) ≤ (r:ℝ)+3/4-τ by linarith) hr'.le)
      exact le_of_eq (by field_simp)
    have hw' : w ≤ 1 := (div_le_iff₀ hr').mpr (by linarith)
    have heq : (r:ℝ)+3/4-(r:ℝ)*w = τ := by unfold w; field_simp; ring
    have htτ : (N:ℝ)^τ = |t| := by
      rw [Real.rpow_def_of_pos hP',show Real.log (N:ℝ)*τ = Real.log |t| by unfold τ; field_simp,
        Real.exp_log ht]
    have hwt : (N:ℝ)^((r:ℝ)+5/8-(r:ℝ)*w) ≤ |t| :=
      (Real.rpow_le_rpow_of_exponent_le hP (by linarith)).trans_eq htτ
    have hwt' : |t| ≤ (N:ℝ)^((r:ℝ)+3/4-(r:ℝ)*w) := by rw [heq,htτ]
    have h := hW r hrR hr w hw hw' t hwt hwt' A B hA hB
    have hκ : vdKappa R ≤ vdKappa r := by
      unfold vdKappa
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hrR) (by norm_num))
    have hσ : c ≤ vdKappa r/(2*(2:ℝ)^r) := (min_le_right _ _).trans
      (div_le_div₀ (vdKappaPos r hr).le hκ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hrR) (by norm_num)))
    apply h.trans
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hP (sub_le_sub_left hσ _)) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end GP1201


namespace GP1201
open Filter

def vdCofLeft (X M p : ℕ) := max M ((X-1)/p) + 1
def vdCofRight (X p : ℕ) := (4*X-1)/p + 1
theorem vdCofInt (X M p : ℕ) (t : ℝ) :
    (∑ m ∈ Ioc (max M ((X-1)/p)) ((4*X-1)/p), unitPhase t m) =
      vdPhaseSum (vdCofLeft X M p) (vdCofRight X p) (vdLogF t) := by
  unfold vdPhaseSum vdCofLeft vdCofRight
  apply sum_bij (fun (m : ℕ) _ => (m:ℤ))
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro m hm n hn h
    change (m:ℤ) = (n:ℤ) at h
    exact_mod_cast h
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    have hc : (↑n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    exact ⟨n.toNat,mem_Ioc.mpr ⟨by omega,by omega⟩,hc⟩
  · intro m hm
    unfold ph vdLogF unitPhase
    rw [Int.cast_natCast,mul_comm]

theorem vdCofLength (X M p : ℕ) (hX : 0 < X) (hp : 0 < p) :
    vdCofRight X p ≤ 4 * vdCofLeft X M p := by
  let A := vdCofLeft X M p
  let B := vdCofRight X p
  have ha : (X-1)/p+1 ≤ A := Nat.succ_le_succ (le_max_right _ _)
  have he := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((X-1)/p))
  have hl : X ≤ A*p := by
    have hh := he.trans_le (Nat.mul_le_mul_right p ha)
    omega
  have hu : (B-1)*p ≤ 4*X-1 := by
    change (((4*X-1)/p+1)-1)*p ≤ 4*X-1
    rw [Nat.add_sub_cancel]
    exact Nat.div_mul_le_self _ _
  have hb : (B-1)*p < (4*A)*p := by
    rw [Nat.mul_assoc]
    have hh : 4*X-1 < 4*X := Nat.sub_lt (by positivity) (by decide)
    exact (hu.trans_lt hh).trans_le (Nat.mul_le_mul_left 4 hl)
  have hh := Nat.lt_of_mul_lt_mul_right hb
  have hn : 0 < B := Nat.succ_pos _
  change B ≤ 4*A
  omega

theorem vdClippedPowerFromMass (hMass : ∀ ε : ℝ, ε ≤ 1/4 → ∀ X : ℕ, 2 ≤ X → mass ε X ≤ 3) (α : ℝ) (ha : 0 < α) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, ε ≤ 1/4 → ∀ t : ℝ,
      (⌊(X:ℝ)^α⌋₊:ℝ)/2 ≤ |t| → |t| ≤ X →
        ‖clipped ε X ⌊(X:ℝ)^α⌋₊ t‖ ≤ 1728 * (X:ℝ)^(1-c) := by
  obtain ⟨δ,hδ,h⟩ := vdUniformPower (α/2) (1/α) (by positivity) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  let C := (4:ℝ)^(α/2)
  have hC : 0 < C := by unfold C; positivity
  have hT (γ : ℝ) (hγ : 0 < γ) : Tendsto (fun X : ℕ => (X:ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  refine ⟨α*δ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (hT α ha).eventually_ge_atTop (K:ℝ),
    (hT (α/2) (by positivity)).eventually_ge_atTop (4*C+2)] with X hX hXK hXC
  intro ε he t ht₁ ht₂
  let M := ⌊(X:ℝ)^α⌋₊
  let y := (X:ℝ)^(α/2)
  have hX' : (0:ℝ) < X := by positivity
  have hY : (X:ℝ)^α = y^2 := by
    unfold y
    rw [←Real.rpow_mul_natCast hX'.le]
    congr 1
    norm_num
  have hY' : (4*(X:ℝ))^(α/2) = C*y := Real.mul_rpow (by positivity) (by positivity)
  have hFloor : (X:ℝ)^α < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : (4*(X:ℝ))^(α/2) ≤ |t| := by
    rw [hY']
    have hy : 2 ≤ y := by change 4*C+2 ≤ y at hXC; linarith
    have hh : 4*C*y ≤ y^2 := by
      have hh' := mul_le_mul_of_nonneg_right (show 4*C ≤ y by linarith) (show 0 ≤ y by linarith)
      nlinarith only [hh']
    have hy₂ : 2 ≤ y^2 := by nlinarith
    change (M:ℝ)/2 ≤ |t| at ht₁
    rw [hY] at hFloor
    linarith
  unfold clipped
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ ps ε X, 576 * (X:ℝ) * (X:ℝ)^(-(α*δ)) * (p:ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hunit : ‖unitPhase t p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul,hunit,one_mul,vdCofInt]
      let A := vdCofLeft X M p
      let B := vdCofRight X p
      have hpp := (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
      by_cases hAB : A < B
      · have hAv : (X:ℝ)^α ≤ A := by
          apply (le_of_lt hFloor).trans
          have hh : M+1 ≤ A := Nat.succ_le_succ (le_max_left _ _)
          exact_mod_cast hh
        have hAK : K ≤ A := by
          have hh : (K:ℝ) ≤ A := hXK.trans hAv
          exact_mod_cast hh
        have hAlen : A * p ≤ 4*X := by
          have ha : A ≤ (4*X-1)/p := by unfold B vdCofRight at hAB; omega
          have hh := (Nat.le_div_iff_mul_le hpp).mp ha
          omega
        have hAX : A ≤ 4*X := (Nat.le_mul_of_pos_right A hpp).trans hAlen
        have hQ : (X:ℝ) ≤ (A:ℝ)^(1/α) := by
          apply le_trans ?_ (Real.rpow_le_rpow (show 0 ≤ (X:ℝ)^α by positivity) hAv (by positivity))
          rw [←Real.rpow_mul hX'.le,mul_div_cancel₀ _ ha.ne',Real.rpow_one]
        have hpow := hK A hAK t ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast hAX) (by positivity : 0 ≤ α/2)).trans h₁)
          (ht₂.trans hQ) (A:ℤ) (B:ℤ) le_rfl (by exact_mod_cast vdCofLength X M p (by omega) hpp)
        apply hpow.trans
        have hp' : (0:ℝ) < p := by positivity
        have hA' : (A:ℝ) ≤ 4*(X:ℝ)/p := by
          apply (le_div_iff₀ hp').mpr
          exact_mod_cast hAlen
        have hE : (A:ℝ)^(-δ) ≤ (X:ℝ)^(-(α*δ)) := by
          apply (Real.rpow_le_rpow_of_nonpos (by positivity) hAv (by linarith : -δ ≤ 0)).trans_eq
          rw [←Real.rpow_mul hX'.le]
          congr 1
          ring
        have hApos : 0 < (A:ℝ) := (by positivity : 0 < (X:ℝ)^α).trans_le hAv
        rw [show 1-δ = 1+(-δ) by ring,Real.rpow_add hApos,Real.rpow_one]
        apply (mul_le_mul_of_nonneg_left (mul_le_mul hA' hE (by positivity) (by positivity))
          (by norm_num : (0:ℝ) ≤ 144)).trans_eq
        rw [div_eq_mul_inv]
        ring
      · have hh : Ico (A:ℤ) (B:ℤ) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro n hn
          obtain ⟨hl,hu⟩ := mem_Ico.mp hn
          omega
        change ‖vdPhaseSum A B (vdLogF t)‖ ≤ _
        rw [vdPhaseSum,hh,sum_empty,norm_zero]
        positivity
    _ = 576*(X:ℝ)*(X:ℝ)^(-(α*δ)) * mass ε X := by rw [mass,mul_sum]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (hMass ε he X hX) (by positivity)).trans_eq
      rw [show 1-α*δ=1+(-(α*δ)) by ring,Real.rpow_add hX',Real.rpow_one]
      ring

end GP1201


namespace GP1201
open MeasureTheory
def vdTerminalSet (S : Finset ℕ) (X Q : ℕ) (β : ℝ) :=
  Set.Icc (-(X:ℝ)) (X:ℝ) ∩ {t | (Q:ℝ)^(1-β) ≤ ‖plainSet S t‖}

theorem vdTerminalLargeMeasure (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (X Q k : ℕ) (hX : 0 < X) (hQ : 0 < Q) (hSN : ∀ q ∈ S, q ≤ Q) (β : ℝ)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/3)
    (hL : (Q:ℝ)^k ≤ X) (hU : (X:ℝ) ≤ (Q:ℝ)^(k+1))
    (hk : (k:ℝ) ≤ (Q:ℝ)^β) (hscale : (Q:ℝ) ≤ (X:ℝ)^β) :
    (volume (vdTerminalSet S X Q β)).toReal ≤ primeMomentC * (X:ℝ)^(4*β) := by
  let P : ℝ := Q
  let x : ℝ := X
  have hp : 0 < P := by unfold P; positivity
  have hx : 0 < x := by unfold x; positivity
  have hcard : (S.card:ℝ) ≤ P := by
    have hsub : S ⊆ Ioc 0 Q := fun p hp => mem_Ioc.mpr ⟨(hS p hp).pos,hSN p hp⟩
    have hh : S.card ≤ Q := by simpa using card_le_card hsub
    change (S.card:ℝ) ≤ (Q:ℝ)
    exact_mod_cast hh
  have hf : (k.factorial:ℝ) ≤ P^(β*k) := by
    apply (show (k.factorial:ℝ) ≤ (k:ℝ)^k by exact_mod_cast Nat.factorial_le_pow k).trans
    rw [Real.rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (by positivity) hk k
  have hτ : 0 < P^(1-β) := by positivity
  change (volume (Set.Icc (-(X:ℝ)) (X:ℝ) ∩ {t | P^(1-β) ≤ ‖plainSet S t‖})).toReal ≤ _
  apply (primeLargeValues S hS k Q hQ hSN X (P^(1-β)) hτ).trans
  change primeMomentC * max x (P^k) * k.factorial * (S.card:ℝ)^k / (P^(1-β))^(2*k) ≤ primeMomentC * x^(4*β)
  rw [max_eq_left hL]
  have hPow (z : ℝ) : 0 ≤ P^z := by positivity
  have hConst : 0 ≤ primeMomentC := by unfold primeMomentC; positivity
  have hCoeff : (k.factorial:ℝ) * (S.card:ℝ)^k ≤ P^((1+β)*k) := by
    apply (mul_le_mul hf (pow_le_pow_left₀ (by positivity) hcard k) (by positivity) (hPow _)).trans_eq
    rw [←Real.rpow_natCast P k,←Real.rpow_add hp]
    congr 1
    ring
  calc
    _ ≤ primeMomentC*x*(P^((1+β)*k))/(P^(1-β))^(2*k) := by
      rw [mul_assoc (primeMomentC*x)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCoeff (by positivity)) (by positivity)
    _ = primeMomentC*x*(P^k)^(-1+3*β) := by
      rw [mul_div_assoc,←Real.rpow_mul_natCast hp.le,←Real.rpow_sub hp,←Real.rpow_natCast P k,←Real.rpow_mul hp.le]
      congr 2
      push_cast
      ring
    _ ≤ primeMomentC*x*(x/P)^(-1+3*β) := by
      have hh : x/P ≤ P^k := by
        apply (div_le_iff₀ hp).mpr
        rw [←pow_succ]
        exact hU
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hh (by linarith)
    _ = primeMomentC * x^(3*β)*P^(1-3*β) := by
      rw [Real.div_rpow hx.le hp.le,←mul_div_assoc,div_eq_mul_inv,←Real.rpow_neg hp.le,
        show -(-1+3*β)=1-3*β by ring]
      have hEx : x*x^(-1+3*β) = x^(3*β) := by
        conv_lhs => arg 1; rw [←Real.rpow_one x]
        rw [←Real.rpow_add hx]
        congr 1
        ring
      rw [mul_assoc primeMomentC x (x^(-1+3*β)),hEx]
    _ ≤ primeMomentC * x^(3*β)*x^β := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Real.rpow_le_rpow_of_exponent_le (by change (1:ℝ) ≤ (Q:ℝ); exact_mod_cast hQ) (by linarith : 1-3*β ≤ 1)).trans
      simpa only [Real.rpow_one] using hscale
    _ = _ := by
      rw [mul_assoc,←Real.rpow_add hx]
      congr 2
      ring

end GP1201


namespace GP1201
open Filter MeasureTheory

theorem vdClippedPower (α : ℝ) (ha : 0 < α) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, ε ≤ 1/4 → ∀ t : ℝ,
      (⌊(X:ℝ)^α⌋₊:ℝ)/2 ≤ |t| → |t| ≤ X →
        ‖clipped ε X ⌊(X:ℝ)^α⌋₊ t‖ ≤ 1728 * (X:ℝ)^(1-c) :=
  vdClippedPowerFromMass massUpper α ha

theorem vdTerminalLargeMass (α : ℝ) (ha : 0 < α) :
    ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β ≤ 1/3 ∧
      ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, ε ≤ 1/4 → ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      ∀ Q k : ℕ, 0 < Q → (∀ q ∈ S, q ≤ Q) →
      (Q:ℝ)^k ≤ X → (X:ℝ) ≤ (Q:ℝ)^(k+1) → (k:ℝ) ≤ (Q:ℝ)^β → (Q:ℝ) ≤ (X:ℝ)^β →
        (∫ t in vdTerminalSet S X Q β ∩ {t | (⌊(X:ℝ)^α⌋₊:ℝ)/2 ≤ |t|},
          ‖clipped ε X ⌊(X:ℝ)^α⌋₊ t‖^2) ≤ 1728^2 * primeMomentC * (X:ℝ)^(2-c) := by
  obtain ⟨c,hc,h⟩ := vdClippedPower α ha
  let β := min (c/4) (1/12)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have hβ' : β ≤ 1/3 := (min_le_right _ _).trans (by norm_num)
  have hβc : β ≤ c/4 := min_le_left _ _
  refine ⟨c,β,hc,hβ,hβ',?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with X hh hX
  intro ε he S hS Q k hQ hSQ hL hU hk hscale
  let M := ⌊(X:ℝ)^α⌋₊
  let A := vdTerminalSet S X Q β ∩ {t | (M:ℝ)/2 ≤ |t|}
  let f (t : ℝ) := ‖clipped ε X M t‖^2
  let C := (1728*(X:ℝ)^(1-c))^2
  have hx : (0:ℝ) < X := by positivity
  have hxc : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hC : 0 ≤ C := sq_nonneg _
  have hT : vdTerminalSet S X Q β ⊆ Set.Icc (-(X:ℝ)) X := Set.inter_subset_left
  have hA : A ⊆ Set.Icc (-(X:ℝ)) X := Set.inter_subset_left.trans hT
  have hMe : MeasurableSet A := by
    refine (measurableSet_Icc.inter (isClosed_le continuous_const ?_).measurableSet).inter
      (isClosed_le continuous_const continuous_abs).measurableSet
    unfold plainSet unitPhase
    fun_prop
  have hf : Continuous f := by unfold f clipped unitPhase; fun_prop
  have hfA : IntegrableOn f A := hf.integrableOn_Icc.mono_set hA
  have hCA : IntegrableOn (fun _ : ℝ => C) A := continuous_const.integrableOn_Icc.mono_set hA
  have hInt : (∫ t in A, f t) ≤ (volume A).toReal*C := by
    change (∫ t in A, f t) ≤ volume.real A • C
    rw [←setIntegral_const (μ:=volume) (s:=A) C]
    apply setIntegral_mono_on hfA hCA hMe
    intro t ht
    have hu : |t| ≤ (X:ℝ) := abs_le.mpr (hA ht)
    exact pow_le_pow_left₀ (norm_nonneg _) (hh ε he t ht.2 hu) 2
  have hfin : volume (vdTerminalSet S X Q β) ≠ ⊤ :=
    ne_of_lt ((measure_mono hT).trans_lt measure_Icc_lt_top)
  have hVol : (volume A).toReal ≤ primeMomentC * (X:ℝ)^(4*β) :=
    (ENNReal.toReal_mono hfin (measure_mono Set.inter_subset_left)).trans
      (vdTerminalLargeMeasure S hS X Q k (by omega) hQ hSQ β hβ.le hβ' hL hU hk hscale)
  change (∫ t in A, f t) ≤ _
  apply hInt.trans
  apply (mul_le_mul_of_nonneg_right hVol hC).trans
  unfold C
  rw [mul_pow,←Real.rpow_mul_natCast hx.le]
  have heq : primeMomentC * (X:ℝ)^(4*β) * (1728^2 * (X:ℝ)^((1-c)*↑(2:ℕ))) =
      1728^2 * primeMomentC * ((X:ℝ)^(4*β)*(X:ℝ)^((1-c)*↑(2:ℕ))) := by ring
  rw [heq,←Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hxc (by norm_num; linarith))
    (by unfold primeMomentC; positivity)

end GP1201


namespace GP1201

theorem widePrimeBandUniform :
    ∃ A : ℕ, ∀ t ≥ A, ∀ K : ℕ, (K:ℝ)/20 ≤ nMean (scaleSet K t) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (manyBandsSum 1 (by decide))
  refine ⟨A,?_⟩
  intro t ht K
  let f (i : ℕ) := recipPrimes (32^(2^i*t))
  have h₁ (i : ℕ) : 1/20 ≤ f (i+1)-f i := by
    have hg : (1:ℕ) ≤ 2^i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    have h₀ := hA (2^i*t) (ht.trans (by simpa using Nat.mul_le_mul_right t hg))
    unfold f
    rw [_root_.pow_succ']
    norm_num at h₀ ⊢
    simpa [Nat.mul_assoc] using h₀
  have hh : (∑ _i ∈ range K, (1/20:ℝ)) ≤ ∑ i ∈ range K, (f (i+1)-f i) :=
    sum_le_sum fun i _ => h₁ i
  rw [sum_range_sub,sum_const,nsmul_eq_mul,card_range] at hh
  have hle : t ≤ 2^K*t := by
    have h : (1:ℕ) ≤ 2^K := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    simpa using Nat.mul_le_mul_right t h
  have hle' : (32:ℕ)^t ≤ 32^(2^K*t) := Nat.pow_le_pow_right (by decide) hle
  unfold nMean scaleSet
  rw [←recipPrimes_sub hle']
  simpa [f,div_eq_mul_inv] using hh

theorem primeSquareExplicit (A : ℕ) (hA : 2 ≤ A) (S : Finset ℕ) (hS : ∀ q ∈ S, A≤q) :
    (∑ q ∈ S, (1:ℝ)/(q:ℝ)^2) ≤ 1/((A:ℝ)-1) := by
  let L := S.sup id+1
  let f (j : ℕ) := (1:ℝ)/((A:ℝ)+j-1)
  have hSub : S ⊆ Ico A L := by
    intro q hq
    have hh := le_sup (f:=id) hq
    exact mem_Ico.mpr ⟨hS q hq,by unfold L; dsimp at hh; omega⟩
  have hA' : (2:ℝ) ≤ A := by exact_mod_cast hA
  calc
    _ ≤ ∑ q ∈ Ico A L, (1:ℝ)/(q:ℝ)^2 := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ range (L-A), (1:ℝ)/((A:ℝ)+j)^2 := by rw [sum_Ico_eq_sum_range]; simp only [Nat.cast_add]
    _ ≤ ∑ j ∈ range (L-A), (f j-f (j+1)) := by
      apply sum_le_sum
      intro j hj
      unfold f
      push_cast
      have hh : (0:ℝ) < A+j-1 := by linarith
      have hh' : (0:ℝ) < A+j := by positivity
      have hR : (1:ℝ)/(A+j-1) - 1/(A+(j+1)-1) = 1/((A+j-1)*(A+j)) := by
        rw [show (A:ℝ)+(j+1)-1=A+j by ring]
        field_simp
        ring
      rw [hR]
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) hh'.le
    _ ≤ _ := by
      rw [sum_range_sub']
      have hL : 0 ≤ f (L-A) := by unfold f; apply one_div_nonneg.mpr; linarith
      unfold f at *
      push_cast
      simp only [add_zero]
      linarith only [hL]

end GP1201

end

noncomputable section
open Filter MeasureTheory Finset
open scoped BigOperators ComplexConjugate Real
namespace GP1201

def freezeCut (X n : ℕ) : Prop := X ≤ n ∧ n < 4*X
instance freezeCutDec (X n : ℕ) : Decidable (freezeCut X n) := inferInstanceAs (Decidable (_ ∧ _))
def freezeAnchor (S : Finset ℕ) (a : ℕ → ℕ) (v : ℝ) : Prop :=
  ∀ q ∈ S, 0 < a q ∧ a q ≤ q ∧ (q:ℝ) ≤ (1+v)*(a q:ℝ)
def freezeEdges (X : ℕ) (v : ℝ) : Finset ℕ :=
  (Ico X ⌈(1+v)*(X:ℝ)⌉₊) ∪ (Ico (4*X) ⌈(1+v)*(4*(X:ℝ))⌉₊)
def freezeWide (X : ℕ) := Ico X (8*X)

theorem freezeCutEdge (X q a m : ℕ) (v : ℝ) (hv : 0 ≤ v) (ha : a ≤ q)
    (hq : (q:ℝ) ≤ (1+v)*(a:ℝ)) (h : ¬ (freezeCut X (q*m) ↔ freezeCut X (a*m))) :
    q*m ∈ freezeEdges X v := by
  have hAQ : a*m ≤ q*m := Nat.mul_le_mul_right m ha
  have hQ : ((q*m:ℕ):ℝ) ≤ (1+v)*((a*m:ℕ):ℝ) := by
    push_cast
    calc
      _ ≤ ((1+v)*(a:ℝ))*(m:ℝ) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by ring
  have hpos : 0 < 1+v := by linarith
  by_cases hE : freezeCut X (q*m)
  · have hF : ¬ freezeCut X (a*m) := fun hF => h (by simp [hE,hF])
    have hn : a*m < X := by
      unfold freezeCut at hE hF
      omega
    apply mem_union.mpr
    left
    apply mem_Ico.mpr
    refine ⟨hE.1,Nat.lt_ceil.mpr ?_⟩
    exact hQ.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast hn) hpos)
  · have hF : freezeCut X (a*m) := by
      by_contra hf
      exact h (by simp [hE,hf])
    have hn : 4*X ≤ q*m := by
      unfold freezeCut at hE hF
      omega
    apply mem_union.mpr
    right
    apply mem_Ico.mpr
    refine ⟨hn,Nat.lt_ceil.mpr ?_⟩
    exact hQ.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast hF.2) hpos)

theorem freezeInsideWide (X q a m : ℕ) (v : ℝ) (hv : v ≤ 1) (ha : a ≤ q)
    (hq : (q:ℝ) ≤ (1+v)*(a:ℝ)) (hF : freezeCut X (a*m)) :
    q*m ∈ freezeWide X := by
  apply mem_Ico.mpr
  refine ⟨hF.1.trans (Nat.mul_le_mul_right m ha),?_⟩
  have hQ : ((q*m:ℕ):ℝ) ≤ (1+v)*((a*m:ℕ):ℝ) := by
    push_cast
    calc
      _ ≤ ((1+v)*(a:ℝ))*(m:ℝ) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by ring
  have hh : ((q*m:ℕ):ℝ) < 8*(X:ℝ) := by
    have hc : ((a*m:ℕ):ℝ) < 4*(X:ℝ) := by exact_mod_cast hF.2
    have h := mul_le_mul_of_nonneg_right (show 1+v ≤ (2:ℝ) by linarith) (show (0:ℝ) ≤ ((a*m:ℕ):ℝ) by positivity)
    linarith
  exact_mod_cast hh

theorem freezeEdgeCard (X : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    ((freezeEdges X v).card : ℝ) ≤ 5*v*X+2 := by
  have hI (N : ℕ) : ((Ico N ⌈(1+v)*(N:ℝ)⌉₊).card:ℝ) ≤ v*N+1 := by
    have h₀ : (N:ℝ) ≤ (1+v)*(N:ℝ) := by nlinarith
    have h₁ : N ≤ ⌈(1+v)*(N:ℝ)⌉₊ := by
      exact_mod_cast h₀.trans (Nat.le_ceil ((1+v)*(N:ℝ)))
    rw [Nat.card_Ico,Nat.cast_sub h₁]
    have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (1+v)*(N:ℝ) by positivity)
    linarith
  have hC : (freezeEdges X v).card ≤ (Ico X ⌈(1+v)*(X:ℝ)⌉₊).card +
      (Ico (4*X) ⌈(1+v)*(4*(X:ℝ))⌉₊).card := card_union_le _ _
  apply (Nat.cast_le.mpr hC).trans
  push_cast
  have h₁ := hI X
  have h₂ := hI (4*X)
  push_cast at h₂
  linarith

end GP1201

namespace GP1201

def freezeWeight (X : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ q ∈ sDiv S n, if freezeCut X (a q*(n/q)) then ramWeight S (n/q) else 0
def freezeOrigWeight (X : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  if freezeCut X n then ramAmp S n else 0
def freezeGap (X : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) :=
  freezeOrigWeight X S n - freezeWeight X S a n

theorem freezeGapExpand (X : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) :
    freezeGap X S a n =
      ∑ q ∈ sDiv S n,
        ((if freezeCut X n then ramWeight S (n/q) else 0) -
        (if freezeCut X (a q*(n/q)) then ramWeight S (n/q) else 0)) := by
  unfold freezeGap freezeOrigWeight freezeWeight ramAmp
  rw [sum_sub_distrib]
  by_cases hn : freezeCut X n <;> simp [hn]

theorem freezeGapZero (X : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (hA : freezeAnchor S a v) (hn : n ∉ freezeEdges X v) : freezeGap X S a n = 0 := by
  rw [freezeGapExpand]
  apply sum_eq_zero
  intro q hq
  obtain ⟨hq',hd⟩ := mem_filter.mp hq
  have he : q*(n/q) = n := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hd
  have hh : freezeCut X n ↔ freezeCut X (a q*(n/q)) := by
    by_contra hb
    apply hn
    obtain ⟨h₁,h₂,h₃⟩ := hA q hq'
    exact he ▸ freezeCutEdge X q (a q) (n/q) v hv h₂ h₃ (by simpa only [he] using hb)
  by_cases h : freezeCut X n
  · simp [h,hh.mp h]
  · simp [h,hh.not.mp h]

theorem freezeGapAbs (X : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (a : ℕ → ℕ) (n : ℕ) :
    |freezeGap X S a n| ≤ 1 := by
  rw [freezeGapExpand]
  apply ((abs_sum_le_sum_abs _ _).trans ?_).trans (ramBounds hS n).2
  change _ ≤ ∑ q ∈ sDiv S n, ramWeight S (n/q)
  apply sum_le_sum
  intro q hq
  have hp : 0 ≤ ramWeight S (n/q) := by unfold ramWeight; positivity
  by_cases hn : freezeCut X n <;> by_cases hm : freezeCut X (a q*(n/q)) <;>
    simp [hn,hm,hp,abs_of_nonneg hp]

def freezeExactDP (X : ℕ) (S : Finset ℕ) (b : ℕ → ℂ) (t : ℝ) :=
  DP (W X) (fun n => b n * (ramAmp S n : ℂ)) t
def freezeApproxDP (X : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (b : ℕ → ℂ) (t : ℝ) :=
  DP (freezeWide X) (fun n => b n * (freezeWeight X S a n : ℂ)) t

theorem freezeDPDiff (X : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (b : ℕ → ℂ) (t v : ℝ)
    (hv : 0 ≤ v) (hA : freezeAnchor S a v) :
    freezeExactDP X S b t - freezeApproxDP X S a b t =
      DP ((freezeWide X) ∩ freezeEdges X v) (fun n => b n * (freezeGap X S a n : ℂ)) t := by
  let L := freezeWide X
  have hw : (L.filter (freezeCut X)) = W X := by
    ext n
    simp only [L,freezeWide,W,freezeCut,mem_filter,mem_Ico]
    omega
  have h₁ : freezeExactDP X S b t = DP L (fun n => b n * (freezeOrigWeight X S n : ℂ)) t := by
    unfold freezeExactDP DP
    rw [←hw,sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases h : freezeCut X n <;> simp [freezeOrigWeight,h]
  rw [h₁]
  unfold freezeApproxDP DP
  change (∑ n ∈ L, b n * (freezeOrigWeight X S n : ℂ) * unitPhase t n) -
    (∑ n ∈ L, b n * (freezeWeight X S a n : ℂ) * unitPhase t n) =
      ∑ n ∈ L ∩ freezeEdges X v, b n * (freezeGap X S a n : ℂ) * unitPhase t n
  have he : L ∩ freezeEdges X v = L.filter (fun n => n ∈ freezeEdges X v) := by ext n; simp
  rw [he,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  rw [←sub_mul,←mul_sub,←Complex.ofReal_sub]
  change b n *(freezeGap X S a n : ℂ) * unitPhase t n = _
  split
  · rfl
  · rename_i h
    rw [freezeGapZero X S a n v hv hA h]
    simp

def freezeErrC : ℝ := 64*Real.exp 1*Real.sqrt π

theorem freezeErrorMVT (X : ℕ) (hX : 0 < X) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (a : ℕ → ℕ) (b : ℕ → ℂ) (hb : ∀ n ∈ freezeWide X, ‖b n‖ ≤ 1)
    (U v : ℝ) (hv : 0 ≤ v) (hU : U ≤ 16*X) (hA : freezeAnchor S a v) :
    (∫ t in Set.Icc (-U) U, ‖freezeExactDP X S b t - freezeApproxDP X S a b t‖^2) ≤
      freezeErrC * X * (5*v*X+2) := by
  let E := freezeWide X ∩ freezeEdges X v
  let c (n : ℕ) := b n * (freezeGap X S a n : ℂ)
  have he (t : ℝ) : freezeExactDP X S b t - freezeApproxDP X S a b t = DP E c t :=
    freezeDPDiff X S a b t v hv hA
  simp_rw [he]
  have hs : ∀ n ∈ E, 0 < n ∧ (n:ℝ) ≤ 8*(X:ℝ) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_inter.mp hn).1
    exact ⟨hX.trans_le hl,by exact_mod_cast hu.le⟩
  have hm := dp_interval E c U (8*X) (by positivity) (by linarith) hs
  have hc : (∑ n ∈ E, ‖c n‖^2) ≤ (E.card:ℝ) := by
    have hu : ∀ n ∈ E, ‖c n‖ ≤ 1 := by
      intro n hn
      unfold c
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      simpa using mul_le_mul (hb n (mem_inter.mp hn).1) (freezeGapAbs X S hS a n) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [←mul_one (E.card:ℝ),←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro n hn
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hu n hn) 2
  have hC : (E.card:ℝ) ≤ 5*v*X+2 :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (freezeEdgeCard X v hv)
  apply hm.trans
  apply (mul_le_mul_of_nonneg_left (hc.trans hC) (by positivity)).trans_eq
  unfold freezeErrC
  ring

end GP1201


namespace GP1201

theorem freezeWeightAll (X : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) :
    (freezeWeight X S a n:ℂ) =
      ∑ q ∈ S, if q ∣ n ∧ freezeCut X (a q*(n/q)) then (ramWeight S (n/q):ℂ) else 0 := by
  unfold freezeWeight sDiv
  rw [Complex.ofReal_sum,sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases hd : q ∣ n <;> by_cases hc : freezeCut X (a q*(n/q)) <;> simp [hd,hc]

theorem freezeApproxFactor (X : ℕ) (hX : 0 < X) (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q)
    (a : ℕ → ℕ) (b : ℕ → ℂ) (t v : ℝ) (hv : v ≤ 1) (hA : freezeAnchor S a v) :
    freezeApproxDP X S a b t =
      ∑ q ∈ S, unitPhase t q *
        ∑ m ∈ cof X (a q), (b (q*m) * (ramWeight S m : ℂ)) * unitPhase t m := by
  have he : freezeApproxDP X S a b t =
      ∑ q ∈ S, ∑ n ∈ (freezeWide X).filter (fun n => q ∣ n ∧ freezeCut X (a q*(n/q))),
        b n * (ramWeight S (n/q):ℂ) * unitPhase t n := by
    unfold freezeApproxDP DP
    change (∑ n ∈ freezeWide X, b n * (freezeWeight X S a n:ℂ) * unitPhase t n) = _
    simp only [freezeWeightAll,mul_sum,sum_mul]
    simp_rw [mul_ite,ite_mul,mul_zero,zero_mul]
    rw [sum_comm]
    simp only [←sum_filter]
  rw [he]
  refine sum_congr rfl fun q hq => ?_
  have hq' := hS q hq
  obtain ⟨ha,hqa,hu⟩ := hA q hq
  rw [mul_sum]
  symm
  apply sum_bij (fun m _ => q*m)
  · intro m hm
    have hc : freezeCut X (a q*m) := mem_Ico.mp ((cofMem X (a q) m hX ha).mp hm)
    refine mem_filter.mpr ⟨freezeInsideWide X q (a q) m v hv hqa hu hc,dvd_mul_right _ _,?_⟩
    rwa [Nat.mul_div_cancel_left _ hq']
  · intro m hm n hn he
    exact Nat.eq_of_mul_eq_mul_left hq' he
  · intro n hn
    obtain ⟨_,hd,hc⟩ := mem_filter.mp hn
    have he : q*(n/q) = n := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hd
    exact ⟨n/q,(cofMem X (a q) (n/q) hX ha).mpr (mem_Ico.mpr hc),he⟩
  · intro m hm
    have hc : freezeCut X (a q*m) := mem_Ico.mp ((cofMem X (a q) m hX ha).mp hm)
    have hm' : 0 < m := by
      by_contra! h
      have hh := hc.1
      simp [show m=0 by omega] at hh
      omega
    rw [Nat.mul_div_cancel_left _ hq',unitPhaseMul' q m hq' hm']
    ring

theorem freezeFactorBins (X : ℕ) (hX : 0 < X) (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q)
    (a : ℕ → ℕ) (b c : ℕ → ℂ) (hb : ∀ q ∈ S, ∀ m ∈ cof X (a q), b (q*m) = c m)
    (t v : ℝ) (hv : v ≤ 1) (hA : freezeAnchor S a v) :
    freezeApproxDP X S a b t =
      ∑ Q ∈ S.image a, plainSet (S.filter (fun q => a q = Q)) t *
        DP (cof X Q) (fun m => c m * (ramWeight S m:ℂ)) t := by
  rw [freezeApproxFactor X hX S hS a b t v hv hA]
  have he : (∑ q ∈ S, unitPhase t q * ∑ m ∈ cof X (a q), (b (q*m) * (ramWeight S m : ℂ)) * unitPhase t m) =
      ∑ q ∈ S, unitPhase t q * DP (cof X (a q)) (fun m => c m*(ramWeight S m:ℂ)) t := by
    apply sum_congr rfl
    intro q hq
    unfold DP
    congr 1
    exact sum_congr rfl fun m hm => by rw [hb q hq m hm]; rfl
  rw [he,←sum_fiberwise_of_maps_to (t:=S.image a) (fun q hq => mem_image.mpr ⟨q,hq,rfl⟩)]
  apply sum_congr rfl
  intro Q hQ
  unfold plainSet
  rw [sum_mul]
  exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]

theorem freezeExactIndicator (X : ℕ) (S E : Finset ℕ) (hE : E ⊆ W X) (t : ℝ) :
    freezeExactDP X S (fun n => if n ∈ E then 1 else 0) t = ramApprox S E t := by
  unfold freezeExactDP ramApprox DP
  have he : (W X).filter (fun n => n ∈ E) = E := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hE h,h⟩⟩
  simp only [ite_mul,one_mul,zero_mul,←sum_filter,he]

end GP1201


namespace GP1201

theorem freezeIndicatorMVT (X : ℕ) (hX : 0 < X) (S E : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (hE : E ⊆ W X) (a : ℕ → ℕ) (U v : ℝ) (hv : 0 ≤ v) (hU : U ≤ 8*X) (hA : freezeAnchor S a v) :
    (∫ t in Set.Icc (-U) U, ‖plainSet E t - freezeApproxDP X S a (fun n => if n ∈ E then 1 else 0) t‖^2) ≤
      2*(ramC * X * (roughOrSquare S E).card) + 2*(freezeErrC * X * (5*v*X+2)) := by
  let A := Set.Icc (-U) U
  let b (n : ℕ) : ℂ := if n ∈ E then 1 else 0
  let f (t : ℝ) := plainSet E t - ramApprox S E t
  let g (t : ℝ) := freezeExactDP X S b t - freezeApproxDP X S a b t
  have hb : ∀ n ∈ freezeWide X, ‖b n‖ ≤ 1 := fun n _ => by unfold b; split <;> simp
  have h₁ : (∫ t in A, ‖f t‖^2) ≤ ramC * X * (roughOrSquare S E).card :=
    ramDiffMVT S E X hX hS hE U hU
  have h₂ : (∫ t in A, ‖g t‖^2) ≤ freezeErrC * X * (5*v*X+2) :=
    freezeErrorMVT X hX S hS a b hb U v hv (by linarith) hA
  have hf : IntegrableOn (fun t => ‖f t‖^2) A := by
    apply Continuous.integrableOn_Icc
    unfold f plainSet ramApprox DP unitPhase
    fun_prop
  have hg : IntegrableOn (fun t => ‖g t‖^2) A := by
    apply Continuous.integrableOn_Icc
    unfold g freezeExactDP freezeApproxDP DP
    fun_prop
  have hh (t : ℝ) : plainSet E t - freezeApproxDP X S a b t = f t + g t := by
    unfold f g b
    rw [freezeExactIndicator X S E hE]
    abel
  change (∫ t in A, ‖plainSet E t - freezeApproxDP X S a b t‖^2) ≤ _
  simp_rw [hh]
  calc
    _ ≤ ∫ t in A, 2*‖f t‖^2+2*‖g t‖^2 := by
      have hm : Continuous (fun t => ‖f t + g t‖^2) := by
        unfold f g plainSet ramApprox freezeExactDP freezeApproxDP DP unitPhase
        fun_prop
      apply setIntegral_mono_on hm.integrableOn_Icc ((hf.const_mul (2:ℝ)).add (hg.const_mul (2:ℝ))) measurableSet_Icc
      intro t ht
      dsimp only [Pi.add_apply]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      nlinarith [sq_nonneg (‖f t‖- ‖g t‖)]
    _ = 2*(∫ t in A, ‖f t‖^2)+2*(∫ t in A, ‖g t‖^2) := by
      rw [integral_add (hf.const_mul (2:ℝ)) (hg.const_mul (2:ℝ)),integral_const_mul,integral_const_mul]
    _ ≤ _ := add_le_add (by linarith) (by linarith)

def freezeHasPrime (T : Finset ℕ) (n : ℕ) : Prop := ∃ q ∈ T, q ∣ n
def freezeLarge (ε : ℝ) (X n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ cutoff ε X < (p:ℝ) ∧ p ∣ n

theorem freezeHasPrimeInvariant (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (q : ℕ) (hq : q.Prime)
    (hq' : q ∉ T) (m : ℕ) :
    freezeHasPrime T (q*m) ↔ freezeHasPrime T m := by
  constructor
  · intro hm
    obtain ⟨p,hp,hd⟩ := hm
    refine ⟨p,hp,?_⟩
    rcases (hT p hp).dvd_mul.mp hd with hl|hr
    · have h := (Nat.prime_dvd_prime_iff_eq (hT p hp) hq).mp hl
      exact (hq' (h ▸ hp)).elim
    · exact hr
  · rintro ⟨p,hp,hd⟩
    exact ⟨p,hp,dvd_mul_of_dvd_right hd q⟩

theorem freezeLargeInvariant (ε : ℝ) (X : ℕ) (q : ℕ) (hq : q.Prime) (hq' : (q:ℝ) ≤ cutoff ε X) (m : ℕ) :
    freezeLarge ε X (q*m) ↔ freezeLarge ε X m := by
  constructor
  · intro hm
    obtain ⟨p,hp,hpl,hd⟩ := hm
    refine ⟨p,hp,hpl,?_⟩
    rcases hp.dvd_mul.mp hd with hl|hr
    · have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hl
      exact ((not_lt_of_ge hq') (he ▸ hpl)).elim
    · exact hr
  · rintro ⟨p,hp,hl,hd⟩
    exact ⟨p,hp,hl,dvd_mul_of_dvd_right hd q⟩

theorem freezeCommonInvariant (ε : ℝ) (X : ℕ) (J : Finset (Finset ℕ)) (S : Finset ℕ)
    (hJ : ∀ T ∈ J, T ≠ S → Disjoint T S) (hP : ∀ T ∈ J, ∀ q ∈ T, q.Prime)
    (q : ℕ) (hq : q ∈ S) (hq' : q.Prime) (hq'' : (q:ℝ) ≤ cutoff ε X) (m : ℕ) :
    (freezeLarge ε X (q*m) ∧ ∀ T ∈ J, freezeHasPrime T (q*m)) ↔
      (freezeLarge ε X m ∧ ∀ T ∈ J, T ≠ S → freezeHasPrime T m) := by
  rw [freezeLargeInvariant ε X q hq' hq'' m]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro hh T hT hn
    have hne : q ∉ T := fun hv => (Finset.disjoint_left.mp (hJ T hT hn)) hv hq
    exact (freezeHasPrimeInvariant T (hP T hT) q hq' hne m).mp (hh T hT)
  · intro hh T hT
    by_cases hn : T = S
    · subst T; exact ⟨q,hq,dvd_mul_right _ _⟩
    · have hne : q ∉ T := fun hv => (Finset.disjoint_left.mp (hJ T hT hn)) hv hq
      exact (freezeHasPrimeInvariant T (hP T hT) q hq' hne m).mpr (hh T hT hn)

end GP1201


namespace GP1201

def freezeBase (P : ℕ) (v : ℝ) (i : ℕ) := ⌈(P:ℝ)*(1+v)^i⌉₊

theorem freezeLogLower (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v/2 ≤ Real.log (1+v) := by
  have hp : 0 < 1+v := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h' : v/2 ≤ v/(1+v) :=
    div_le_div_of_nonneg_left hv hp (by linarith)
  have he : v/(1+v) = 1-(1+v)⁻¹ := by field_simp; ring
  rw [he] at h'
  linarith

theorem freezeBaseZero (P : ℕ) (v : ℝ) : freezeBase P v 0 = P := by
  simp [freezeBase]

theorem freezeBaseUpper (P : ℕ) (v : ℝ) (i q : ℕ) (hv : 0 ≤ v)
    (hq : q < freezeBase P v (i+1)) :
    (q:ℝ) ≤ (1+v)*(freezeBase P v i:ℝ) := by
  have hh := Nat.lt_ceil.mp hq
  rw [pow_succ] at hh
  have ha := Nat.le_ceil ((P:ℝ)*(1+v)^i)
  have h₀ : 0 ≤ 1+v := by linarith
  calc
    _ ≤ (1+v)*((P:ℝ)*(1+v)^i) := hh.le.trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left ha h₀

theorem freezeBinCover (P Q : ℕ) (hP : 0 < P) (hPQ : P ≤ Q) (v : ℝ) (hv : 0 < v) (hv' : v ≤ 1) :
    ∃ K : ℕ, (K:ℝ) ≤ 2*Real.log ((Q:ℝ)/P)/v+1 ∧
      ∀ q ∈ Icc P Q, ∃ i < K, freezeBase P v i ≤ q ∧ q < freezeBase P v (i+1) := by
  let ℓ := Real.log ((Q:ℝ)/P)/Real.log (1+v)
  let K := ⌊ℓ⌋₊+1
  have hP' : (0:ℝ) < P := by positivity
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hP.trans_le hPQ
  have hratio : (1:ℝ) ≤ (Q:ℝ)/P := (le_div_iff₀ hP').mpr (by simp; exact_mod_cast hPQ)
  have hvLog : 0 < Real.log (1+v) := Real.log_pos (by linarith)
  have hℓ : 0 ≤ ℓ := div_nonneg (Real.log_nonneg hratio) hvLog.le
  have hK : 0 < K := Nat.succ_pos _
  refine ⟨K,?_ ,?_⟩
  · have hh := Nat.floor_le hℓ
    change ((⌊ℓ⌋₊+1:ℕ):ℝ) ≤ _
    push_cast
    apply add_le_add_left (hh.trans ?_) (1:ℝ)
    unfold ℓ
    have hu := freezeLogLower v hv.le hv'
    calc
      _ ≤ Real.log ((Q:ℝ)/P)/(v/2) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hratio) (by positivity) hu
      _ = _ := by ring
  · intro q hq
    have hTop : Q < freezeBase P v K := by
      apply Nat.lt_ceil.mpr
      have hh := Nat.lt_floor_add_one ℓ
      have hK' : ℓ < (K:ℝ) := by simpa [K] using hh
      have hLog := (div_lt_iff₀ hvLog).mp hK'
      rw [Real.log_div hQ'.ne' hP'.ne'] at hLog
      have hhi : Real.log (Q:ℝ) < Real.log ((P:ℝ)*(1+v)^K) := by
        rw [Real.log_mul hP'.ne' (by positivity : (1+v)^K ≠ 0),Real.log_pow]
        linarith
      exact (Real.log_lt_log_iff hQ' (by positivity)).mp hhi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    have hex : ∃ i : ℕ, q < freezeBase P v (i+1) :=
      ⟨K-1, by simpa [show K-1+1=K by omega] using hu.trans_lt hTop⟩
    let i := Nat.find hex
    have hi₀ : i ≤ K-1 := Nat.find_min' hex (by simpa [show K-1+1=K by omega] using hu.trans_lt hTop)
    refine ⟨i,by omega,?_ ,Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos i with hi|hi
    · rw [hi,freezeBaseZero]
      exact hl
    · by_contra! h
      have hn := Nat.find_min hex (m:=i-1) (by omega : i-1 < i)
      exact hn (by simpa [show i-1+1=i by omega] using h)

theorem freezeChooseAnchors (S : Finset ℕ) (P Q : ℕ) (hP : 0 < P) (hPQ : P ≤ Q)
    (hS : S ⊆ Icc P Q) (v : ℝ) (hv : 0 < v) (hv' : v ≤ 1) :
    ∃ a : ℕ → ℕ, freezeAnchor S a v ∧
      ((S.image a).card:ℝ) ≤ 2*Real.log ((Q:ℝ)/P)/v+1 := by
  obtain ⟨K,hK,hCover⟩ := freezeBinCover P Q hP hPQ v hv hv'
  classical
  let ind (q : ℕ) := if h : q ∈ S then Classical.choose (hCover q (hS h)) else 0
  let a (q : ℕ) := freezeBase P v (ind q)
  have hQ (q : ℕ) (hq : q ∈ S) :
      ind q < K ∧ a q ≤ q ∧ q < freezeBase P v (ind q+1) := by
    simpa [a,ind,hq] using Classical.choose_spec (hCover q (hS hq))
  refine ⟨a,?_ ,?_⟩
  · intro q hq
    obtain ⟨_,ha,hb⟩ := hQ q hq
    have hh : 0 < freezeBase P v (ind q) := by
      have he := Nat.le_ceil ((P:ℝ)*(1+v)^ind q)
      have h₀ : (0:ℝ) < (freezeBase P v (ind q):ℝ) := (by positivity : 0 < (P:ℝ)*(1+v)^ind q).trans_le he
      exact_mod_cast h₀
    exact ⟨hh,ha,freezeBaseUpper P v (ind q) q hv.le hb⟩
  · have hsub : S.image a ⊆ (range K).image (freezeBase P v) := by
      intro A hA
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hA
      exact mem_image.mpr ⟨ind q,mem_range.mpr (hQ q hq).1,rfl⟩
    apply (Nat.cast_le.mpr ((card_le_card hsub).trans (Finset.card_image_le.trans_eq (card_range K)))).trans
    exact hK

theorem freezeAnchorsPower (S : Finset ℕ) (P Q : ℕ) (hP : 0 < P) (hPQ : P ≤ Q)
    (hS : S ⊆ Icc P Q) (δ : ℝ) (hδ : 0 < δ)
    (hlog : Real.log ((Q:ℝ)/P) ≤ (P:ℝ)^(δ/64)) :
    ∃ a : ℕ → ℕ, freezeAnchor S a ((P:ℝ)^(-δ/64)) ∧
      ((S.image a).card:ℝ) ≤ 3*(P:ℝ)^(δ/32) := by
  let v := (P:ℝ)^(-δ/64)
  have hP₀ : (0:ℝ) < P := by positivity
  have hP₁ : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1 := by
    unfold v
    exact (Real.rpow_le_rpow_of_exponent_le hP₁ (by linarith : -δ/64 ≤ 0)).trans_eq (Real.rpow_zero _)
  obtain ⟨a,ha,hk⟩ := freezeChooseAnchors S P Q hP hPQ hS v hv hv'
  refine ⟨a,ha,hk.trans ?_⟩
  have h₁ : 2*Real.log ((Q:ℝ)/P)/v ≤ 2*(P:ℝ)^(δ/32) := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2)) hv.le).trans_eq
    unfold v
    rw [mul_div_assoc,←Real.rpow_sub hP₀]
    congr 2
    ring
  have h₂ : (1:ℝ) ≤ (P:ℝ)^(δ/32) :=
    (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hP₁ (by positivity))
  linarith

end GP1201


namespace GP1201

theorem freezeAdjacentIntegral (S R : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (k P N : ℕ) (hP : 0 < P) (hN : 0 < N) (hSN : ∀ q ∈ S, q ≤ P)
    (hR : R ⊆ Icc 1 N) (b : ℕ → ℂ) (hb : ∀ r ∈ R, ‖b r‖ ≤ 1) (T C B : ℝ)
    (_hC : 0 ≤ C) (hB : 0 < B) (F : ℝ → ℂ) (hF : Continuous F)
    (A : Set ℝ) (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (-T) T ∩ {t | B ≤ ‖plainSet S t‖})
    (hSmall : ∀ t ∈ A, ‖F t‖ ≤ C) :
    (∫ t in A, ‖F t * DP R b t‖^2) ≤
      C^2 * (primeMomentC * max T ((P:ℝ)^k * N) * N * (S.card:ℝ)^k *
        ((k:ℝ) + ∑ q ∈ S, (q:ℝ)⁻¹)^k / B^(2*k)) := by
  let V := Set.Icc (-T) T ∩ {t | B ≤ ‖plainSet S t‖}
  let g (t : ℝ) := ‖DP R b t‖^2
  have hg : Continuous g := by unfold g DP; fun_prop
  have hfg : Continuous (fun t => ‖F t * DP R b t‖^2) := by
    unfold DP
    fun_prop
  have hs : V ⊆ Set.Icc (-T) T := Set.inter_subset_left
  have hA' : A ⊆ Set.Icc (-T) T := hsub.trans hs
  have hi : IntegrableOn g A := hg.integrableOn_Icc.mono_set hA'
  have hi' : IntegrableOn g V := hg.integrableOn_Icc.mono_set hs
  have hM : (∫ t in A, g t) ≤ ∫ t in V, g t :=
    setIntegral_mono_set hi' (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hsub h)
  calc
    _ ≤ ∫ t in A, C^2 * g t := by
      apply setIntegral_mono_on (hfg.integrableOn_Icc.mono_set hA') (hi.const_mul _) hA
      intro t ht
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hSmall t ht) 2) (sq_nonneg _)
    _ = C^2 * ∫ t in A, g t := by rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hM.trans (mulMomentLargeValues S R hS k P N hP hN hSN hR b hb T B hB)) (by positivity)

theorem freezeAdjacentNumeric (X Y P N k : ℕ) (hX : 0 < X) (hY : 0 < Y) (hP : 0 < P)
    (T α β d : ℝ) (hT : T ≤ X) (hβ : β ≤ 1/2) (_hd : 0 ≤ d)
    (hN : (N:ℝ) ≤ 4*(X:ℝ)/Y) (hYk : (Y:ℝ) ≤ (P:ℝ)^k)
    (hkY : (P:ℝ)^k ≤ (P:ℝ)*Y)
    (hPsmall : (P:ℝ) ≤ (Y:ℝ)^d) (hksmall : ((k:ℝ)+2)^k ≤ (Y:ℝ)^d) :
    ((Y:ℝ)^(1-α))^2 *
        (primeMomentC * max T ((P:ℝ)^k*N) * N * (P:ℝ)^k *
          ((k:ℝ)+2)^k / ((P:ℝ)^(1-β))^(2*k)) ≤
      16*primeMomentC*(X:ℝ)^2*(Y:ℝ)^(2*(β-α)+2*d) := by
  let x : ℝ := X
  let y : ℝ := Y
  let p : ℝ := P
  let n : ℝ := N
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hp : 0 < p := by unfold p; positivity
  have hp' : 1 ≤ p := by change (1:ℝ) ≤ (P:ℝ); exact_mod_cast hP
  have hC : 0 ≤ primeMomentC := by unfold primeMomentC; positivity
  have hMax : max T (p^k*n) ≤ 4*p*x := by
    apply max_le
    · have hp4 : (1:ℝ) ≤ 4*p := by linarith
      have hh := mul_le_mul_of_nonneg_right hp4 hx.le
      linarith
    · have hh := mul_le_mul hkY hN (by positivity) (by positivity)
      apply hh.trans_eq
      field_simp
      ring
  have hPk : p^k / (p^(1-β))^(2*k) = (p^k)^(-1+2*β) := by
    rw [←Real.rpow_natCast p k,←Real.rpow_mul_natCast hp.le,←Real.rpow_sub hp,
      ←Real.rpow_mul hp.le]
    congr 1
    push_cast
    ring
  have hPow₁ : (p^k)^(-1+2*β) ≤ y^(-1+2*β) :=
    Real.rpow_le_rpow_of_nonpos hy hYk (by linarith)
  change (y^(1-α))^2 * (primeMomentC * max T (p^k*n) * n * p^k *
      ((k:ℝ)+2)^k / (p^(1-β))^(2*k)) ≤ 16*primeMomentC*x^2*y^(2*(β-α)+2*d)
  have he : primeMomentC * max T (p^k*n) * n * p^k * ((k:ℝ)+2)^k / (p^(1-β))^(2*k) =
      primeMomentC * max T (p^k*n) * n * ((p^k)/(p^(1-β))^(2*k)) * ((k:ℝ)+2)^k := by ring
  rw [he,hPk]
  have hA : 0 ≤ max T (p^k*n) := (by positivity : 0 ≤ p^k*n).trans (le_max_right _ _)
  have h1 : primeMomentC * max T (p^k*n) * n ≤ primeMomentC * (4*p*x) * (4*x/y) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hMax hC) hN (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hPow₁ (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hksmall (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left h3 (by positivity)).trans
  have h4 : p * y^d ≤ y^d*y^d := mul_le_mul_of_nonneg_right hPsmall (by positivity)
  have hForm : (y^(1-α))^2*(primeMomentC*(4*p*x)*(4*x/y)*y^(-1+2*β)*y^d) =
      (16*primeMomentC*x^2*(y^(1-α))^2*y^(-2+2*β)) * (p*y^d) := by
    have hh : y^(-1+2*β)/y = y^(-2+2*β) := by
      conv_lhs => arg 2; rw [←Real.rpow_one y]
      rw [←Real.rpow_sub hy]
      congr 1
      ring
    rw [←hh]
    ring
  rw [hForm]
  apply (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq
  rw [←Real.rpow_mul_natCast hy.le]
  have heq : 16*primeMomentC*x^2*y^((1-α)*(2:ℕ))*y^(-2+2*β)*(y^d*y^d) =
      16*primeMomentC*x^2*(y^((1-α)*(2:ℕ))*y^(-2+2*β)*(y^d*y^d)) := by ring
  rw [heq,←Real.rpow_add hy,←Real.rpow_add hy,←Real.rpow_add hy]
  congr 2
  norm_num
  ring

end GP1201


namespace GP1201

theorem freezeExactOn (X : ℕ) (S : Finset ℕ) (b c : ℕ → ℂ)
    (h : ∀ n ∈ W X, b n = c n) (t : ℝ) :
    freezeExactDP X S b t = freezeExactDP X S c t := by
  unfold freezeExactDP DP
  exact sum_congr rfl fun n hn => by simp only [h n hn]

theorem freezeIndicatorMVTGeneral (X : ℕ) (hX : 0 < X) (S E : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (hE : E ⊆ W X) (a : ℕ → ℕ) (b : ℕ → ℂ)
    (hb : ∀ n ∈ freezeWide X, ‖b n‖ ≤ 1) (hbE : ∀ n ∈ W X, b n = if n ∈ E then 1 else 0)
    (U v : ℝ) (hv : 0 ≤ v) (hU : U ≤ 8*X) (hA : freezeAnchor S a v) :
    (∫ t in Set.Icc (-U) U, ‖plainSet E t - freezeApproxDP X S a b t‖^2) ≤
      2*(ramC * X * (roughOrSquare S E).card) + 2*(freezeErrC * X * (5*v*X+2)) := by
  let A := Set.Icc (-U) U
  let f (t : ℝ) := plainSet E t - ramApprox S E t
  let g (t : ℝ) := freezeExactDP X S b t - freezeApproxDP X S a b t
  have h₁ : (∫ t in A, ‖f t‖^2) ≤ ramC * X * (roughOrSquare S E).card :=
    ramDiffMVT S E X hX hS hE U hU
  have h₂ : (∫ t in A, ‖g t‖^2) ≤ freezeErrC * X * (5*v*X+2) :=
    freezeErrorMVT X hX S hS a b hb U v hv (by linarith) hA
  have hf : IntegrableOn (fun t => ‖f t‖^2) A := by
    apply Continuous.integrableOn_Icc
    unfold f plainSet ramApprox DP unitPhase
    fun_prop
  have hg : IntegrableOn (fun t => ‖g t‖^2) A := by
    apply Continuous.integrableOn_Icc
    unfold g freezeExactDP freezeApproxDP DP
    fun_prop
  have hh (t : ℝ) : plainSet E t - freezeApproxDP X S a b t = f t + g t := by
    unfold f g
    rw [freezeExactOn X S b _ hbE,freezeExactIndicator X S E hE]
    abel
  change (∫ t in A, ‖plainSet E t - freezeApproxDP X S a b t‖^2) ≤ _
  simp_rw [hh]
  calc
    _ ≤ ∫ t in A, 2*‖f t‖^2+2*‖g t‖^2 := by
      have hm : Continuous (fun t => ‖f t + g t‖^2) := by
        unfold f g plainSet ramApprox freezeExactDP freezeApproxDP DP unitPhase
        fun_prop
      apply setIntegral_mono_on hm.integrableOn_Icc ((hf.const_mul (2:ℝ)).add (hg.const_mul (2:ℝ))) measurableSet_Icc
      intro t ht
      dsimp only [Pi.add_apply]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      nlinarith [sq_nonneg (‖f t‖- ‖g t‖)]
    _ = 2*(∫ t in A, ‖f t‖^2)+2*(∫ t in A, ‖g t‖^2) := by
      rw [integral_add (hf.const_mul (2:ℝ)) (hg.const_mul (2:ℝ)),integral_const_mul,integral_const_mul]
    _ ≤ _ := add_le_add (by linarith) (by linarith)

noncomputable def freezeMiss (E : Finset ℕ) (J : Finset (Finset ℕ)) : Finset ℕ := by
  classical
  exact E.filter (fun n => ¬ ∀ T ∈ J, freezeHasPrime T n)

theorem freezeCommonLost (E : Finset ℕ) (J : Finset (Finset ℕ)) (N : ℕ) (hE : E ⊆ Ioc 0 N)
    (hP : ∀ T ∈ J, ∀ q ∈ T, q.Prime) (hM : ∀ T ∈ J, 0 < nMean T) :
    ((freezeMiss E J).card : ℝ) ≤
      ∑ T ∈ J, ((N:ℝ)+2*T.card)/nMean T := by
  classical
  unfold freezeMiss
  let B (T : Finset ℕ) := (Ioc 0 N).filter ((wheel T).Coprime ·)
  have he : E.filter (fun n => ¬ ∀ T ∈ J, freezeHasPrime T n) ⊆ J.biUnion B := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_filter.mp hn
    push Not at hu
    obtain ⟨T,hT,hN⟩ := hu
    have hc : (wheel T).Coprime n := (wheelCoprime (hP T hT) n).mpr
      (fun p hp hd => hN ⟨p,hp,hd⟩)
    exact mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨hE hl,hc⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans
  push_cast
  exact sum_le_sum fun T hT => roughVariance T (hP T hT) N (hM T hT)

theorem freezeSquaresOnly (S E : Finset ℕ) (N P : ℕ) (hP : 2 ≤ P)
    (hS : ∀ q ∈ S, q.Prime ∧ P ≤ q) (hE : E ⊆ Icc 1 N) (hSel : ∀ n ∈ E, freezeHasPrime S n) :
    ((roughOrSquare S E).card : ℝ) ≤ (N:ℝ)/((P:ℝ)-1) := by
  let B := S.biUnion (fun q => E.filter (q^2 ∣ ·))
  have he : roughOrSquare S E ⊆ B := by
    intro n hn
    obtain ⟨he,hc⟩ := mem_filter.mp hn
    rcases hc with hR|hQ
    · obtain ⟨q,hq,hd⟩ := hSel n he
      exact (((wheelCoprime (fun q hq => (hS q hq).1) n).mp hR q hq) hd).elim
    · obtain ⟨q,hq,hd⟩ := hQ
      exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨he,hd⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card he).trans (card_biUnion_le :
    B.card ≤ ∑ q ∈ S, (E.filter (q^2 ∣ ·)).card))).trans
  push_cast
  calc
    _ ≤ ∑ q ∈ S, (N:ℝ)/(q:ℝ)^2 :=
      sum_le_sum (fun q _ => (divisorCofactorCount E N (q^2) hE).trans_eq (by push_cast; ring))
    _ ≤ _ := by
      simp only [div_eq_mul_inv,←mul_sum]
      simpa only [one_div] using mul_le_mul_of_nonneg_left (primeSquareExplicit P hP S (fun q hq => (hS q hq).2)) (show 0 ≤ (N:ℝ) by positivity)

noncomputable def freezeCommonDP (X : ℕ) (ε : ℝ) (J : Finset (Finset ℕ)) (n : ℕ) : ℂ := by
  classical
  exact if freezeLarge ε X n ∧ ∀ T ∈ J, freezeHasPrime T n then 1 else 0
noncomputable def freezeReducedDP (X : ℕ) (ε : ℝ) (J : Finset (Finset ℕ)) (S : Finset ℕ) (n : ℕ) : ℂ := by
  classical
  exact if freezeLarge ε X n ∧ ∀ T ∈ J, T ≠ S → freezeHasPrime T n then 1 else 0
noncomputable def freezeCommonSet (X : ℕ) (ε : ℝ) (J : Finset (Finset ℕ)) : Finset ℕ := by
  classical
  exact (W X).filter (fun n => freezeLarge ε X n ∧ ∀ T ∈ J, freezeHasPrime T n)

theorem freezeCoreMVT (X : ℕ) (hX : 0 < X) (ε : ℝ) (J : Finset (Finset ℕ)) (S : Finset ℕ)
    (hJS : S ∈ J) (hJ : ∀ T ∈ J, T ≠ S → Disjoint T S) (hP : ∀ T ∈ J, ∀ q ∈ T, q.Prime)
    (P : ℕ) (hP₂ : 2 ≤ P) (hS : ∀ q ∈ S, P ≤ q ∧ (q:ℝ) ≤ cutoff ε X)
    (a : ℕ → ℕ) (U v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (hU : U ≤ 8*X)
    (hA : freezeAnchor S a v) :
    (∫ t in Set.Icc (-U) U,
      ‖plainSet (freezeCommonSet X ε J) t -
        ∑ Q ∈ S.image a, plainSet (S.filter (fun q => a q = Q)) t *
          DP (cof X Q) (fun m => freezeReducedDP X ε J S m * (ramWeight S m:ℂ)) t‖^2) ≤
      2 * (ramC * X * (4*(X:ℝ)/((P:ℝ)-1))) + 2*(freezeErrC * X * (5*v*X+2)) := by
  classical
  let E := freezeCommonSet X ε J
  let b := freezeCommonDP X ε J
  let c := freezeReducedDP X ε J S
  have hE : E ⊆ W X := filter_subset _ _
  have hb (n : ℕ) (hn : n ∈ freezeWide X) : ‖b n‖ ≤ 1 := by unfold b freezeCommonDP; split <;> simp
  have hbE (n : ℕ) (hn : n ∈ W X) : b n = if n ∈ E then 1 else 0 := by
    unfold b E freezeCommonDP freezeCommonSet
    simp [hn]
  have hI : ∀ q ∈ S, ∀ m ∈ cof X (a q), b (q*m) = c m := by
    intro q hq m hm
    unfold b c freezeCommonDP freezeReducedDP
    simp only [freezeCommonInvariant ε X J S hJ hP q hq (hP S hJS q hq) (hS q hq).2]
  have hf (t : ℝ) : freezeApproxDP X S a b t =
      ∑ Q ∈ S.image a, plainSet (S.filter (fun q => a q = Q)) t *
        DP (cof X Q) (fun m => c m * (ramWeight S m:ℂ)) t :=
    freezeFactorBins X hX S (fun q hq => (hP S hJS q hq).pos) a b c hI t v hv' hA
  have hh (t : ℝ) : (∑ Q ∈ S.image a, plainSet (S.filter (fun q => a q = Q)) t *
        DP (cof X Q) (fun m => freezeReducedDP X ε J S m * (ramWeight S m:ℂ)) t) =
      freezeApproxDP X S a b t := (hf t).symm
  simp_rw [hh]
  apply (freezeIndicatorMVTGeneral X hX S E (hP S hJS) hE a b hb hbE U v hv hU hA).trans
  have hE' : E ⊆ Icc 1 (4*X) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hE hn)
    exact mem_Icc.mpr ⟨by omega,hu.le⟩
  have hSel : ∀ n ∈ E, freezeHasPrime S n := by
    intro n hn
    exact (mem_filter.mp hn).2.2 S hJS
  have hu := freezeSquaresOnly S E (4*X) P hP₂ (fun q hq => ⟨hP S hJS q hq,(hS q hq).1⟩) hE' hSel
  push_cast at hu
  have h0 : 0 ≤ ramC * (X:ℝ) := by unfold ramC; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu h0) (by norm_num : 0 ≤ (2:ℝ))) le_rfl

end GP1201


namespace GP1201

theorem freezeFiniteMVT {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℂ)
    (A : Set ℝ) (hA : MeasurableSet A) (T : ℝ) (hB : A ⊆ Set.Icc (-T) T)
    (hf : ∀ i ∈ I, Continuous (f i)) :
    (∫ t in A, ‖∑ i ∈ I, f i t‖^2) ≤ (I.card:ℝ) * ∑ i ∈ I, ∫ t in A, ‖f i t‖^2 := by
  let g (i : ι) (t : ℝ) := ‖f i t‖^2
  have hg (i : ι) (hi : i ∈ I) : IntegrableOn (g i) A :=
    ((hf i hi).norm.pow 2).integrableOn_Icc.mono_set hB
  have hi : Continuous (fun t => ‖∑ i ∈ I, f i t‖^2) :=
    (continuous_finsetSum _ hf).norm.pow 2
  calc
    _ ≤ ∫ t in A, (I.card:ℝ) * ∑ i ∈ I, g i t := by
      apply setIntegral_mono_on (hi.integrableOn_Icc.mono_set hB) ((integrable_finsetSum I hg).const_mul _) hA
      intro t ht
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,g] using
        sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => ‖f i t‖)
    _ = _ := by rw [integral_const_mul,integral_finsetSum I hg]

theorem freezeCoverMVT {ι : Type*} (J : Finset ι) (V : ι → Set ℝ) (f : ℝ → ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) (hV : ∀ j ∈ J, MeasurableSet (V j))
    (hf : IntegrableOn f A) (hn : ∀ t ∈ A, 0 ≤ f t)
    (hcover : ∀ t ∈ A, ∃ j ∈ J, t ∈ V j) :
    (∫ t in A, f t) ≤ ∑ j ∈ J, ∫ t in A ∩ V j, f t := by
  classical
  let g (j : ι) := (V j).indicator f
  have hg (j : ι) (hj : j ∈ J) : IntegrableOn (g j) A := hf.indicator (hV j hj)
  calc
    _ ≤ ∫ t in A, ∑ j ∈ J, g j t := by
      apply setIntegral_mono_on hf (integrable_finsetSum J hg) hA
      intro t ht
      obtain ⟨j,hj,hjt⟩ := hcover t ht
      have hh : f t = g j t := (Set.indicator_of_mem hjt f).symm
      rw [hh]
      apply single_le_sum (f:=fun i => g i t) ?_ hj
      intro i hi
      by_cases hh : t ∈ V i <;> simp [g,hh,hn t ht]
    _ = _ := by
      rw [integral_finsetSum J hg]
      apply sum_congr rfl
      intro i hi
      unfold g
      rw [integral_indicator (hV i hi), Measure.restrict_restrict (hV i hi), Set.inter_comm]

theorem freezeStageMVT {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (f : ι → ℝ → ℂ) (V : κ → Set ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (T : ℝ) (hB : A ⊆ Set.Icc (-T) T)
    (hf : ∀ i ∈ I, Continuous (f i)) (hV : ∀ j ∈ J, MeasurableSet (V j))
    (hcover : ∀ t ∈ A, ∃ j ∈ J, t ∈ V j)
    (B : ℝ) (hpair : ∀ i ∈ I, ∀ j ∈ J, (∫ t in A ∩ V j, ‖f i t‖^2) ≤ B) :
    (∫ t in A, ‖∑ i ∈ I, f i t‖^2) ≤ (I.card:ℝ)^2*J.card*B := by
  apply (freezeFiniteMVT I f A hA T hB hf).trans
  have hh (i : ι) (hi : i ∈ I) : (∫ t in A, ‖f i t‖^2) ≤ (J.card:ℝ)*B := by
    apply (freezeCoverMVT J V (fun t => ‖f i t‖^2) A hA hV
      (((hf i hi).norm.pow 2).integrableOn_Icc.mono_set hB)
      (fun t _ => sq_nonneg _) hcover).trans
    have hu := sum_le_sum (fun j hj => hpair i hi j hj)
    simpa only [sum_const,nsmul_eq_mul] using hu
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => hh i hi)) (by positivity)).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

theorem freezeStageNumeric (P I J : ℕ) (hP : 0 < P) (δ C : ℝ) (_hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hI : (I:ℝ) ≤ 3*(P:ℝ)^(δ/32)) (hJ : (J:ℝ) ≤ 3*(P:ℝ)^(δ/32)) :
    (I:ℝ)^2*J*(C*(P:ℝ)^(-(3*δ/2))) ≤ 27*C*(P:ℝ)^(-(45*δ/32)) := by
  let x : ℝ := P
  have hx : 0 < x := by unfold x; positivity
  have h := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hI 2) hJ
    (by positivity) (by positivity)) (show C*x^(-(3*δ/2)) ≤ C*x^(-(3*δ/2)) from le_rfl)
    (by positivity) (by positivity)
  change _ ≤ 27*C*x^(-(45*δ/32))
  apply h.trans_eq
  change (3*x^(δ/32))^2*(3*x^(δ/32))*(C*x^(-(3*δ/2))) = _
  rw [mul_pow,←Real.rpow_mul_natCast hx.le]
  have he : (3:ℝ)^2*x^(δ/32*(2:ℕ))*(3*x^(δ/32))*(C*x^(-(3*δ/2))) =
      27*C*(x^(δ/32*(2:ℕ))*x^(δ/32)*x^(-(3*δ/2))) := by ring
  rw [he,←Real.rpow_add hx,←Real.rpow_add hx]
  congr 2
  norm_num
  ring

end GP1201


namespace GP1201

theorem freezeChooseDegree (P Y : ℕ) (hP : 1 < P) (hY : 1 < Y) :
    ∃ k : ℕ, 0 < k ∧ Y ≤ P^k ∧ P^k ≤ P*Y := by
  let k := Nat.log P (Y-1)+1
  have hp : Y-1 < P^k := by simpa [k,Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self hP (Y-1)
  have hl := Nat.pow_log_le_self P (show Y-1 ≠ 0 by omega)
  have hh : Y ≤ P^k := by omega
  have hu : P^k ≤ P*Y := by
    unfold k
    rw [_root_.pow_succ']
    exact Nat.mul_le_mul_left P (hl.trans (by omega))
  exact ⟨k,Nat.succ_pos _,hh,hu⟩

theorem freezeDegreeCost (P Y k : ℕ) (hP : 0 < P) (hY : 0 < Y) (hPY : P ≤ Y)
    (hk : P^k ≤ P*Y) (d : ℝ) (hd : 0 ≤ d)
    (hK : ((k:ℝ)+2) ≤ (P:ℝ)^(d/2)) :
    ((k:ℝ)+2)^k ≤ (Y:ℝ)^d := by
  have hp : (0:ℝ) < P := by positivity
  have hy : (0:ℝ) < Y := by positivity
  have hh : (P:ℝ)^k ≤ (Y:ℝ)^2 := by
    have hh' : (P:ℝ)^k ≤ (P:ℝ)*Y := by exact_mod_cast hk
    exact hh'.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPY) hy.le)
  calc
    _ ≤ ((P:ℝ)^(d/2))^k := pow_le_pow_left₀ (by positivity) hK _
    _ = ((P:ℝ)^k)^(d/2) := by
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_natCast P k,←Real.rpow_mul hp.le]
      congr 1
      ring
    _ ≤ (((Y:ℝ)^2)^ (d/2)) := Real.rpow_le_rpow (by positivity) hh (by positivity)
    _ = _ := by
      rw [←Real.rpow_natCast (Y:ℝ) 2,←Real.rpow_mul hy.le]
      congr 1
      push_cast
      ring

theorem freezeOneAdjacent (S R : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (X Y P N k : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hP : 0 < P) (hN₀ : 0 < N)
    (hSN : ∀ q ∈ S, q ≤ P) (hR : R ⊆ Icc 1 N) (b : ℕ → ℂ) (hb : ∀ r ∈ R, ‖b r‖ ≤ 1)
    (T α β d : ℝ) (hT : T ≤ X) (hβ : β ≤ 1/2) (hd : 0 ≤ d)
    (hN : (N:ℝ) ≤ 4*(X:ℝ)/Y) (hYk : (Y:ℝ) ≤ (P:ℝ)^k) (hkY : (P:ℝ)^k ≤ (P:ℝ)*Y)
    (hPsmall : (P:ℝ) ≤ (Y:ℝ)^d) (hksmall : ((k:ℝ)+2)^k ≤ (Y:ℝ)^d)
    (hσ : ∑ q ∈ S, (q:ℝ)⁻¹ ≤ 2)
    (F : ℝ → ℂ) (hF : Continuous F)
    (A : Set ℝ) (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (-T) T ∩ {t | (P:ℝ)^(1-β) ≤ ‖plainSet S t‖})
    (hSmall : ∀ t ∈ A, ‖F t‖ ≤ (Y:ℝ)^(1-α)) :
    (∫ t in A, ‖F t * DP R b t‖^2) ≤ 16*primeMomentC*(X:ℝ)^2*(Y:ℝ)^(2*(β-α)+2*d) := by
  apply (freezeAdjacentIntegral S R hS k P N hP hN₀ hSN hR b hb T
    ((Y:ℝ)^(1-α)) ((P:ℝ)^(1-β)) (by positivity) (by positivity) F hF A hA hsub hSmall).trans
  refine le_trans ?_ (freezeAdjacentNumeric X Y P N k hX hY hP T α β d hT hβ hd hN hYk hkY hPsmall hksmall)
  have hcard : (S.card:ℝ) ≤ P := by
    have hsub : S ⊆ Ioc 0 P := fun q hq => mem_Ioc.mpr ⟨(hS q hq).pos,hSN q hq⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    exact_mod_cast h
  have hPM : 0 ≤ primeMomentC := by unfold primeMomentC; positivity
  have hmax : 0 ≤ max T ((P:ℝ)^k*N) := (by positivity : 0 ≤ (P:ℝ)^k*N).trans (le_max_right _ _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard k)
    (by positivity : 0 ≤ primeMomentC * max T ((P:ℝ)^k*N) * N)
  have hσ' : (k:ℝ) + ∑ q ∈ S, (q:ℝ)⁻¹ ≤ k+2 := by linarith
  exact mul_le_mul hh (pow_le_pow_left₀ (by positivity) hσ' k) (by positivity) (by positivity)

theorem freezeFirstBlock (R : Finset ℕ) (X Y : ℕ) (hX : 0 < X) (hY : 0 < Y)
    (hR : ∀ r ∈ R, 0 < r ∧ (r:ℝ) ≤ 4*(X:ℝ)/Y) (b : ℕ → ℂ) (hb : ∀ r ∈ R, ‖b r‖ ≤ 1)
    (T α : ℝ) (hT : T ≤ 8*(X:ℝ)/Y) (F : ℝ → ℂ) (hF : Continuous F)
    (A : Set ℝ) (hA : MeasurableSet A) (hsub : A ⊆ Set.Icc (-T) T)
    (hSmall : ∀ t ∈ A, ‖F t‖ ≤ (Y:ℝ)^(1-α)) :
    (∫ t in A, ‖F t * DP R b t‖^2) ≤ 16*primeMomentC*(X:ℝ)^2*(Y:ℝ)^(-2*α) := by
  let N := 4*(X:ℝ)/Y
  let C := (Y:ℝ)^(1-α)
  let g (t : ℝ) := ‖DP R b t‖^2
  have hg : Continuous g := by unfold g DP; fun_prop
  have hfg : Continuous (fun t => ‖F t * DP R b t‖^2) := by unfold DP; fun_prop
  have hInt : (∫ t in A, g t) ≤ ∫ t in Set.Icc (-T) T, g t :=
    setIntegral_mono_set hg.integrableOn_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hsub h)
  have hC : (R.card:ℝ) ≤ N := by
    have hU : R ⊆ Ioc 0 ⌊N⌋₊ := fun r hr => mem_Ioc.mpr ⟨(hR r hr).1,Nat.le_floor (hR r hr).2⟩
    have hh := card_le_card hU
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by unfold N; positivity))
  have hEnergy : ∑ r ∈ R, ‖b r‖^2 ≤ N := by
    apply le_trans ?_ hC
    rw [←mul_one (R.card:ℝ),←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro r hr
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hb r hr) 2
  have hN : 0 < N := by unfold N; positivity
  have hU : T ≤ 2*N := hT.trans_eq (by unfold N; ring)
  have hD := dp_interval R b T N hN hU hR
  change (∫ t in Set.Icc (-T) T, g t) ≤ primeMomentC * N * ∑ r ∈ R, ‖b r‖^2 at hD
  have hDP := hInt.trans (hD.trans (mul_le_mul_of_nonneg_left hEnergy (by unfold primeMomentC; positivity)))
  calc
    _ ≤ ∫ t in A, C^2 * g t := by
      apply setIntegral_mono_on (hfg.integrableOn_Icc.mono_set hsub)
        ((hg.integrableOn_Icc.mono_set hsub).const_mul _) hA
      intro t ht
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hSmall t ht) 2) (sq_nonneg _)
    _ ≤ C^2*(primeMomentC*N*N) := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hDP (sq_nonneg _)
    _ = _ := by
      unfold C N
      rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ Y)]
      have he : (Y:ℝ)^((1-α)*↑(2:ℕ))*(primeMomentC * (4*(X:ℝ)/Y) * (4*(X:ℝ)/Y)) =
          16*primeMomentC*(X:ℝ)^2*((Y:ℝ)^((1-α)*↑(2:ℕ))/(Y:ℝ)^2) := by ring
      rw [he,←Real.rpow_natCast (Y:ℝ) 2,←Real.rpow_sub (by positivity : (0:ℝ) < Y)]
      congr 2
      norm_num
      ring

end GP1201


namespace GP1201

theorem freezeSplitSquare (A : Set ℝ) (hA : MeasurableSet A) (f g : ℝ → ℂ)
    (hf : IntegrableOn (fun t => ‖f t‖^2) A) (hg : IntegrableOn (fun t => ‖g t‖^2) A)
    (hfg : IntegrableOn (fun t => ‖f t+g t‖^2) A) :
    (∫ t in A, ‖f t+g t‖^2) ≤ 2*(∫ t in A, ‖f t‖^2)+2*(∫ t in A, ‖g t‖^2) := by
  calc
    _ ≤ ∫ t in A, 2*‖f t‖^2+2*‖g t‖^2 := by
      apply setIntegral_mono_on hfg ((hf.const_mul (2:ℝ)).add (hg.const_mul (2:ℝ))) hA
      intro t ht
      dsimp only [Pi.add_apply]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      nlinarith [sq_nonneg (‖f t‖- ‖g t‖)]
    _ = _ := by rw [integral_add (hf.const_mul (2:ℝ)) (hg.const_mul (2:ℝ)),integral_const_mul,integral_const_mul]

def glueSmall (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (j : ℕ) : Set ℝ :=
  {t | ∀ q ∈ I j, ‖Q j q t‖ ≤ (q:ℝ)^(1-a j)}
def glueFirst (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (B : Set ℝ) (j : ℕ) : Set ℝ :=
  B ∩ glueSmall I Q a j ∩ {t | ∀ i < j, t ∉ glueSmall I Q a i}
def glueLast (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (B : Set ℝ) (J : ℕ) : Set ℝ :=
  B ∩ {t | ∀ i < J, t ∉ glueSmall I Q a i}

theorem glueSmallMeas (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (j : ℕ)
    (hQ : ∀ q ∈ I j, Continuous (Q j q)) : MeasurableSet (glueSmall I Q a j) := by
  have he : glueSmall I Q a j = ⋂ q ∈ (I j : Set ℕ), {t | ‖Q j q t‖ ≤ (q:ℝ)^(1-a j)} := by
    ext t
    simp [glueSmall]
  rw [he]
  apply MeasurableSet.biInter (I j).countable_toSet
  exact fun q hq => (isClosed_le (hQ q hq).norm continuous_const).measurableSet

theorem glueFirstMeas (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (B : Set ℝ) (j : ℕ)
    (hB : MeasurableSet B) (hQ : ∀ i q, q ∈ I i → Continuous (Q i q)) :
    MeasurableSet (glueFirst I Q a B j) := by
  have he : {t : ℝ | ∀ i < j, t ∉ glueSmall I Q a i} =
      ⋂ i ∈ (range j : Set ℕ), (glueSmall I Q a i)ᶜ := by
    ext t
    simp
  unfold glueFirst
  rw [he]
  exact (hB.inter (glueSmallMeas I Q a j (hQ j))).inter
    (MeasurableSet.biInter (range j).countable_toSet fun i _ =>
      (glueSmallMeas I Q a i (hQ i)).compl)

theorem glueLastMeas (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (B : Set ℝ) (J : ℕ)
    (hB : MeasurableSet B) (hQ : ∀ i q, q ∈ I i → Continuous (Q i q)) :
    MeasurableSet (glueLast I Q a B J) := by
  have he : {t : ℝ | ∀ i < J, t ∉ glueSmall I Q a i} =
      ⋂ i ∈ (range J : Set ℕ), (glueSmall I Q a i)ᶜ := by
    ext t
    simp
  unfold glueLast
  rw [he]
  exact hB.inter (MeasurableSet.biInter (range J).countable_toSet fun i _ =>
    (glueSmallMeas I Q a i (hQ i)).compl)

theorem gluePartition (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (B : Set ℝ) (J : ℕ)
    (t : ℝ) (ht : t ∈ B) :
    t ∈ glueLast I Q a B J ∨ ∃ j < J, t ∈ glueFirst I Q a B j := by
  classical
  by_cases h : ∃ j < J, t ∈ glueSmall I Q a j
  · right
    let j := Nat.find h
    obtain ⟨hl,hu⟩ := Nat.find_spec h
    refine ⟨j,hl,⟨⟨ht,hu⟩,?_⟩⟩
    intro i hi hsm
    exact Nat.find_min h hi ⟨hi.trans hl,hsm⟩
  · left
    exact ⟨ht,fun i hi hsm => h ⟨i,hi,hsm⟩⟩

theorem gluePrevious (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (B : Set ℝ) (j : ℕ)
    (t : ℝ) (ht : t ∈ glueFirst I Q a B (j+1)) :
    ∃ p ∈ I j, (p:ℝ)^(1-a j) < ‖Q j p t‖ := by
  have hh := ht.2 j (Nat.lt_succ_self j)
  change ¬∀ p ∈ I j, ‖Q j p t‖ ≤ (p:ℝ)^(1-a j) at hh
  push Not at hh
  exact hh

theorem gluePartitionMVT (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ) (B : Set ℝ)
    (hB : MeasurableSet B) (J : ℕ) (hQ : ∀ i q, q ∈ I i → Continuous (Q i q))
    (f : ℝ → ℝ) (hf : IntegrableOn f B) (hn : ∀ t ∈ B, 0 ≤ f t) :
    (∫ t in B, f t) ≤
      (∑ j ∈ range J, ∫ t in glueFirst I Q a B j, f t) + ∫ t in glueLast I Q a B J, f t := by
  let V (j : ℕ) := if j = J then glueLast I Q a B J else glueFirst I Q a B j
  have hM : ∀ j ∈ (insert J (range J)), MeasurableSet (V j) := by
    intro j hj
    unfold V
    split
    · exact glueLastMeas I Q a B J hB hQ
    · exact glueFirstMeas I Q a B j hB hQ
  have hCov : ∀ t ∈ B, ∃ j ∈ (insert J (range J)), t ∈ V j := by
    intro t ht
    rcases gluePartition I Q a B J t ht with h|⟨j,hj,h⟩
    · exact ⟨J,mem_insert_self _ _,by simpa [V] using h⟩
    · exact ⟨j,mem_insert_of_mem (mem_range.mpr hj),by simpa [V,hj.ne] using h⟩
  have hIncl (j : ℕ) : V j ⊆ B := by
    unfold V
    split
    · exact Set.inter_subset_left
    · exact Set.inter_subset_left.trans Set.inter_subset_left
  apply (freezeCoverMVT (insert J (range J)) V f B hB hM hf hn hCov).trans_eq
  simp_rw [Set.inter_eq_right.mpr (hIncl _)]
  rw [sum_insert (by simp)]
  have he : (∑ j ∈ range J, ∫ t in V j, f t) = ∑ j ∈ range J, ∫ t in glueFirst I Q a B j, f t :=
    sum_congr rfl fun j hj => by simp [V,(mem_range.mp hj).ne]
  rw [he,add_comm]
  simp [V]

end GP1201


namespace GP1201

theorem freezeOneScale {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (X Z : ℕ) (hX : 0 < X) (hZ : 0 < Z) (Y N : ι → ℕ) (P : κ → ℕ)
    (Sprev : κ → Finset ℕ) (R : ι → Finset ℕ) (b : ι → ℕ → ℂ)
    (F : ι → ℝ → ℂ) (k : ι → κ → ℕ) (T α β : ℝ)
    (hαβ : β < α) (hβ : β ≤ 1/2) (hT : T ≤ X)
    (hI : (I.card:ℝ) ≤ 3*(Z:ℝ)^((α-β)/32)) (hJ : (J.card:ℝ) ≤ 3*(Z:ℝ)^((α-β)/32))
    (hData : ∀ i ∈ I, Z ≤ Y i ∧ 0 < N i ∧ (N i:ℝ) ≤ 4*(X:ℝ)/(Y i:ℝ) ∧
      R i ⊆ Icc 1 (N i) ∧ (∀ r ∈ R i, ‖b i r‖ ≤ 1) ∧ Continuous (F i))
    (hPrev : ∀ j ∈ J, 0 < P j ∧ (∀ q ∈ Sprev j, q.Prime ∧ q ≤ P j) ∧
      (∑ q ∈ Sprev j, (q:ℝ)⁻¹) ≤ 2)
    (hPair : ∀ i ∈ I, ∀ j ∈ J, (Y i:ℝ) ≤ (P j:ℝ)^(k i j) ∧
      (P j:ℝ)^(k i j) ≤ (P j:ℝ)*(Y i:ℝ) ∧ (P j:ℝ) ≤ (Y i:ℝ)^((α-β)/4) ∧
      ((k i j:ℝ)+2)^(k i j) ≤ (Y i:ℝ)^((α-β)/4))
    (A : Set ℝ) (hA : MeasurableSet A) (hSub : A ⊆ Set.Icc (-T) T)
    (hSmall : ∀ t ∈ A, ∀ i ∈ I, ‖F i t‖ ≤ (Y i:ℝ)^(1-α))
    (hLarge : ∀ t ∈ A, ∃ j ∈ J, (P j:ℝ)^(1-β) ≤ ‖plainSet (Sprev j) t‖) :
    (∫ t in A, ‖∑ i ∈ I, F i t * DP (R i) (b i) t‖^2) ≤
      432*primeMomentC*(X:ℝ)^2*(Z:ℝ)^(-(45*(α-β)/32)) := by
  let V (j : κ) : Set ℝ := {t | (P j:ℝ)^(1-β) ≤ ‖plainSet (Sprev j) t‖}
  let f (i : ι) (t : ℝ) := F i t * DP (R i) (b i) t
  let δ := α-β
  have hδ : 0 < δ := by unfold δ; linarith
  have hC : 0 ≤ 16*primeMomentC*(X:ℝ)^2 := by unfold primeMomentC; positivity
  have hV : ∀ j ∈ J, MeasurableSet (V j) := by
    intro j hj
    exact (isClosed_le continuous_const (by fun_prop [plainSet,unitPhase])).measurableSet
  have hF' : ∀ i ∈ I, Continuous (f i) := by
    intro i hi
    have hh := (hData i hi).2.2.2.2.2
    exact hh.mul (by fun_prop [DP])
  have hPair' (i : ι) (hi : i ∈ I) (j : κ) (hj : j ∈ J) :
      (∫ t in A ∩ V j, ‖f i t‖^2) ≤ 16*primeMomentC*(X:ℝ)^2*(Z:ℝ)^(-(3*δ/2)) := by
    obtain ⟨hl,hn,hN,hR,hb,hF⟩ := hData i hi
    obtain ⟨hp,hpS,hσ⟩ := hPrev j hj
    obtain ⟨hYk,hkY,hps,hks⟩ := hPair i hi j hj
    have hY : 0 < Y i := hZ.trans_le hl
    have hi' : A ∩ V j ⊆ Set.Icc (-T) T ∩ V j := fun t ht => ⟨hSub ht.1,ht.2⟩
    change (∫ t in A ∩ V j, ‖F i t * DP (R i) (b i) t‖^2) ≤ _
    apply (freezeOneAdjacent (Sprev j) (R i) (fun q hq => (hpS q hq).1)
      X (Y i) (P j) (N i) (k i j) hX hY hp hn (fun q hq => (hpS q hq).2)
      hR (b i) hb T α β ((α-β)/4) hT hβ (by linarith) hN hYk hkY hps hks hσ
      (F i) hF (A∩V j) (hA.inter (hV j hj)) hi' (fun t ht => hSmall t ht.1 i hi)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [show 2*(β-α)+2*((α-β)/4) = -(3*δ/2) by unfold δ; ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hl) (by linarith)
  change (∫ t in A, ‖∑ i ∈ I, f i t‖^2) ≤ _
  apply (freezeStageMVT I J f V A hA T hSub hF' hV hLarge _ hPair').trans
  exact (freezeStageNumeric Z I.card J.card hZ δ (16*primeMomentC*(X:ℝ)^2)
    hδ.le hC hI hJ).trans_eq (by ring)
 
end GP1201


namespace GP1201

theorem glueAbstractMVT (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (J : ℕ) (hQ : ∀ i q, q ∈ I i → Continuous (Q i q))
    (T : ℝ) (hBox : B ⊆ Set.Icc (-T) T)
    (f : ℝ → ℂ) (hf : Continuous f) (g : ℕ → ℝ → ℂ) (hg : ∀ j < J, Continuous (g j))
    (Err Main : ℕ → ℝ) (Last : ℝ)
    (hErr : ∀ j < J, (∫ t in B, ‖f t-g j t‖^2) ≤ Err j)
    (hMain : ∀ j < J, (∫ t in glueFirst I Q a B j, ‖g j t‖^2) ≤ Main j)
    (hLast : (∫ t in glueLast I Q a B J, ‖f t‖^2) ≤ Last) :
    (∫ t in B, ‖f t‖^2) ≤ 2*(∑ j ∈ range J, Err j)+2*(∑ j ∈ range J, Main j)+Last := by
  apply (gluePartitionMVT I Q a B hB J hQ (fun t => ‖f t‖^2)
      ((hf.norm.pow 2).integrableOn_Icc.mono_set hBox) (fun _ _ => sq_nonneg _)).trans
  apply add_le_add _ hLast
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  let A := glueFirst I Q a B j
  let u (t : ℝ) := f t-g j t
  let v := g j
  have hh : j < J := mem_range.mp hj
  have hA : MeasurableSet A := glueFirstMeas I Q a B j hB hQ
  have hAB : A ⊆ B := Set.inter_subset_left.trans Set.inter_subset_left
  have hBX : A ⊆ Set.Icc (-T) T := hAB.trans hBox
  have hu : Continuous u := hf.sub (hg j hh)
  have he (t : ℝ) : f t = u t + v t := by unfold u v; abel
  change (∫ t in A, ‖f t‖^2) ≤ _
  simp_rw [he]
  have h₁ := freezeSplitSquare A hA u v ((hu.norm.pow 2).integrableOn_Icc.mono_set hBX)
    (((hg j hh).norm.pow 2).integrableOn_Icc.mono_set hBX)
    (((hu.add (hg j hh)).norm.pow 2).integrableOn_Icc.mono_set hBX)
  apply h₁.trans
  have h₀ : IntegrableOn (fun t => ‖u t‖^2) B := (hu.norm.pow 2).integrableOn_Icc.mono_set hBox
  have hmono : (∫ t in A, ‖u t‖^2) ≤ ∫ t in B, ‖u t‖^2 :=
    setIntegral_mono_set h₀ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ ht => hAB ht)
  exact add_le_add (by linarith [hmono.trans (hErr j hh)]) (by linarith [hMain j hh])

end GP1201


namespace GP1201

theorem glueTerminalWindow (α γ : ℝ) (ha : 0 < α) (hγ : 0 < γ) :
    ∃ c β : ℝ, 0 < c ∧ 0 < β ∧
      ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, ε ≤ 1/4 → ∀ L : ℝ, 1 ≤ L →
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ band X L →
      ∀ (I : Finset ℕ) (S : ℕ → Finset ℕ) (P k : ℕ → ℕ),
      (I.card:ℝ) ≤ (X:ℝ)^(c/2) →
      (∀ i ∈ I, (∀ q ∈ S i, q.Prime ∧ q ≤ P i) ∧ 0 < P i ∧ (P i:ℝ)^(k i) ≤ X ∧
        (X:ℝ) ≤ (P i:ℝ)^(k i+1) ∧ (k i:ℝ) ≤ (P i:ℝ)^β ∧ (P i:ℝ) ≤ (X:ℝ)^β) →
      (∀ t ∈ A, (⌊(X:ℝ)^α⌋₊:ℝ)/2 < |t| →
        ∃ i ∈ I, (P i:ℝ)^(1-β) ≤ ‖plainSet (S i) t‖) →
      (∫ t in A, ‖clipped ε X ⌊(X:ℝ)^α⌋₊ t‖^2) ≤ γ*(X:ℝ)^2 := by
  obtain ⟨c,β,hc,hβ,hβ',h⟩ := vdTerminalLargeMass α ha
  let C := 1728^2 * primeMomentC
  let V := 4*1728^2*π/γ
  have hC : 0 ≤ C := by unfold C primeMomentC; positivity
  have hV : 0 < V := by unfold V; positivity
  have hpow : Tendsto (fun X : ℕ => (X:ℝ)^(c/2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < c/2 by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨c,β,hc,hβ,?_⟩
  filter_upwards [h,vCutLarge V hV,hpow.eventually_ge_atTop (2*C/γ),eventually_ge_atTop (2:ℕ)] with X hh hV' hRate hX
  intro ε he L hL A hA hB I S P k hI hData hCover
  let M := ⌊(X:ℝ)^α⌋₊
  let lo := Set.Icc (-(M:ℝ)/2) ((M:ℝ)/2)
  let A₁ := A ∩ lo
  let A₂ := A \ lo
  let f (t : ℝ) := ‖clipped ε X M t‖^2
  have hx : (0:ℝ) < X := by positivity
  have hVpos : 0 < vCut X := hV.trans_le hV'
  have hLpos : 0 < L := by linarith
  have hA₁ : MeasurableSet A₁ := hA.inter measurableSet_Icc
  have hA₂ : MeasurableSet A₂ := hA.diff measurableSet_Icc
  have hAbs (t : ℝ) (ht : t ∈ A) : |t| ≤ (X:ℝ) := by
    have hh := (hB ht).1
    rw [neg_div] at hh
    apply (abs_le.mpr hh).trans
    exact (div_le_iff₀ hLpos).mpr (by nlinarith)
  have hBox : A ⊆ Set.Icc (-(X:ℝ)) X := fun t ht => abs_le.mp (hAbs t ht)
  have hcF : Continuous f := by unfold f clipped unitPhase; fun_prop
  have hI₀ : IntegrableOn f A := hcF.integrableOn_Icc.mono_set hBox
  have hI₁ : IntegrableOn f A₁ := hI₀.mono_set Set.inter_subset_left
  have hI₂ : IntegrableOn f A₂ := hI₀.mono_set Set.sdiff_subset
  have hSmall : (∫ t in A₁, f t) ≤ γ/2*(X:ℝ)^2 := by
    have hr (t : ℝ) (ht : t ∈ A₁) : vCut X ≤ |t| ∧ |t| ≤ (M:ℝ)/2 := by
      have hh := ht.2
      change t ∈ Set.Icc (-(M:ℝ)/2) ((M:ℝ)/2) at hh
      rw [neg_div] at hh
      refine ⟨le_of_not_gt (fun h => (hB ht.1).2 (abs_le.mp h.le)),abs_le.mpr hh⟩
    apply (clipMass ε he X M (vCut X) A₁ hA₁ hX hVpos hr).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply (div_le_iff₀ hVpos).mpr
    have hh := (div_le_iff₀ hγ).mp hV'
    linarith
  let W (i : ℕ) : Set ℝ := {t | (P i:ℝ)^(1-β) ≤ ‖plainSet (S i) t‖}
  have hw (i : ℕ) (hi : i ∈ I) : MeasurableSet (W i) :=
    (isClosed_le continuous_const (by fun_prop [plainSet,unitPhase])).measurableSet
  have hCov (t : ℝ) (ht : t ∈ A₂) : ∃ i ∈ I, t ∈ W i := by
    apply hCover t ht.1
    by_contra! h
    apply ht.2
    simpa [lo,neg_div] using abs_le.mp h
  have hLarge : (∫ t in A₂, f t) ≤ γ/2*(X:ℝ)^2 := by
    apply (freezeCoverMVT I W f A₂ hA₂ hw hI₂ (fun t _ => sq_nonneg _) hCov).trans
    have hi (i : ℕ) (hi : i ∈ I) : (∫ t in A₂ ∩ W i, f t) ≤ C*(X:ℝ)^(2-c) := by
      obtain ⟨hP,hP',hK,hK',hK'',hK'''⟩ := hData i hi
      have h := hh ε he (S i) (fun q hq => (hP q hq).1) (P i) (k i) hP' (fun q hq => (hP q hq).2)
        hK hK' hK'' hK'''
      apply le_trans ?_ h
      apply setIntegral_mono_set (hcF.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.inter_subset_left))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall ?_)
      intro t ht
      refine ⟨⟨hBox ht.1.1,ht.2⟩,?_⟩
      change (M:ℝ)/2 ≤ |t|
      by_contra! hb
      exact ht.1.2 (by simpa [lo,neg_div] using abs_le.mp hb.le)
    apply (sum_le_sum hi).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hI (by positivity)).trans
    have hRate' := (div_le_iff₀ hγ).mp hRate
    have heq : (X:ℝ)^(c/2)*(C*(X:ℝ)^(2-c)) = C*(X:ℝ)^(2-c/2) := by
      rw [show (X:ℝ)^(c/2)*(C*(X:ℝ)^(2-c)) = C*((X:ℝ)^(c/2)*(X:ℝ)^(2-c)) by ring,
        ←Real.rpow_add hx]
      congr 2
      ring
    rw [heq]
    have hfinal : C ≤ γ/2 * (X:ℝ)^(c/2) := by linarith
    apply (mul_le_mul_of_nonneg_right hfinal (by positivity)).trans_eq
    rw [mul_assoc,←Real.rpow_add hx,show c/2+(2-c/2)=(2:ℝ) by ring]
    norm_num
  have hU : A₁ ∪ A₂ = A := Set.inter_union_sdiff _ _
  have hd : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun t ht₁ ht₂ => ht₂.2 ht₁.2
  change (∫ t in A, f t) ≤ _
  rw [←hU,setIntegral_union hd hA₂ hI₁ hI₂]
  linarith

end GP1201


namespace GP1201

def glueScaleExponent (D j : ℕ) := 2^(D*j^3)
def glueScaleP (D j : ℕ) := 32^(glueScaleExponent D j)
def glueScaleQ (D K j : ℕ) := 32^(2^(D*j^3+K*j^2))
def glueScalePrimes (D K j : ℕ) := scaleSet (K*j^2) (glueScaleExponent D j)

theorem glueScalePrimesEq (D K j : ℕ) :
    glueScalePrimes D K j = (glueScaleQ D K j).primesLE \ (glueScaleP D j).primesLE := by
  unfold glueScalePrimes scaleSet glueScaleQ glueScaleP glueScaleExponent
  rw [←_root_.pow_add,Nat.add_comm (K*j^2) (D*j^3)]

theorem glueScalePMono (D : ℕ) : Monotone (glueScaleP D) := by
  intro i j hij
  unfold glueScaleP glueScaleExponent
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hij _)))

theorem glueScaleQGrowth (D K j : ℕ) (hD : 1 ≤ D) : j ≤ glueScaleQ D K j := by
  have hh : j ≤ D*j^3 := by
    have h₀ : j ≤ j^3 := by
      cases j with
      | zero => simp
      | succ j =>
        simpa using Nat.pow_le_pow_right (show 0 < j+1 by omega) (show 1 ≤ 3 by decide)
    exact h₀.trans (by simpa using Nat.mul_le_mul_right (j^3) hD)
  have he : j ≤ D*j^3+K*j^2 := hh.trans (Nat.le_add_right _ _)
  have h₁ : D*j^3+K*j^2 ≤ 2^(D*j^3+K*j^2) := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
  have h₂ : 2^(D*j^3+K*j^2) ≤ 32^(2^(D*j^3+K*j^2)) := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 32))
  exact he.trans (h₁.trans h₂)

theorem glueScaleDisjointStep (D K j : ℕ) (hK : K ≤ D) :
    glueScaleQ D K j ≤ glueScaleP D (j+1) := by
  unfold glueScaleQ glueScaleP glueScaleExponent
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.add_le_add (show D*j^3 ≤ D*j^3 from le_rfl) (Nat.mul_le_mul_right (j^2) hK)).trans
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  have hh : (j+1)^3 = j^3+j^2+(2*j^2+3*j+1) := by ring
  omega

theorem glueScalePairwise (D K : ℕ) (hK : K ≤ D) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (glueScalePrimes D K i) (glueScalePrimes D K j) := by
  have hDir (i j : ℕ) (h : i < j) : Disjoint (glueScalePrimes D K i) (glueScalePrimes D K j) := by
    rw [glueScalePrimesEq,glueScalePrimesEq,Finset.disjoint_left]
    intro q hqi hqj
    apply (mem_sdiff.mp hqj).2
    exact (Nat.primesLE_mono ((glueScaleDisjointStep D K i hK).trans
      (glueScalePMono D (show i+1 ≤ j by omega)))) (mem_sdiff.mp hqi).1
  rcases lt_or_gt_of_ne hij with h|h
  · exact hDir i j h
  · exact (hDir j i h).symm

theorem glueScaleLogP (D j : ℕ) :
    Real.log (glueScaleP D j:ℝ) = Real.log 32 * (2:ℝ)^(D*j^3) := by
  have h : (glueScaleP D j:ℝ) = (32:ℝ)^(glueScaleExponent D j) := by unfold glueScaleP; push_cast; rfl
  rw [h,Real.log_pow,glueScaleExponent,Nat.cast_pow]
  norm_num [mul_comm]

theorem glueScaleLogQ (D K j : ℕ) :
    Real.log (glueScaleQ D K j:ℝ) = Real.log 32 * (2:ℝ)^(D*j^3+K*j^2) := by
  have h : (glueScaleQ D K j:ℝ) = (32:ℝ)^(2^(D*j^3+K*j^2):ℕ) := by unfold glueScaleQ; push_cast; rfl
  rw [h,Real.log_pow,Nat.cast_pow]
  norm_num [mul_comm]

theorem glueScaleLogNext (D K j : ℕ) (hK : K ≤ D) (hj : 6 ≤ j) :
    Real.log (glueScaleQ D K (j+1):ℝ) ≤
      (Real.log (glueScaleP D j:ℝ))^2 / Real.log 32 := by
  have hj' : (6:ℝ) ≤ j := by exact_mod_cast hj
  have hPoly : (j+1)^3+(j+1)^2 ≤ 2*j^3 := by
    have hh : ((j:ℝ)+1)^3+((j:ℝ)+1)^2 ≤ 2*(j:ℝ)^3 := by
      have hh' : 0 ≤ ((j:ℝ)-6)^3 + 14*((j:ℝ)-6)^2 + 55*((j:ℝ)-6) + 40 := by positivity [sub_nonneg.mpr hj']
      have he : 2*(j:ℝ)^3-(((j:ℝ)+1)^3+((j:ℝ)+1)^2) =
          ((j:ℝ)-6)^3 + 14*((j:ℝ)-6)^2 + 55*((j:ℝ)-6) + 40 := by ring
      rw [←he] at hh'
      linarith
    exact_mod_cast hh
  have hs : D*(j+1)^3 + K*(j+1)^2 ≤ 2*(D*j^3) := by
    calc
      _ ≤ D*(j+1)^3+D*(j+1)^2 := Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hK)
      _ = D*((j+1)^3+(j+1)^2) := by ring
      _ ≤ D*(2*j^3) := Nat.mul_le_mul_left D hPoly
      _ = _ := by ring
  rw [glueScaleLogQ,glueScaleLogP]
  have hlog : 0 < Real.log 32 := by positivity
  have hExp : (2:ℝ)^(D*(j+1)^3+K*(j+1)^2) ≤ (2:ℝ)^(2*(D*j^3)) :=
    pow_le_pow_right₀ (by norm_num) hs
  apply (mul_le_mul_of_nonneg_left hExp hlog.le).trans_eq
  have he : (2:ℝ)^(2*(D*j^3)) = ((2:ℝ)^(D*j^3))^2 := by rw [←pow_mul,mul_comm]
  rw [he]
  field_simp

theorem glueScaleMean (D K : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ((K*j^2:ℕ):ℝ)/20 ≤ nMean (glueScalePrimes D K j) := by
  obtain ⟨A,hA⟩ := widePrimeBandUniform
  filter_upwards [eventually_ge_atTop (A:ℕ)] with j hj
  have he : A ≤ glueScaleExponent D j := by
    apply hj.trans
    have h₀ : j ≤ j^3 := by
      cases j with
      | zero => simp
      | succ j =>
        simpa using Nat.pow_le_pow_right (show 0 < j+1 by omega) (show 1 ≤ 3 by decide)
    have h₁ : j ≤ D*j^3 := h₀.trans (by simpa using Nat.mul_le_mul_right (j^3) hD)
    exact h₁.trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2)))
  exact hA (glueScaleExponent D j) he (K*j^2)

end GP1201


namespace GP1201

theorem glueScaleQMono (D K : ℕ) : Monotone (glueScaleQ D K) := by
  intro i j hij
  unfold glueScaleQ
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hij _))
        (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hij _))))

theorem glueScalePick (D K : ℕ) (hD : 1 ≤ D) (hK : K ≤ D) (J₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ j ≥ J₀,
      (glueScaleQ D K j:ℝ) ≤ Real.exp (Real.sqrt (Real.log (X:ℝ))) ∧
      Real.exp (Real.sqrt (Real.log 32*Real.sqrt (Real.log (X:ℝ)))) ≤ (glueScaleP D j:ℝ) := by
  let J := max J₀ 6
  let cap (X : ℕ) := Real.exp (Real.sqrt (Real.log (X:ℝ)))
  have htend : Tendsto cap atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [htend.eventually_ge_atTop (glueScaleQ D K J:ℝ),eventually_ge_atTop (1:ℕ)] with X hX hX'
  obtain ⟨n,hn⟩ := exists_nat_gt (cap X)
  have he : ∃ i : ℕ, cap X < (glueScaleQ D K (J+i+1):ℝ) := by
    refine ⟨n,hn.trans_le ?_⟩
    exact_mod_cast (show n ≤ J+n+1 by omega).trans (glueScaleQGrowth D K _ hD)
  let i := Nat.find he
  let j := J+i
  have hj : J₀ ≤ j := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hj6 : 6 ≤ j := (le_max_right _ _).trans (Nat.le_add_right _ _)
  have hu : cap X < (glueScaleQ D K (j+1):ℝ) := Nat.find_spec he
  have hl : (glueScaleQ D K j:ℝ) ≤ cap X := by
    by_cases hi : i=0
    · simpa [j,hi] using hX
    · have hnot := Nat.find_min he (m:=i-1) (show i-1 < i by omega)
      have hh : J+(i-1)+1 = j := by unfold j; omega
      exact le_of_not_gt (by simpa only [hh] using hnot)
  refine ⟨j,hj,hl,?_⟩
  have hC : 0 < Real.log 32 := by positivity
  have hQ : 0 < (glueScaleQ D K (j+1):ℝ) := by
    unfold glueScaleQ
    positivity
  have hP : (1:ℝ) ≤ glueScaleP D j := by
    have hh : 0 < glueScaleP D j := by unfold glueScaleP; positivity
    exact_mod_cast hh
  have hw := (Real.log_lt_log_iff (Real.exp_pos _) hQ).mpr hu
  change Real.log (Real.exp (Real.sqrt (Real.log (X:ℝ)))) < _ at hw
  rw [Real.log_exp] at hw
  have hh := hw.le.trans (glueScaleLogNext D K j hK hj6)
  have hs : Real.sqrt (Real.log 32*Real.sqrt (Real.log (X:ℝ))) ≤ Real.log (glueScaleP D j:ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨Real.log_nonneg hP,?_⟩
    have h := (le_div_iff₀ hC).mp hh
    rwa [mul_comm] at h
  rw [←Real.exp_log (by linarith : 0 < (glueScaleP D j:ℝ))]
  exact Real.exp_le_exp.mpr hs

end GP1201


namespace GP1201

theorem freezeCommonSub (X : ℕ) (ε : ℝ) (J : Finset (Finset ℕ)) :
    freezeCommonSet X ε J ⊆ exceptionalPrime ε X := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_filter.mp hn
  obtain ⟨p,hp,hc,hd⟩ := hu.1
  exact mem_filter.mpr ⟨hl,fun hs => (not_lt_of_ge (hs p hp hd)) hc⟩

theorem glueBandAssembly (X : ℕ) (hX : 2 ≤ X) (ε : ℝ) (he : ε ≤ 1/4) (L : ℝ) (hL : 1 ≤ L)
    (M : ℕ) (hM : (M:ℝ) ≤ cutoff ε X)
    (Sstage : Finset (Finset ℕ)) (I : ℕ → Finset ℕ) (Q : ℕ → ℕ → ℝ → ℂ) (a : ℕ → ℝ)
    (J : ℕ) (hQ : ∀ i p, p ∈ I i → Continuous (Q i p))
    (g : ℕ → ℝ → ℂ) (hg : ∀ j < J, Continuous (g j))
    (Err Main : ℕ → ℝ) (Last Loss Tiny : ℝ)
    (hErr : ∀ j < J, (∫ t in band X L, ‖plainSet (freezeCommonSet X ε Sstage) t-g j t‖^2) ≤ Err j)
    (hMain : ∀ j < J, (∫ t in glueFirst I Q a (band X L) j, ‖g j t‖^2) ≤ Main j)
    (hLoss : (∫ t in band X L, ‖plainSet (exceptionalPrime ε X \ freezeCommonSet X ε Sstage) t‖^2) ≤ Loss)
    (hTiny : (∫ t in band X L, ‖plainSet (exceptionalPrime ε X ∩ tiny X M) t‖^2) ≤ Tiny)
    (hLast : (∫ t in glueLast I Q a (band X L) J, ‖clipped ε X M t‖^2) ≤ Last) :
    (∫ t in band X L, ‖bilinearDP ε X t‖^2) ≤
      4*(∑ j ∈ range J, Err j)+4*(∑ j ∈ range J, Main j)+4*Last+10*Loss+8*Tiny := by
  let B := band X L
  let E := exceptionalPrime ε X
  let E' := freezeCommonSet X ε Sstage
  let A := glueLast I Q a B J
  let u := plainSet E'
  let v := plainSet (E \ E')
  let w := plainSet (E ∩ tiny X M)
  let c := clipped ε X M
  have hB : MeasurableSet B := measurableSet_Icc.diff measurableSet_Icc
  have hA : MeasurableSet A := glueLastMeas I Q a B J hB hQ
  have hAB : A ⊆ B := Set.inter_subset_left
  have hBox : B ⊆ Set.Icc (-(X:ℝ)) X := by
    intro t ht
    have hh := ht.1
    have hL' : 0 < L := by linarith
    have hu : (X:ℝ)/L ≤ X := (div_le_iff₀ hL').mpr (by nlinarith)
    rw [neg_div] at hh
    exact ⟨(neg_le_neg hu).trans hh.1,hh.2.trans hu⟩
  have hBox' : A ⊆ Set.Icc (-(X:ℝ)) X := hAB.trans hBox
  have hu : Continuous u := by unfold u plainSet unitPhase; fun_prop
  have hv : Continuous v := by unfold v plainSet unitPhase; fun_prop
  have hw : Continuous w := by unfold w plainSet unitPhase; fun_prop
  have hc : Continuous c := by unfold c clipped unitPhase; fun_prop
  have hE : E' ⊆ E := freezeCommonSub X ε Sstage
  have hBase (t : ℝ) : plainSet E t = u t + v t := by
    unfold u v plainSet
    have hd : Disjoint E' (E \ E') := Finset.disjoint_left.mpr fun n hn hn' => (mem_sdiff.mp hn').2 hn
    rw [←sum_union hd,Finset.union_sdiff_of_subset hE]
  have hTrim (t : ℝ) : plainSet E t = c t + w t := by
    unfold c
    rw [←trimFactor ε he X M hX hM]
    change plainSet E t = plainSet (E \ tiny X M) t + plainSet (E ∩ tiny X M) t
    unfold plainSet
    rw [←sum_union (Finset.disjoint_sdiff_inter E (tiny X M)),Finset.sdiff_union_inter]
  have hTerm (t : ℝ) : u t = c t + (w t-v t) := by
    have h := (hBase t).symm.trans (hTrim t)
    linear_combination h
  have hLossA : (∫ t in A, ‖v t‖^2) ≤ Loss :=
    (setIntegral_mono_set ((hv.norm.pow 2).integrableOn_Icc.mono_set hBox)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun _ ht => hAB ht)).trans hLoss
  have hTinyA : (∫ t in A, ‖w t‖^2) ≤ Tiny :=
    (setIntegral_mono_set ((hw.norm.pow 2).integrableOn_Icc.mono_set hBox)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun _ ht => hAB ht)).trans hTiny
  have hDiffA : (∫ t in A, ‖w t-v t‖^2) ≤ 2*Tiny+2*Loss := by
    have hv' : Continuous (fun t => -v t) := hv.neg
    have hh := freezeSplitSquare A hA w (fun t => -v t) ((hw.norm.pow 2).integrableOn_Icc.mono_set hBox')
      ((hv'.norm.pow 2).integrableOn_Icc.mono_set hBox') (((hw.add hv').norm.pow 2).integrableOn_Icc.mono_set hBox')
    simp only [←sub_eq_add_neg,norm_neg] at hh
    apply hh.trans
    linarith
  have hLast' : (∫ t in A, ‖u t‖^2) ≤ 2*Last+4*Tiny+4*Loss := by
    have hd : Continuous (fun t => w t-v t) := hw.sub hv
    have hh := freezeSplitSquare A hA c (fun t => w t-v t) ((hc.norm.pow 2).integrableOn_Icc.mono_set hBox')
      ((hd.norm.pow 2).integrableOn_Icc.mono_set hBox') (((hc.add hd).norm.pow 2).integrableOn_Icc.mono_set hBox')
    simp_rw [hTerm]
    exact hh.trans (by linarith)
  have hTotal := glueAbstractMVT I Q a B hB J hQ X hBox u hu g hg Err Main (2*Last+4*Tiny+4*Loss)
    hErr hMain hLast'
  -- bilinear polynomial is exactly the raw indicator polynomial.
  have heq (t : ℝ) : bilinearDP ε X t = u t + v t := by
    rw [←factor ε he X hX]
    exact hBase t
  change (∫ t in B, ‖bilinearDP ε X t‖^2) ≤ _
  simp_rw [heq]
  have hh := freezeSplitSquare B hB u v ((hu.norm.pow 2).integrableOn_Icc.mono_set hBox)
    ((hv.norm.pow 2).integrableOn_Icc.mono_set hBox) (((hu.add hv).norm.pow 2).integrableOn_Icc.mono_set hBox)
  exact hh.trans (by linarith)

end GP1201


namespace GP1201

theorem gluePolyExp (k : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, C * (j:ℝ)^k ≤ (2:ℝ)^j := by
  have hh := tendsto_pow_const_div_const_pow_of_one_lt k (r:=2) (by norm_num)
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/C by positivity))] with j hj
  have hp : (0:ℝ) < (2:ℝ)^j := by positivity
  have h := (div_lt_iff₀ hp).mp (show (j:ℝ)^k/(2:ℝ)^j < 1/C from hj)
  have hh : (1/C)*(2:ℝ)^j = (2:ℝ)^j/C := by ring
  rw [hh] at h
  have hc := (lt_div_iff₀ hC).mp h
  rw [mul_comm] at hc
  exact hc.le

theorem glueScaleLogGap (D K j : ℕ) (hK : K ≤ D) :
    Real.log (2*(glueScaleQ D K j:ℝ)) *
      (2:ℝ)^(D*(j+1)^2) ≤ 2*Real.log (glueScaleP D (j+1):ℝ) := by
  let Q : ℝ := glueScaleQ D K j
  have hQ : 0 < Q := by unfold Q glueScaleQ; positivity
  have hQ' : (2:ℝ) ≤ Q := by
    have hh : (2:ℕ) ≤ glueScaleQ D K j := by
      unfold glueScaleQ
      have h : (1:ℕ) ≤ 2^(D*j^3+K*j^2) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
      exact (by decide : (2:ℕ) ≤ 32^1).trans (Nat.pow_le_pow_right (by decide) h)
    change (2:ℝ) ≤ (glueScaleQ D K j:ℝ)
    exact_mod_cast hh
  have ha : Real.log (2*Q) ≤ 2*Real.log Q := by
    rw [Real.log_mul (by norm_num) hQ.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hQ']
  have hb : D*j^3 + K*j^2 + D*(j+1)^2 ≤ D*(j+1)^3 := by
    calc
      _ ≤ D*j^3+D*j^2+D*(j+1)^2 := Nat.add_le_add_right
        (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hK)) _
      _ ≤ _ := by
        have h : D*(j+1)^3 = D*j^3+D*j^2+D*(j+1)^2 + D*(j*j+j) := by ring
        omega
  apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans
  unfold Q
  rw [glueScaleLogQ,glueScaleLogP]
  have hc : (2:ℝ)^(D*j^3+K*j^2) * (2:ℝ)^(D*(j+1)^2) ≤ (2:ℝ)^(D*(j+1)^3) := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) hb
  calc
    _ = (2*Real.log 32)*((2:ℝ)^(D*j^3+K*j^2)*(2:ℝ)^(D*(j+1)^2)) := by ring
    _ ≤ 2*Real.log 32*(2:ℝ)^(D*(j+1)^3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem glueScaleSeparated (D K : ℕ) (hD : 1 ≤ D) (hK : K ≤ D) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ j : ℕ in atTop,
      2*(glueScaleQ D K j:ℝ) ≤ (glueScaleP D (j+1):ℝ)^(ρ/(16*((j:ℝ)+1)*(j+2))) := by
  filter_upwards [gluePolyExp 2 (192/ρ) (by positivity),eventually_ge_atTop (1:ℕ)] with j hPoly hj
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have he : j ≤ D*(j+1)^2 := by
    have h : j ≤ (j+1)^2 := by nlinarith
    have hh := Nat.mul_le_mul_right ((j+1)^2) hD
    rw [one_mul] at hh
    exact h.trans hh
  have hp : (2:ℝ)^j ≤ (2:ℝ)^(D*(j+1)^2) := pow_le_pow_right₀ (by norm_num) he
  have hProd : ((j:ℝ)+1)*(j+2) ≤ 6*(j:ℝ)^2 := by
    have h₁ : (j:ℝ)+1 ≤ 2*(j:ℝ) := by linarith
    have h₂ : (j:ℝ)+2 ≤ 3*(j:ℝ) := by linarith
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
  have hPow : 32*((j:ℝ)+1)*(j+2)/ρ ≤ (2:ℝ)^(D*(j+1)^2) := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hProd (by norm_num : (0:ℝ) ≤ 32)) hρ.le
    apply le_trans ?_ (hPoly.trans hp)
    convert hh using 1 <;> ring
  have hLog := glueScaleLogGap D K j hK
  have hL : 0 ≤ Real.log (2*(glueScaleQ D K j:ℝ)) := by
    apply Real.log_nonneg
    have hQ : (1:ℝ) ≤ glueScaleQ D K j := by
      exact_mod_cast ((show 1 ≤ j from hj).trans (glueScaleQGrowth D K j hD))
    linarith
  have hh := (mul_le_mul_of_nonneg_left hPow hL).trans hLog
  have hP : (0:ℝ) < (glueScaleP D (j+1):ℝ) := by unfold glueScaleP; positivity
  have hQ : (0:ℝ) < 2*(glueScaleQ D K j:ℝ) := by unfold glueScaleQ; positivity
  apply (Real.log_le_log_iff hQ (by positivity)).mp
  rw [Real.log_rpow hP]
  have hρ' : 0 < ρ/(16*((j:ℝ)+1)*(j+2)) := by positivity
  apply (mul_le_mul_iff_right₀ (show 0 < 32*((j:ℝ)+1)*(j+2)/ρ by positivity)).mp
  rw [mul_comm (32*((j:ℝ)+1)*(j+2)/ρ)]
  apply hh.trans_eq
  field_simp
  ring

end GP1201


namespace GP1201

theorem glueScaleDegreeBound (D K : ℕ) (hD : 1 ≤ D) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ P Y k : ℕ, glueScaleP D j ≤ P → 0 < Y → Y ≤ glueScaleQ D K (j+1) →
      0 < k → P^(k-1) ≤ Y →
      ((k:ℝ)+2) ≤ (P:ℝ)^(ρ/(32*((j:ℝ)+1)*(j+2))) := by
  let c : ℝ := (4*((3*D+K:ℕ):ℝ)+2)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [gluePolyExp 4 (192*c/ρ) (by positivity),eventually_ge_atTop (1:ℕ)] with j hPoly hj
  intro P Y k hP hY hY' hk hkY
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hu₀ : 0 < Real.log 32 := by positivity
  have hu₁ : 0 < Real.log 2 := by positivity
  have h2Pj : 2 ≤ glueScaleP D j := by
    unfold glueScaleP
    have hh : (1:ℕ) ≤ glueScaleExponent D j := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    exact (by decide : (2:ℕ) ≤ 32^1).trans (Nat.pow_le_pow_right (by decide) hh)
  have hp : (1:ℝ) < P := by exact_mod_cast (show 1 < P from lt_of_lt_of_le (by decide : 1 < 2) (h2Pj.trans hP))
  have hp' : (0:ℝ) < P := by linarith
  have hLogP : 0 < Real.log (P:ℝ) := Real.log_pos hp
  have hLogP' : Real.log 32*(2:ℝ)^(D*j^3) ≤ Real.log (P:ℝ) := by
    rw [←glueScaleLogP]
    exact Real.log_le_log (by positivity : 0 < (glueScaleP D j:ℝ)) (by exact_mod_cast hP)
  have hLogY : Real.log (Y:ℝ) ≤ Real.log 32 * (2:ℝ)^(D*(j+1)^3+K*(j+1)^2) := by
    rw [←glueScaleLogQ]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hY')
  have hkLog : ((k:ℝ)-1)*Real.log (P:ℝ) ≤ Real.log (Y:ℝ) := by
    have hh' : (P:ℝ)^(k-1) ≤ (Y:ℝ) := by exact_mod_cast hkY
    have hh := Real.log_le_log (by positivity) hh'
    rw [Real.log_pow,Nat.cast_sub (show 1≤k from hk),Nat.cast_one] at hh
    exact hh
  have hK0 : 0 ≤ (k:ℝ)-1 := by exact (sub_nonneg.mpr (by exact_mod_cast hk))
  have hh : ((k:ℝ)-1)* (Real.log 32*(2:ℝ)^(D*j^3)) ≤
      Real.log 32*(2:ℝ)^(D*(j+1)^3+K*(j+1)^2) :=
    (mul_le_mul_of_nonneg_left hLogP' hK0).trans (hkLog.trans hLogY)
  let A := (3*D+K)*(j+1)^2
  have hPow₁ : D*(j+1)^3+K*(j+1)^2 ≤ D*j^3+A := by
    have h : D*j^3 + A = D*(j+1)^3+K*(j+1)^2 + D*(3*j+2) := by unfold A; ring
    omega
  have hPow₂ := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hPow₁
  rw [_root_.pow_add (2:ℝ) (D*j^3) A] at hPow₂
  have h2A : (1:ℝ) ≤ (2:ℝ)^A := one_le_pow₀ (by norm_num)
  have hM : (k:ℝ)+2 ≤ 4*(2:ℝ)^A := by
    have h := hh.trans (mul_le_mul_of_nonneg_left hPow₂ hu₀.le)
    have hZ : 0 < Real.log 32*(2:ℝ)^(D*j^3) := by positivity
    have h' : (k:ℝ)-1 ≤ (2:ℝ)^A := by
      apply (mul_le_mul_iff_right₀ hZ).mp
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h
    linarith
  have hM' : Real.log ((k:ℝ)+2) ≤ Real.log 2 * ((A:ℝ)+2) := by
    have hh := Real.log_le_log (by positivity : 0 < (k:ℝ)+2) hM
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),Real.log_pow] at hh
    have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
    rw [h4] at hh
    linarith
  have hA : (A:ℝ)+2 ≤ c*(j:ℝ)^2 := by
    have h₀ : ((j:ℝ)+1)^2 ≤ 4*(j:ℝ)^2 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) (show (j:ℝ)+1 ≤ 2*(j:ℝ) by linarith) 2
      nlinarith
    have h₁ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ ((3*D+K:ℕ):ℝ))
    have h₂ : (1:ℝ) ≤ (j:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-1)]
    unfold A c
    push_cast
    push_cast at h₁
    nlinarith only [h₁,h₂]
  have hProd : ((j:ℝ)+1)*(j+2) ≤ 6*(j:ℝ)^2 := by
    exact (mul_le_mul (show (j:ℝ)+1≤2*(j:ℝ) by linarith) (show (j:ℝ)+2≤3*(j:ℝ) by linarith)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hExpJ : j ≤ D*j^3 := by
    have hh : j ≤ j^3 := by
      simpa using Nat.pow_le_pow_right (show 0 < j by omega) (show 1 ≤ 3 by decide)
    have ht := Nat.mul_le_mul_right (j^3) hD
    rw [one_mul] at ht
    exact hh.trans ht
  have hh : 32*((j:ℝ)+1)*(j+2)*((A:ℝ)+2)/ρ ≤ (2:ℝ)^(D*j^3) := by
    have hu := (mul_le_mul hProd hA (by positivity) (by positivity))
    have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : 0 ≤ (32:ℝ))) hρ.le
    have hv' : 32*((j:ℝ)+1)*(j+2)*((A:ℝ)+2)/ρ ≤ 32*(6*(j:ℝ)^2*(c*(j:ℝ)^2))/ρ := by
      simpa only [mul_assoc] using hv
    apply hv'.trans ?_
    have he : 32*(6*(j:ℝ)^2*(c*(j:ℝ)^2))/ρ = 192*c/ρ*(j:ℝ)^4 := by ring
    rw [he]
    exact hPoly.trans (pow_le_pow_right₀ (by norm_num) hExpJ)
  have hρ' : 0 < ρ/(32*((j:ℝ)+1)*(j+2)) := by positivity
  have hh' : (A:ℝ)+2 ≤ (ρ/(32*((j:ℝ)+1)*(j+2)))*(2:ℝ)^(D*j^3) := by
    have hz : ((A:ℝ)+2)*(32*((j:ℝ)+1)*(j+2)/ρ) ≤ (2:ℝ)^(D*j^3) := by
      convert hh using 1 <;> try ring
    have hh' := (le_div_iff₀ (show 0 < 32*((j:ℝ)+1)*(j+2)/ρ by positivity)).mpr hz
    refine hh'.trans_eq ?_
    field_simp
  have h := hM'.trans (mul_le_mul_of_nonneg_left hh' hu₁.le)
  have h' : Real.log 2 * (ρ/(32*((j:ℝ)+1)*(j+2))*(2:ℝ)^(D*j^3)) ≤
      (ρ/(32*((j:ℝ)+1)*(j+2)))*Real.log (P:ℝ) := by
    calc
      _ = (ρ/(32*((j:ℝ)+1)*(j+2)))*(Real.log 2*(2:ℝ)^(D*j^3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 32)) (by positivity)).trans hLogP') hρ'.le
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow hp']
  exact h.trans h'

end GP1201

end

noncomputable section
namespace GP1201
open Finset MeasureTheory Filter
open scoped BigOperators Topology Real

abbrev bP (j : ℕ) := glueScaleP 1 j
abbrev bQ (j : ℕ) := glueScaleQ 1 1 j
abbrev bS (j : ℕ) := glueScalePrimes 1 1 j

theorem bP2 (j : ℕ) : 2 ≤ bP j := by
  unfold bP glueScaleP
  exact (by decide : (2:ℕ) ≤ 32^1).trans
    (Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))))

theorem bPQ (j : ℕ) : bP j ≤ bQ j := by
  unfold bP bQ glueScaleP glueScaleQ glueScaleExponent
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))

theorem bSpr (j q : ℕ) (hq : q ∈ bS j) : q.Prime ∧ bP j < q ∧ q ≤ bQ j := by
  rw [bS,glueScalePrimesEq] at hq
  have hh := Finset.mem_sdiff.mp hq
  have h₁ := Nat.mem_primesLE.mp hh.1
  have h₂ : ¬ q ≤ bP j := fun h => hh.2 (Nat.mem_primesLE.mpr ⟨h,h₁.2⟩)
  exact ⟨h₁.2,lt_of_not_ge h₂,h₁.1⟩

def bA (ρ : ℝ) (j : ℕ) := ρ*(1-1/(2*((j:ℝ)+1)))
def bD (ρ : ℝ) (j : ℕ) := ρ/(4*((j:ℝ)+1)*(j+2))
def bB (ρ : ℝ) (j : ℕ) := bA ρ j+bD ρ j
def bV (ρ : ℝ) (j : ℕ) := (bP j:ℝ)^(-bD ρ j/64)

theorem bD_pos (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) : 0 < bD ρ j := by
  unfold bD
  positivity

theorem bD_anti (ρ : ℝ) (hρ : 0 ≤ ρ) : Antitone (bD ρ) := by
  intro i j hij
  unfold bD
  have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
  apply div_le_div_of_nonneg_left hρ (by positivity)
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem bA_bounds (ρ : ℝ) (hρ : 0 ≤ ρ) (j : ℕ) : ρ/2 ≤ bA ρ j ∧ bA ρ j ≤ ρ := by
  unfold bA
  have h : (0:ℝ) ≤ 1/(2*((j:ℝ)+1)) := by positivity
  have hh : (1:ℝ)/(2*((j:ℝ)+1)) ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  constructor <;> nlinarith only [mul_nonneg hρ h,mul_nonneg hρ (sub_nonneg.mpr hh)]

theorem bA_step (ρ : ℝ) (j : ℕ) : bA ρ (j+1) - bB ρ j = bD ρ j := by
  unfold bB bA bD
  push_cast
  have h₁ : (j:ℝ)+1 ≠ 0 := by positivity
  have h₂ : (j:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

theorem bDStrong (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (((j:ℝ)+2)^4) ≤ (bP j:ℝ)^(bD σ j) := by
  have hlog : 0 < Real.log 32 := by positivity
  filter_upwards [gluePolyExp 6 (1944/(σ*Real.log 32)) (by positivity),eventually_ge_atTop (1:ℕ)] with j hPoly hj
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hJ : (j:ℝ)+2 ≤ 3*j := by linarith
  have hJ₁ : (j:ℝ)+1 ≤ 2*j := by linarith
  have hA := pow_le_pow_left₀ (show (0:ℝ) ≤ (j:ℝ)+2 by positivity) hJ 4
  have hB := mul_le_mul hJ₁ hJ (by positivity : 0 ≤ (j:ℝ)+2) (by positivity : 0 ≤ 2*(j:ℝ))
  have hC := mul_le_mul hA hB (by positivity : 0 ≤ ((j:ℝ)+1)*(j+2))
    (by positivity : 0 ≤ (3*(j:ℝ))^4)
  have he : j ≤ 1*j^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < j by omega) (show 1 ≤ 3 by decide)
  have hD : 4*(((j:ℝ)+2)^4*(((j:ℝ)+1)*(j+2)))/(σ*Real.log 32) ≤ (2:ℝ)^(1*j^3) := by
    calc
      _ ≤ 4*((3*(j:ℝ))^4*((2*(j:ℝ))*(3*(j:ℝ))))/(σ*Real.log 32) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) (by positivity)
      _ = 1944/(σ*Real.log 32)*(j:ℝ)^6 := by ring
      _ ≤ _ := hPoly.trans (pow_le_pow_right₀ (by norm_num) he)
  have hp : (0:ℝ) < (bP j:ℝ) := by exact_mod_cast (show 0 < bP j from (by decide : 0 < 2).trans_le (bP2 j))
  rw [Real.rpow_def_of_pos hp, bP,glueScaleLogP]
  apply Real.exp_le_exp.mpr
  unfold bD
  have hz : (0:ℝ) < 4*((j:ℝ)+1)*(j+2) := by positivity
  apply (mul_le_mul_iff_right₀ hz).mp
  have h := (div_le_iff₀ (show 0 < σ*Real.log 32 by positivity)).mp hD
  calc
    _ = 4*(((j:ℝ)+2)^4*(((j:ℝ)+1)*(j+2))) := by ring
    _ ≤ _ := h.trans_eq (by field_simp <;> ring)

theorem bDScale (ρ c : ℝ) (j : ℕ) : bD (c*ρ) j = c*bD ρ j := by
  unfold bD
  ring

theorem bDInvSmall (σ : ℝ) (hσ : 0 < σ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, (bP j:ℝ)^(-bD σ j) ≤ 1/(C*((j:ℝ)+1)^2) := by
  filter_upwards [bDStrong σ hσ,eventually_ge_atTop (Nat.ceil C+1)] with j hStrong hj
  have hJ : C ≤ (j:ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil C ≤ j by omega))
  have hJ₀ : (0:ℝ) ≤ j := by positivity
  have h₁ : (j:ℝ) ≤ ((j:ℝ)+2)^2 := by nlinarith
  have h₂ : ((j:ℝ)+1)^2 ≤ ((j:ℝ)+2)^2 := by nlinarith
  have h₃ := mul_le_mul (hJ.trans h₁) h₂ (by positivity) (by positivity : 0 ≤ ((j:ℝ)+2)^2)
  have h₄ : C*((j:ℝ)+1)^2 ≤ (((j:ℝ)+2)^4) := h₃.trans_eq (by ring)
  have h₅ : (((j:ℝ)+2)^4) ≤ Real.exp (((j:ℝ)+2)^4) := by linarith [Real.add_one_le_exp (((j:ℝ)+2)^4)]
  have hp : (0:ℝ) ≤ (bP j:ℝ) := by positivity
  rw [Real.rpow_neg hp,←one_div]
  exact one_div_le_one_div_of_le (by positivity) (h₄.trans (h₅.trans hStrong))

theorem bDLogRatio (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ j : ℕ in atTop, Real.log ((bQ j:ℝ)/(bP j:ℝ)) ≤ (bP j:ℝ)^(bD ρ j/64) := by
  filter_upwards [bDStrong ((1/64)*ρ) (by positivity)] with j hj
  have hlog₂ : Real.log 2 ≤ (1:ℝ) := by linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)]
  have hLog32 : Real.log 32 ≤ (5:ℝ) := by
    have hh : Real.log (32:ℝ) = 5*Real.log 2 := by
      rw [show (32:ℝ) = 2^5 by norm_num,Real.log_pow]
      norm_num
    linarith
  have hlog5 : Real.log 5 ≤ (4:ℝ) := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<5) (by norm_num : (5:ℝ)≠1)]
  have hQP : (0:ℝ) < (bP j:ℝ) := by
    exact_mod_cast (show 0<bP j from (by decide : 0<2).trans_le (bP2 j))
  have hQQ : (0:ℝ) < (bQ j:ℝ) := by
    exact_mod_cast (show 0<bQ j from (by decide : 0<2).trans_le ((bP2 j).trans (bPQ j)))
  have h₁ : Real.log ((bQ j:ℝ)/(bP j:ℝ)) ≤ Real.log (bQ j:ℝ) := by
    rw [Real.log_div hQQ.ne' hQP.ne']
    have hh : (1:ℝ) ≤ (bP j:ℝ) := by exact_mod_cast (show 1≤bP j from (by decide : 1≤2).trans (bP2 j))
    linarith [Real.log_nonneg hh]
  have h₂ : 5*(2:ℝ)^(1*j^3+1*j^2) ≤ Real.exp (((j:ℝ)+2)^4) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by positivity),Real.log_pow,Real.log_exp]
    have hn : (0:ℝ) ≤ (j:ℝ) := by positivity
    have hp : (0:ℝ) ≤ ((1*j^3+1*j^2:ℕ):ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left hlog₂ hp
    push_cast at hh
    push_cast
    nlinarith only [hlog5,hh,hn,sq_nonneg (j:ℝ),mul_nonneg hn (sq_nonneg (j:ℝ)),sq_nonneg ((j:ℝ)^2)]
  have h₃ := mul_le_mul_of_nonneg_right hLog32 (by positivity : (0:ℝ) ≤ (2:ℝ)^(1*j^3+1*j^2))
  rw [bDScale, show (1/64:ℝ)*bD ρ j = bD ρ j/64 by ring] at hj
  exact h₁.trans ((by simpa only [bQ,glueScaleLogQ] using h₃ : Real.log (bQ j:ℝ) ≤ 5*(2:ℝ)^(1*j^3+1*j^2)).trans (h₂.trans hj))

theorem bTail (j₀ J : ℕ) (hj₀ : 0 < j₀) :
    (∑ i ∈ range J, (1:ℝ)/((j₀+i:ℕ):ℝ)^2) ≤ 2/(j₀:ℝ) := by
  have h₀ : (0:ℝ) < j₀ := by exact_mod_cast hj₀
  have h1 (i : ℕ) : (1:ℝ)/((j₀+i:ℕ):ℝ)^2 ≤
      2*(1/((j₀+i:ℕ):ℝ)-1/((j₀+(i+1):ℕ):ℝ)) := by
    have h : (1:ℝ) ≤ ((j₀+i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j₀+i by omega)
    simp only [Nat.cast_add,Nat.cast_one]
    have hx : (0:ℝ) < (j₀:ℝ)+i := by positivity
    have hy : (0:ℝ) < (j₀:ℝ)+(i+1:ℝ) := by positivity
    push_cast at h
    field_simp
    nlinarith
  have h2 (n : ℕ) : (∑ i ∈ range n, (1:ℝ)/((j₀+i:ℕ):ℝ)^2) ≤
      2*(1/(j₀:ℝ)-1/((j₀+n:ℕ):ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h := h1 n
      linarith
  apply (h2 J).trans
  have h : (0:ℝ) ≤ 1/((j₀+J:ℕ):ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ h) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end GP1201
end

noncomputable section
namespace GP1201
open Finset MeasureTheory Filter
open scoped BigOperators Topology Real

def bBin (S : Finset ℕ) (u : ℕ → ℕ) (p : ℕ) : Finset ℕ := S.filter (fun q => u q = p)
def bTop (v : ℝ) (p : ℕ) : ℕ := ⌊(1+v)*(p:ℝ)⌋₊
def bCoef (X : ℕ) (ε : ℝ) (J : Finset (Finset ℕ)) (S : Finset ℕ) (m : ℕ) : ℂ :=
  freezeReducedDP X ε J S m * (ramWeight S m:ℂ)
def bApprox (X : ℕ) (ε : ℝ) (J : Finset (Finset ℕ)) (S : Finset ℕ) (u : ℕ → ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ S.image u, plainSet (bBin S u p) t * DP (cof X p) (bCoef X ε J S) t

theorem bCoefBound (X : ℕ) (ε : ℝ) (J : Finset (Finset ℕ)) (S : Finset ℕ) (m : ℕ) :
    ‖bCoef X ε J S m‖ ≤ 1 := by
  classical
  have hp : (1:ℝ) ≤ ((sDiv S m).card:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (sDiv S m).card]
  have hr : ramWeight S m ≤ 1 := by
    unfold ramWeight
    simpa [←one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp
  have hn : 0 ≤ ramWeight S m := by unfold ramWeight; positivity
  unfold bCoef freezeReducedDP
  split_ifs
  · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] using hr
  · simp

theorem bApproxCont (X : ℕ) (ε : ℝ) (J : Finset (Finset ℕ)) (S : Finset ℕ) (u : ℕ → ℕ) :
    Continuous (bApprox X ε J S u) := by
  unfold bApprox plainSet DP unitPhase
  fun_prop

theorem bBinCont (S : Finset ℕ) (u : ℕ → ℕ) (p : ℕ) :
    Continuous (plainSet (bBin S u p)) := by
  unfold plainSet unitPhase
  fun_prop

theorem bAnchorRange (S : Finset ℕ) (P Q : ℕ) (hS : S ⊆ Icc P Q)
    (u : ℕ → ℕ) (v : ℝ) (hU : freezeAnchor S u v) (p : ℕ) (hp : p ∈ S.image u) :
    0 < p ∧ (P:ℝ) ≤ (1+v)*(p:ℝ) ∧ p ≤ Q ∧
      ∀ q ∈ bBin S u p, p ≤ q ∧ q ≤ bTop v p := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hp,ha,hb⟩ := hU q hq
  have hP : (P:ℝ) ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS hq)).1
  refine ⟨hp,hP.trans hb,ha.trans (Finset.mem_Icc.mp (hS hq)).2,?_⟩
  intro r hr
  obtain ⟨hr,her⟩ := Finset.mem_filter.mp hr
  obtain ⟨_,hr1,hr2⟩ := hU r hr
  rw [her] at hr1 hr2
  exact ⟨hr1,Nat.le_floor hr2⟩

theorem bTopBounds (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (p : ℕ) :
    p ≤ bTop v p ∧ (bTop v p:ℝ) ≤ 2*p := by
  have hh : (p:ℝ) ≤ (1+v)*(p:ℝ) := by nlinarith [mul_nonneg hv (Nat.cast_nonneg (α:=ℝ) p)]
  exact ⟨Nat.le_floor hh,(Nat.floor_le (by positivity)).trans (by
    have := mul_le_mul_of_nonneg_right (show (1:ℝ)+v≤2 by linarith) (Nat.cast_nonneg (α:=ℝ) p)
    exact this)⟩

theorem bBinHarmonic (S : Finset ℕ) (u : ℕ → ℕ) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hU : freezeAnchor S u v) (p : ℕ) (hp : 0 < p) :
    (∑ q ∈ bBin S u p, (q:ℝ)⁻¹) ≤ 2 := by
  have hmem : ∀ q ∈ bBin S u p, p ≤ q ∧ q ≤ bTop v p := by
    intro q hq
    have ⟨hq,he⟩ := Finset.mem_filter.mp hq
    have ⟨_,ha,hb⟩ := hU q hq
    rw [he] at ha hb
    exact ⟨ha,Nat.le_floor hb⟩
  have hN : ((bBin S u p).card:ℝ) ≤ (2:ℝ)*p := by
    apply le_trans ?_ (bTopBounds v hv hv' p).2
    have hs : bBin S u p ⊆ Ioc 0 (bTop v p) := by
      intro q hq
      have hh := hmem q hq
      exact mem_Ioc.mpr ⟨hp.trans_le hh.1,hh.2⟩
    have hh := card_le_card hs
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact_mod_cast hh
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  calc
    _ ≤ ∑ _q ∈ bBin S u p, (p:ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      exact inv_anti₀ hp' (by exact_mod_cast (hmem q hq).1)
    _ = ((bBin S u p).card:ℝ)*(p:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq (by field_simp)

theorem bCofSize (X p : ℕ) (hX : 0 < X) (hp : 0 < p) (m : ℕ) (hm : m ∈ cof X p) :
    0 < m ∧ (m:ℝ) ≤ 4*(X:ℝ)/p := by
  have h := Finset.mem_Ico.mp ((cofMem X p m hX hp).mp hm)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine ⟨((Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1),?_⟩
  apply (le_div_iff₀ hp').mpr
  rw [mul_comm]
  exact_mod_cast (show p*m ≤ 4*X from h.2.le)

theorem bCofData (X p : ℕ) (hX : 0 < X) (hp : 0 < p) (hpX : p ≤ X) :
    let N := ⌊4*(X:ℝ)/p⌋₊
    0 < N ∧ (N:ℝ) ≤ 4*(X:ℝ)/p ∧ cof X p ⊆ Icc 1 N := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hX' : (p:ℝ) ≤ X := by exact_mod_cast hpX
  have hh : (1:ℝ) ≤ 4*(X:ℝ)/p := by apply (le_div_iff₀ hp').mpr; linarith
  refine ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by simpa only [Nat.cast_one] using hh)),Nat.floor_le (by positivity),?_⟩
  intro m hm
  obtain ⟨h₁,h₂⟩ := bCofSize X p hX hp m hm
  exact mem_Icc.mpr ⟨h₁,Nat.le_floor h₂⟩

theorem bPowDegree (P Y : ℕ) (hP : 1 < P) (hY : 1 < Y) :
    ∃ k : ℕ, 0 < k ∧ Y ≤ P^k ∧ P^k ≤ P*Y ∧ P^(k-1) ≤ Y := by
  let k := Nat.log P (Y-1)+1
  have hp : Y-1 < P^k := by simpa [k,Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self hP (Y-1)
  have hl := Nat.pow_log_le_self P (show Y-1 ≠ 0 by omega)
  have hh : Y ≤ P^k := by omega
  have hu : P^k ≤ P*Y := by
    unfold k
    rw [_root_.pow_succ']
    exact Nat.mul_le_mul_left P (hl.trans (by omega))
  exact ⟨k,Nat.succ_pos _,hh,hu,by simpa only [k,Nat.add_sub_cancel] using hl.trans (show Y-1 ≤ Y by omega)⟩

theorem bLargeFromAnchor (v a β : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1)
    (p : ℕ) (hp : 0 < p) (hh : (2:ℝ) ≤ (p:ℝ)^(β-a)) :
    (bTop v p:ℝ)^(1-β) ≤ (p:ℝ)^(1-a) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  calc
    _ ≤ (2*(p:ℝ))^(1-β) := Real.rpow_le_rpow (by positivity) (bTopBounds v hv hv' p).2 (by linarith)
    _ = (2:ℝ)^(1-β)*(p:ℝ)^(1-β) := Real.mul_rpow (by norm_num) hp'.le
    _ ≤ (2:ℝ)*(p:ℝ)^(1-β) := by
      have h₂ : (1-β:ℝ) ≤ 1 := by linarith
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂).trans_eq (Real.rpow_one 2)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by
      rw [←Real.rpow_add hp']; congr 1; ring)

theorem bBandBox (X : ℕ) (L : ℝ) : band X L ⊆ Set.Icc (-(X:ℝ)/L) (X/L) := Set.sdiff_subset

theorem bBandBox' (X : ℕ) (L : ℝ) : band X L ⊆ Set.Icc (-((X:ℝ)/L)) (X/L) := by
  simpa only [neg_div] using bBandBox X L

theorem bBandMeas (X : ℕ) (L : ℝ) : MeasurableSet (band X L) := measurableSet_Icc.diff measurableSet_Icc

theorem bWinLoss (X : ℕ) (hX : 0 < X) (ε : ℝ) (_he : ε ≤ 1/4) (L : ℝ) (hL : 1 ≤ L)
    (J : Finset (Finset ℕ)) (hP : ∀ S ∈ J, ∀ q ∈ S, q.Prime)
    (hM : ∀ S ∈ J, 0 < nMean S) :
    (∫ t in band X L, ‖plainSet (exceptionalPrime ε X \ freezeCommonSet X ε J) t‖^2) ≤
      ramC * X * (∑ S ∈ J, (4*(X:ℝ)+2*S.card)/nMean S) := by
  classical
  let R := exceptionalPrime ε X \ freezeCommonSet X ε J
  have hSub : exceptionalPrime ε X ⊆ W X := Finset.filter_subset _ _
  have hR : R ⊆ W X := (Finset.sdiff_subset).trans hSub
  have hR4 : exceptionalPrime ε X ⊆ Ioc 0 (4*X) := by
    intro n hn
    have hh := Finset.mem_Ico.mp (hSub hn)
    exact mem_Ioc.mpr ⟨hX.trans_le hh.1,hh.2.le⟩
  have hEq : R = freezeMiss (exceptionalPrime ε X) J := by
    ext n
    by_cases h : n ∈ exceptionalPrime ε X
    · have hp : freezeLarge ε X n := by
        by_contra hc
        apply (mem_filter.mp h).2
        intro q hq hqd
        exact le_of_not_gt (fun hlt => hc ⟨q,hq,hlt,hqd⟩)
      simp only [R,freezeCommonSet,freezeMiss,Finset.mem_sdiff,mem_filter,h,hSub h,true_and,hp]
    · simp [R,freezeMiss,h]
  have hU : (X:ℝ)/L ≤ 8*(X:ℝ) := by
    have hx : (X:ℝ)/L ≤ X := by rw [div_le_iff₀ (by linarith)]; nlinarith [Nat.cast_nonneg (α:=ℝ) X]
    linarith [Nat.cast_nonneg (α:=ℝ) X]
  have hT : (X:ℝ)/L ≤ 2*(4*(X:ℝ)) := hU.trans_eq (by ring)
  have hh := dp_interval R (fun _ => (1:ℂ)) ((X:ℝ)/L) (4*(X:ℝ))
      (by exact_mod_cast (show 0<4*X by omega)) hT (fun n hn => by
        have h := Finset.mem_Ico.mp (hR hn)
        exact ⟨hX.trans_le h.1,by exact_mod_cast h.2.le⟩)
  have hEqDP : ∀ t, DP R (fun _ => (1:ℂ)) t = plainSet R t := by intro t; simp [DP,plainSet,unitPhase]
  simp_rw [hEqDP,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  have hInt : Continuous (fun t => ‖plainSet R t‖^2) := by unfold plainSet unitPhase; fun_prop
  have hI : (∫ t in band X L, ‖plainSet R t‖^2) ≤
      ∫ t in Set.Icc (-((X:ℝ)/L)) ((X:ℝ)/L), ‖plainSet R t‖^2 :=
    setIntegral_mono_set hInt.integrableOn_Icc (.of_forall fun _ => sq_nonneg _) (.of_forall (bBandBox' X L))
  have hR' : (R.card:ℝ) ≤ ∑ S ∈ J, (4*(X:ℝ)+2*S.card)/nMean S := by
    rw [hEq]
    exact freezeCommonLost (exceptionalPrime ε X) J (4*X) hR4 hP hM |>.trans_eq (by push_cast; rfl)
  unfold ramC
  exact hI.trans (hh.trans ((mul_le_mul_of_nonneg_left hR' (by positivity)).trans_eq (by ring)))

end GP1201
end

noncomputable section
namespace GP1201
open Finset MeasureTheory Filter
open scoped BigOperators Topology Real

theorem bSSub (j : ℕ) : bS j ⊆ Icc (bP j) (bQ j) := by
  intro q hq
  have hh := bSpr j q hq
  exact mem_Icc.mpr ⟨hh.2.1.le,hh.2.2⟩

theorem bQ2 (j : ℕ) : 2 ≤ bQ j := (bP2 j).trans (bPQ j)
theorem bPr (j : ℕ) : (1:ℝ) ≤ (bP j:ℝ) := by exact_mod_cast (show 1 ≤ bP j from (by decide : 1≤2).trans (bP2 j))
theorem bPrPos (j : ℕ) : (0:ℝ) < (bP j:ℝ) := lt_of_lt_of_le zero_lt_one (bPr j)

theorem bVBounds (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) : 0 < bV ρ j ∧ bV ρ j ≤ 1 := by
  unfold bV
  refine ⟨Real.rpow_pos_of_pos (bPrPos j) _,?_⟩
  apply Real.rpow_le_one_of_one_le_of_nonpos (bPr j)
  linarith [bD_pos ρ hρ j]

theorem bChoose (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∃ u : ℕ → ℕ, freezeAnchor (bS j) u (bV ρ j) ∧
      (∀ q ∈ bS j, bP j ≤ u q) ∧
      ((bS j).image u).card ≤ 3*(bP j:ℝ)^(bD ρ j/32) := by
  filter_upwards [bDLogRatio ρ hρ] with j hLog
  have hP : 0 < bP j := (by decide : 0<2).trans_le (bP2 j)
  obtain ⟨u,hu,hN⟩ := freezeAnchorsPower (bS j) (bP j) (bQ j) hP (bPQ j) (bSSub j)
    (bD ρ j) (bD_pos ρ hρ j) hLog
  refine ⟨fun q => max (bP j) (u q),?_,fun q _ => le_max_left _ _,?_⟩
  · intro q hq
    have hh := hu q hq
    refine ⟨hP.trans_le (le_max_left _ _),max_le (bSpr j q hq).2.1.le hh.2.1,?_⟩
    exact hh.2.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) (by
      change 0 ≤ (1:ℝ)+bV ρ j
      linarith [(bVBounds ρ hρ j).1]))
  · have hh : ((bS j).image (fun q => max (bP j) (u q))).card ≤ ((bS j).image u).card := by
      change ((bS j).image ((fun a => max (bP j) a) ∘ u)).card ≤ ((bS j).image u).card
      rw [←Finset.image_image]
      exact Finset.card_image_le
    exact (Nat.cast_le.mpr hh).trans hN

theorem bEdgeDecay (ρ : ℝ) (hρ : 0 < ρ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, bV ρ j ≤ 1/(C*((j:ℝ)+1)^2) ∧
      1/((bP j:ℝ)-1) ≤ 1/(C*((j:ℝ)+1)^2) ∧
      (bP j:ℝ)^(-(45*bD ρ j/32)) ≤ 1/(C*((j:ℝ)+1)^2) := by
  filter_upwards [bDInvSmall ((1/64)*ρ) (by positivity) C hC,
    bDInvSmall ρ hρ (2*C) (by positivity),bDInvSmall ((45/32)*ρ) (by positivity) C hC,
    eventually_ge_atTop ⌈ρ⌉₊] with j hV hI hM hj
  rw [bDScale, show (1/64:ℝ)* bD ρ j = bD ρ j / 64 by ring] at hV
  rw [bDScale, show (45/32:ℝ)*bD ρ j = 45*bD ρ j/32 by ring] at hM
  have hD : bD ρ j ≤ 1 := by
    have hjr : ρ ≤ (j:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    unfold bD
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
  have hP : (2:ℝ) ≤ (bP j:ℝ) := by exact_mod_cast bP2 j
  have hP' : (0:ℝ) < (bP j:ℝ) := bPrPos j
  refine ⟨(by simpa only [bV,neg_div] using hV),?_,hM⟩
  calc
    _ ≤ 2/(bP j:ℝ) := by
      apply (div_le_div_iff₀ (by linarith) hP').mpr
      linarith
    _ ≤ 2*(bP j:ℝ)^(-bD ρ j) := by
      have h := Real.rpow_le_rpow_of_exponent_le (bPr j) (show (-1:ℝ) ≤ -bD ρ j by linarith)
      rw [Real.rpow_neg_one] at h
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hI (by norm_num)).trans_eq (by field_simp <;> ring)

theorem bAnchStep (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ j : ℕ in atTop, (2:ℝ) ≤ (bP j:ℝ)^(bD ρ j) := by
  filter_upwards [bDStrong ρ hρ] with j hj
  apply le_trans ?_ hj
  have h : (1:ℝ) ≤ (j:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have h' : (1:ℝ) ≤ ((j:ℝ)+2)^4 := one_le_pow₀ h
  linarith [Real.add_one_le_exp (((j:ℝ)+2)^4)]

theorem bFirstRate (ρ : ℝ) (hρ : 0 < ρ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop,
      144*primeMomentC*(bP j:ℝ)^(-2*bA ρ j+bD ρ j/16) ≤ 1/C := by
  have hm : 0 < 144*primeMomentC := by unfold primeMomentC; positivity
  filter_upwards [bDInvSmall ρ hρ (C*(144*primeMomentC)) (by positivity)] with j hj
  have hb := (bA_bounds ρ hρ.le j).1
  have hD : bD ρ j ≤ ρ/8 := by
    unfold bD
    have h : (8:ℝ) ≤ 4*((j:ℝ)+1)*(j+2) := by nlinarith [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
    exact div_le_div_of_nonneg_left hρ.le (by norm_num) h
  have hE : -2*bA ρ j+bD ρ j/16 ≤ -bD ρ j := by linarith
  have hJ : (1:ℝ) ≤ ((j:ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hC' : C*(144*primeMomentC) ≤ C*(144*primeMomentC)*((j:ℝ)+1)^2 := by
    exact le_mul_of_one_le_right (by positivity) hJ
  calc
    _ ≤ 144*primeMomentC*(bP j:ℝ)^(-bD ρ j) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (bPr j) hE) hm.le
    _ ≤ 144*primeMomentC*(1/(C*(144*primeMomentC))) :=
      mul_le_mul_of_nonneg_left (hj.trans (one_div_le_one_div_of_le (by positivity) hC')) hm.le
    _ = _ := by field_simp [ne_of_gt (show 0<primeMomentC by unfold primeMomentC; positivity)]

end GP1201
end

noncomputable section
namespace GP1201
open Finset MeasureTheory Filter
open scoped BigOperators Topology Real

theorem bFirstMain (X : ℕ) (hX : 0 < X) (ε : ℝ) (L : ℝ) (j : ℕ) (hL : (bQ j:ℝ) ≤ L)
    (J : Finset (Finset ℕ)) (ρ : ℝ) (hρ : 0 < ρ)
    (u : ℕ → ℕ) (hLower : ∀ q ∈ bS j, bP j ≤ u q)
    (hU : freezeAnchor (bS j) u (bV ρ j))
    (hN : (((bS j).image u).card:ℝ) ≤ 3*(bP j:ℝ)^(bD ρ j/32))
    (A : Set ℝ) (hA : MeasurableSet A) (hSub : A ⊆ band X L)
    (hSmall : ∀ t ∈ A, ∀ p ∈ (bS j).image u, ‖plainSet (bBin (bS j) u p) t‖ ≤ (p:ℝ)^(1-bA ρ j)) :
    (∫ t in A, ‖bApprox X ε J (bS j) u t‖^2) ≤
      144*primeMomentC*(bP j:ℝ)^(-2*bA ρ j+bD ρ j/16)*(X:ℝ)^2 := by
  let I := (bS j).image u
  let T := (X:ℝ)/L
  let f (p : ℕ) (t : ℝ) := plainSet (bBin (bS j) u p) t * DP (cof X p) (bCoef X ε J (bS j)) t
  have hf : ∀ p ∈ I, Continuous (f p) := by
    intro p _
    unfold f plainSet unitPhase DP
    fun_prop
  have hBox : A ⊆ Set.Icc (-T) T := hSub.trans (bBandBox' X L)
  have hC : ∀ p ∈ I, (∫ t in A, ‖f p t‖^2) ≤
      16*primeMomentC*(X:ℝ)^2*(bP j:ℝ)^(-2*bA ρ j) := by
    intro p hp
    have hh := bAnchorRange (bS j) (bP j) (bQ j) (bSSub j) u (bV ρ j) hU p hp
    have hPp : bP j ≤ p := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact hLower q hq
    have hp' : (0:ℝ) < p := by exact_mod_cast hh.1
    have hLp : (p:ℝ) ≤ L := (Nat.cast_le.mpr hh.2.2.1).trans hL
    have hT : T ≤ 8*(X:ℝ)/p := by
      unfold T
      apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) X) hp' hLp)
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) X]) hp'.le
    have hα : 0 ≤ bA ρ j := by linarith [(bA_bounds ρ hρ.le j).1]
    have hM := freezeFirstBlock (cof X p) X p hX hh.1 (fun m hm => bCofSize X p hX hh.1 m hm)
      (bCoef X ε J (bS j)) (fun m _ => bCoefBound X ε J (bS j) m)
      T (bA ρ j) hT (plainSet (bBin (bS j) u p)) (bBinCont (bS j) u p)
      A hA hBox (fun t ht => hSmall t ht p hp)
    apply hM.trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (bPrPos _) (Nat.cast_le.mpr hPp) (by linarith))
      (by unfold primeMomentC; positivity)
  have h := freezeFiniteMVT I f A hA T hBox hf
  change (∫ t in A, ‖bApprox X ε J (bS j) u t‖^2) ≤ _ at h
  have hm : 0 ≤ 16*primeMomentC*(X:ℝ)^2*(bP j:ℝ)^(-2*bA ρ j) := by unfold primeMomentC; positivity
  calc
    _ ≤ _ := h
    _ ≤ (I.card:ℝ)*(∑ _p ∈ I, 16*primeMomentC*(X:ℝ)^2*(bP j:ℝ)^(-2*bA ρ j)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hC) (by positivity)
    _ = (I.card:ℝ)^2*(16*primeMomentC*(X:ℝ)^2*(bP j:ℝ)^(-2*bA ρ j)) := by
      rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (3*(bP j:ℝ)^(bD ρ j/32))^2*(16*primeMomentC*(X:ℝ)^2*(bP j:ℝ)^(-2*bA ρ j)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN 2) hm
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast (bPrPos j).le]; push_cast
      have hR : ((bP j:ℝ)^((bD ρ j/32)*(2:ℝ)))*((bP j:ℝ)^(-2*bA ρ j)) =
          (bP j:ℝ)^(-2*bA ρ j+bD ρ j/16) := by
        rw [←Real.rpow_add (bPrPos j)]
        congr 1
        ring
      rw [show (3:ℝ)^2*((bP j:ℝ)^((bD ρ j/32)*(2:ℝ)))*
          (16*primeMomentC*(X:ℝ)^2*(bP j:ℝ)^(-2*bA ρ j)) =
        144*primeMomentC*(((bP j:ℝ)^((bD ρ j/32)*(2:ℝ)))*((bP j:ℝ)^(-2*bA ρ j)))*(X:ℝ)^2 by ring,hR]

theorem bAdjMain (ρ : ℝ) (hρ : 0 < ρ) (hrad : ρ ≤ 1/2) :
    ∀ᶠ j : ℕ in atTop, ∀ (X : ℕ) (ε L : ℝ) (J : Finset (Finset ℕ))
      (hX : 0 < X) (hX' : bQ (j+1) ≤ X) (hL : 1 ≤ L)
      (u u' : ℕ → ℕ) (hu : freezeAnchor (bS j) u (bV ρ j))
      (hu' : freezeAnchor (bS (j+1)) u' (bV ρ (j+1)))
      (hLo : ∀ q ∈ bS j, bP j ≤ u q) (hLo' : ∀ q ∈ bS (j+1), bP (j+1) ≤ u' q)
      (hN : (((bS j).image u).card:ℝ) ≤ 3*(bP j:ℝ)^(bD ρ j/32))
      (hN' : (((bS (j+1)).image u').card:ℝ) ≤ 3*(bP (j+1):ℝ)^(bD ρ (j+1)/32))
      (A : Set ℝ) (hA : MeasurableSet A) (hSub : A ⊆ band X L)
      (hSmall : ∀ t ∈ A, ∀ p ∈ (bS (j+1)).image u',
        ‖plainSet (bBin (bS (j+1)) u' p) t‖ ≤ (p:ℝ)^(1-bA ρ (j+1)))
      (hLarge : ∀ t ∈ A, ∃ p ∈ (bS j).image u,
        (p:ℝ)^(1-bA ρ j) < ‖plainSet (bBin (bS j) u p) t‖),
      (∫ t in A, ‖bApprox X ε J (bS (j+1)) u' t‖^2) ≤
        (432*primeMomentC)*(bP (j+1):ℝ)^(-(45*bD ρ j/32))*(X:ℝ)^2 := by
  filter_upwards [glueScaleSeparated 1 1 (by decide) (by decide) ρ hρ,
    glueScaleDegreeBound 1 1 (by decide) ρ hρ,bAnchStep ρ hρ] with j hSep hDegree hStep
  intro X ε L J hX hX' hL u u' hu hu' hLo hLo' hN hN' A hA hSub hSmall hLarge
  let I := (bS (j+1)).image u'
  let K := (bS j).image u
  let P (p : ℕ) := bTop (bV ρ j) p
  let v := bV ρ j
  let F (p : ℕ) := plainSet (bBin (bS (j+1)) u' p)
  let N (p : ℕ) := ⌊4*(X:ℝ)/p⌋₊
  let T := (X:ℝ)/L
  let α := bA ρ (j+1)
  let β := bB ρ j
  have hGap : α-β = bD ρ j := bA_step ρ j
  have hαβ : β < α := by linarith [bD_pos ρ hρ j]
  have hβ : β ≤ 1/2 := le_trans hαβ.le ((bA_bounds ρ hρ.le (j+1)).2.trans hrad)
  have hβ₀ : 0 ≤ β := by have := (bA_bounds ρ hρ.le j).1; unfold β bB; linarith [bD_pos ρ hρ j]
  have hv := bVBounds ρ hρ j
  have hAnchor₁ p (hp : p ∈ I) := bAnchorRange (bS (j+1)) (bP (j+1)) (bQ (j+1)) (bSSub (j+1))
    u' _ hu' p hp
  have hAnchor₀ p (hp : p ∈ K) := bAnchorRange (bS j) (bP j) (bQ j) (bSSub j)
    u _ hu p hp
  have hY₁ p (hp : p ∈ I) : bP (j+1) ≤ p := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hLo' q hq
  have hY₀ p (hp : p ∈ K) : bP j ≤ p := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hLo q hq
  have hP₀ p (hp : p ∈ K) : bP j ≤ P p := (hY₀ p hp).trans (bTopBounds v hv.1.le hv.2 p).1
  have hP₁ p (hp : p ∈ K) : (P p:ℝ) ≤ 2*(bQ j:ℝ) :=
    (bTopBounds v hv.1.le hv.2 p).2.trans (by
      have hh : (p:ℝ) ≤ bQ j := by exact_mod_cast (hAnchor₀ p hp).2.2.1
      linarith)
  have hPsmall p (hp : p ∈ K) q (hq : q ∈ I) : (P p:ℝ) ≤ (q:ℝ)^((α-β)/4) := by
    rw [hGap,show bD ρ j/4 = ρ/(16*((j:ℝ)+1)*(j+2)) by unfold bD; rw [div_div]; congr 1 <;> ring]
    exact (hP₁ p hp).trans (hSep.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (hY₁ q hq)) (by positivity)))
  have hPY p (hp : p ∈ K) q (hq : q ∈ I) : P p ≤ q := by
    have h : ((α-β)/4) ≤ 1 := by linarith [(bA_bounds ρ hρ.le (j+1)).2]
    have hq' : (1:ℝ) ≤ q := (bPr _).trans (Nat.cast_le.mpr (hY₁ q hq))
    exact_mod_cast (hPsmall p hp q hq).trans ((Real.rpow_le_rpow_of_exponent_le hq' h).trans_eq (Real.rpow_one _))
  have hExists (q p : ℕ) : ∃ k : ℕ, (q ∈ I → p ∈ K →
      0 < k ∧ q ≤ (P p)^k ∧ (P p)^k ≤ (P p)*q ∧ (P p)^(k-1) ≤ q) := by
    by_cases h : q ∈ I ∧ p ∈ K
    · obtain ⟨k,hk⟩ := bPowDegree (P p) q (lt_of_lt_of_le (by decide : 1<2) ((bP2 j).trans (hP₀ p h.2)))
        (lt_of_lt_of_le (by decide : 1<2) ((bP2 (j+1)).trans (hY₁ q h.1)))
      exact ⟨k,fun _ _ => hk⟩
    · exact ⟨0,fun hq hp => False.elim (h ⟨hq,hp⟩)⟩
  choose k hk using hExists
  have hCard₁ : (I.card:ℝ) ≤ 3*(bP (j+1):ℝ)^((α-β)/32) := by
    rw [hGap]
    exact hN'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (bPr _) (by
      have h := bD_anti ρ hρ.le (show j≤j+1 by omega)
      linarith)) (by norm_num))
  have hCard₀ : (K.card:ℝ) ≤ 3*(bP (j+1):ℝ)^((α-β)/32) := by
    rw [hGap]
    exact hN.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (glueScalePMono 1 (show j≤j+1 by omega))) (by linarith [bD_pos ρ hρ j])) (by norm_num))
  have hData : ∀ i ∈ I, bP (j+1) ≤ i ∧ 0 < N i ∧ (N i:ℝ) ≤ 4*(X:ℝ)/(i:ℝ) ∧
      cof X i ⊆ Icc 1 (N i) ∧ (∀ r ∈ cof X i, ‖bCoef X ε J (bS (j+1)) r‖ ≤ 1) ∧ Continuous (F i) := by
    intro i hi
    have hh := hAnchor₁ i hi
    have hc := bCofData X i hX hh.1 (hh.2.2.1.trans hX')
    exact ⟨hY₁ i hi,hc.1,hc.2.1,hc.2.2,fun r _ => bCoefBound X ε J _ r,bBinCont _ u' i⟩
  have hPrev : ∀ p ∈ K, 0 < P p ∧ (∀ q ∈ bBin (bS j) u p, q.Prime ∧ q ≤ P p) ∧
      (∑ q ∈ bBin (bS j) u p, (q:ℝ)⁻¹) ≤ 2 := by
    intro p hp
    have h := hAnchor₀ p hp
    exact ⟨((by decide : 0<2).trans_le ((bP2 j).trans (hP₀ p hp))),fun q hq =>
      ⟨(bSpr j q (mem_filter.mp hq).1).1,(h.2.2.2 q hq).2⟩,bBinHarmonic _ u _ hv.1.le hv.2 hu p h.1⟩
  have hPair : ∀ i ∈ I, ∀ p ∈ K, (i:ℝ) ≤ (P p:ℝ)^(k i p) ∧
      (P p:ℝ)^(k i p) ≤ (P p:ℝ)*i ∧ (P p:ℝ) ≤ (i:ℝ)^((α-β)/4) ∧
      ((k i p:ℝ)+2)^(k i p) ≤ (i:ℝ)^((α-β)/4) := by
    intro i hi p hp
    obtain ⟨hk₀,hk₁,hk₂,hk₃⟩ := hk i p hi hp
    refine ⟨by exact_mod_cast hk₁,by exact_mod_cast hk₂,hPsmall p hp i hi,?_⟩
    apply freezeDegreeCost (P p) i (k i p) (hPrev p hp).1 (hAnchor₁ i hi).1 (hPY p hp i hi) hk₂
      ((α-β)/4) (by linarith)
    rw [hGap,show bD ρ j/4/2 = ρ/(32*((j:ℝ)+1)*(j+2)) by unfold bD; rw [div_div,div_div]; congr 1 <;> ring]
    exact hDegree (P p) i (k i p) (hP₀ p hp) (hAnchor₁ i hi).1 (hAnchor₁ i hi).2.2.1 hk₀ hk₃
  have hBig : ∀ t ∈ A, ∃ p ∈ K, (P p:ℝ)^(1-β) ≤ ‖plainSet (bBin (bS j) u p) t‖ := by
    intro t ht
    obtain ⟨p,hp,hq⟩ := hLarge t ht
    refine ⟨p,hp,le_trans ?_ hq.le⟩
    apply bLargeFromAnchor v (bA ρ j) β hv.1.le hv.2 hβ₀ (by linarith) p (hAnchor₀ p hp).1
    rw [show β-bA ρ j=bD ρ j by unfold β bB; ring]
    exact hStep.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (hY₀ p hp)) (bD_pos ρ hρ j).le)
  have hh : T ≤ (X:ℝ) := by
    unfold T
    rw [div_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_right (by positivity) hL
  have H := freezeOneScale I K X (bP (j+1)) hX ((by decide : 0<2).trans_le (bP2 _))
    (fun p => p) N P (bBin (bS j) u) (cof X) (fun _ => bCoef X ε J (bS (j+1)))
    F k T α β hαβ hβ hh hCard₁ hCard₀ hData hPrev hPair A hA (hSub.trans (bBandBox' X L)) hSmall hBig
  rw [hGap] at H
  exact H.trans_eq (by ring)

end GP1201
end

noncomputable section
namespace GP1201
open Finset MeasureTheory Filter
open scoped BigOperators Topology Real

theorem bLogEventually (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ Real.log (X:ℝ) := by
  apply (tendsto_atTop.1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) C

theorem bSubpower (A C b : ℝ) (hA : 0 ≤ A) (hC : 0 < C) (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, C * Real.exp (A*Real.sqrt (Real.log (X:ℝ))) ≤ (X:ℝ)^b := by
  filter_upwards [bLogEventually ((2*A/b)^2),bLogEventually (2*|Real.log C|/b),eventually_ge_atTop (1:ℕ)]
    with X h₁ h₂ hX
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hz : (0:ℝ) ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hs : 0 ≤ Real.sqrt (Real.log (X:ℝ)) := by positivity
  have he := Real.sq_sqrt hz
  have ha : 2*A/b ≤ Real.sqrt (Real.log (X:ℝ)) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hs (n:=2) (by decide)
    linarith
  have ha' := (div_le_iff₀ hb).mp ha
  have hA' := mul_le_mul_of_nonneg_right ha' hs
  have hb' := (div_le_iff₀ hb).mp h₂
  have hA'' : 2*A*Real.sqrt (Real.log (X:ℝ)) ≤ Real.log (X:ℝ)*b := by
    exact hA'.trans_eq (by
      calc
        _ = (Real.sqrt (Real.log (X:ℝ)))^2*b := by ring
        _ = _ := by rw [he])
  have hmain : Real.log C+A*Real.sqrt (Real.log (X:ℝ)) ≤ Real.log (X:ℝ)*b := by
    linarith only [hA'',hb',le_abs_self (Real.log C)]
  rw [←Real.exp_log hC,←Real.exp_add,Real.rpow_def_of_pos hx]
  exact Real.exp_le_exp.mpr hmain

theorem bTermK (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 2 ≤ P →
      Real.exp (Real.sqrt (Real.log 32*Real.sqrt (Real.log (X:ℝ)))) ≤ (P:ℝ) →
      (Nat.log P X:ℝ) ≤ (P:ℝ)^β := by
  let c : ℝ := β^8*(Real.log 32)^4/(Nat.factorial 8:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hlog2 : 0 < Real.log 2 := by positivity
  have hlog32 : 0 < Real.log 32 := by positivity
  filter_upwards [bLogEventually (1/(c*Real.log 2)),eventually_ge_atTop (1:ℕ)] with X hZ hX
  intro P hP hFloor
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hp : (1:ℝ) < P := by exact_mod_cast (show 1<P by omega)
  have h₀ : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hP₂ : Real.log 2 ≤ Real.log (P:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hP)
  have hLog : (Nat.log P X:ℝ)*Real.log (P:ℝ) ≤ Real.log (X:ℝ) := by
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self P (show X ≠ 0 by omega))
  have hLog' : (Nat.log P X:ℝ) ≤ Real.log (X:ℝ)/Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    exact (mul_le_mul_of_nonneg_left hP₂ (by positivity)).trans hLog
  have hS : Real.log (X:ℝ)/Real.log 2 ≤ c*(Real.log (X:ℝ))^2 := by
    apply (div_le_iff₀ hlog2).mpr
    have hz := (div_le_iff₀ (show 0 < c*Real.log 2 by positivity)).mp hZ
    nlinarith only [mul_le_mul_of_nonneg_left hz h₀]
  apply hLog'.trans (hS.trans ?_)
  let w := Real.sqrt (Real.log 32*Real.sqrt (Real.log (X:ℝ)))
  have hw : w^2 = Real.log 32*Real.sqrt (Real.log (X:ℝ)) := Real.sq_sqrt (by positivity)
  have hs : (Real.sqrt (Real.log (X:ℝ)))^2 = Real.log (X:ℝ) := Real.sq_sqrt h₀
  have h₁ : (β*w)^8/(Nat.factorial 8:ℝ) ≤ Real.exp (β*w) :=
    Real.pow_div_factorial_le_exp (β*w) (by unfold w; positivity) 8
  have hEq : c*(Real.log (X:ℝ))^2 = (β*w)^8/(Nat.factorial 8:ℝ) := by
    unfold c
    rw [mul_pow,show w^8=(w^2)^4 by ring,hw,mul_pow,show (Real.sqrt (Real.log (X:ℝ)))^4 =
      ((Real.sqrt (Real.log (X:ℝ)))^2)^2 by ring,hs]
    ring
  calc
    _ = _ := hEq
    _ ≤ _ := h₁
    _ = (Real.exp w)^β := by rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp] <;> (congr 1 <;> ring)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hFloor hβ.le

theorem bCutoffUpper (X : ℕ) (hX : 2 ≤ X) (ε : ℝ) (he : ε ≤ 1/4) :
    (X:ℝ)^(1/2:ℝ) ≤ cutoff ε X := by
  have h : (0:ℝ) ≤ (X:ℝ) := by positivity
  have hx : (2:ℝ)≤X := by exact_mod_cast hX
  have hh : (1:ℝ) ≤ 2*(X:ℝ) := by linarith
  unfold cutoff
  apply (Real.rpow_le_rpow h (show (X:ℝ) ≤ 2*(X:ℝ) by linarith) (by norm_num : (0:ℝ)≤1/2)).trans
  exact Real.rpow_le_rpow_of_exponent_le hh (by linarith)

theorem bTinyBound (X : ℕ) (hX : 2 ≤ X) (ε : ℝ) (he : ε ≤ 1/4) (α : ℝ) (_hα : 0 ≤ α) (ha : α ≤ 1/2) :
    (⌊(X:ℝ)^α⌋₊:ℝ) ≤ cutoff ε X :=
  (Nat.floor_le (Real.rpow_nonneg (by positivity) _)).trans
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤X by omega)) ha).trans (bCutoffUpper X hX ε he))

theorem bTerminal (α γ : ℝ) (ha : 0 < α) (hγ : 0 < γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ᶠ X : ℕ in atTop, ∀ (j : ℕ) (ε L : ℝ) (he : ε ≤ 1/4) (hL : 1 ≤ L)
        (hQ : (bQ j:ℝ) ≤ Real.exp (Real.sqrt (Real.log (X:ℝ))))
        (hTail : Real.exp (Real.sqrt (Real.log 32*Real.sqrt (Real.log (X:ℝ)))) ≤ (bP j:ℝ))
        (u : ℕ → ℕ) (hu : freezeAnchor (bS j) u (bV ρ j))
        (hLo : ∀ q ∈ bS j, bP j ≤ u q)
        (hCard : (((bS j).image u).card:ℝ) ≤ 3*(bP j:ℝ)^(bD ρ j/32))
        (A : Set ℝ) (hA : MeasurableSet A) (hSub : A ⊆ band X L)
        (hBig : ∀ t ∈ A, ∃ p ∈ (bS j).image u,
          (p:ℝ)^(1-bA ρ j) < ‖plainSet (bBin (bS j) u p) t‖),
        (∫ t in A, ‖clipped ε X ⌊(X:ℝ)^α⌋₊ t‖^2) ≤ γ*(X:ℝ)^2 := by
  obtain ⟨c,β,hc,hβ,hWin⟩ := glueTerminalWindow α γ ha hγ
  let β' : ℝ := min β 1
  let ρ : ℝ := β'/2
  have hβ' : 0 < β' := lt_min hβ (by norm_num)
  have hβ'_1 : β' ≤ 1 := min_le_right _ _
  have hβ'_β : β' ≤ β := min_le_left _ _
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1/2 := by unfold ρ; linarith
  refine ⟨ρ,hρ,hρ',?_⟩
  filter_upwards [hWin,bTermK β' hβ',bSubpower 1 2 β' (by norm_num) (by norm_num) hβ',
    bSubpower 1 3 (c/2) (by norm_num) (by norm_num) (by positivity),
    bLogEventually ((2/β')^4/(Real.log 32)^2),eventually_ge_atTop (2:ℕ)]
    with X hWin hK hPow hCount hZ hX
  intro j ε L he hL hQ hTail u hu hLo hCard A hA hSub hBig
  let I := (bS j).image u
  let S p := bBin (bS j) u p
  let P p := bTop (bV ρ j) p
  let k p := Nat.log (P p) X
  have hv := bVBounds ρ hρ j
  have hPr p (hp : p ∈ I) : bP j ≤ p := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hLo q hq
  have hRange p (hp : p ∈ I) := bAnchorRange (bS j) (bP j) (bQ j) (bSSub j) u _ hu p hp
  have hP₂ p (hp : p ∈ I) : 2 ≤ P p := (bP2 j).trans ((hPr p hp).trans (bTopBounds _ hv.1.le hv.2 p).1)
  have hPowP p (hp : p ∈ I) : (P p:ℝ) ≤ (X:ℝ)^β := by
    have h₁ : (P p:ℝ) ≤ 2*(bQ j:ℝ) :=
      (bTopBounds _ hv.1.le hv.2 p).2.trans (by
        have h : (p:ℝ) ≤ (bQ j:ℝ) := by exact_mod_cast (hRange p hp).2.2.1
        linarith)
    exact h₁.trans ((mul_le_mul_of_nonneg_left hQ (by norm_num)).trans ((by simpa only [one_mul] using hPow :
      2*Real.exp (Real.sqrt (Real.log (X:ℝ))) ≤ (X:ℝ)^β').trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤X by omega)) hβ'_β)))
  have hCard' : (I.card:ℝ) ≤ (X:ℝ)^(c/2) := by
    have hD : bD ρ j/32 ≤ 1 := by
      unfold bD
      have hh : (8:ℝ) ≤ 4*((j:ℝ)+1)*(j+2) := by nlinarith [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
      have := div_le_div_of_nonneg_left hρ.le (by norm_num : (0:ℝ)<8) hh
      linarith
    have hR : (bP j:ℝ)^(bD ρ j/32) ≤ (bQ j:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (bPr j) hD).trans
        ((Real.rpow_one _).trans_le (Nat.cast_le.mpr (bPQ j)))
    exact hCard.trans ((mul_le_mul_of_nonneg_left (hR.trans hQ) (by norm_num)).trans (by simpa only [one_mul] using hCount))
  have hData : ∀ p ∈ I, (∀ q ∈ S p, q.Prime ∧ q ≤ P p) ∧ 0 < P p ∧ (P p:ℝ)^(k p) ≤ X ∧
      (X:ℝ) ≤ (P p:ℝ)^(k p+1) ∧ (k p:ℝ) ≤ (P p:ℝ)^β ∧ (P p:ℝ) ≤ (X:ℝ)^β := by
    intro p hp
    have hp₂ := hP₂ p hp
    have hl := Nat.pow_log_le_self (P p) (show X ≠ 0 by omega)
    have hu := (Nat.lt_pow_succ_log_self (show 1<P p by omega) X).le
    have hP : (1:ℝ) ≤ (P p:ℝ) := by exact_mod_cast (show 1≤P p by omega)
    have hPL := (hPr p hp).trans (bTopBounds _ hv.1.le hv.2 p).1
    refine ⟨fun q hq => ⟨(bSpr j q (mem_filter.mp hq).1).1,(hRange p hp).2.2.2 q hq |>.2⟩,
      by omega,by exact_mod_cast hl,by exact_mod_cast hu,?_,hPowP p hp⟩
    exact (hK (P p) hp₂ (hTail.trans (Nat.cast_le.mpr hPL))).trans (Real.rpow_le_rpow_of_exponent_le hP hβ'_β)
  have hlog : 0 < Real.log 32 := by positivity
  let z := Real.sqrt (Real.log 32*Real.sqrt (Real.log (X:ℝ)))
  have hZ₀ : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hW : (2/β') ≤ z := by
    have hzz : z^4 = (Real.log 32)^2*Real.log (X:ℝ) := by
      unfold z
      rw [show ∀ x:ℝ, x^4=(x^2)^2 by intro x; ring,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hZ₀]
    have h := (div_le_iff₀ (sq_pos_of_pos hlog)).mp hZ
    by_contra! hc
    have h₁ := pow_lt_pow_left₀ hc (show 0 ≤ z by unfold z; positivity) (n:=4) (by decide)
    nlinarith only [h,hzz,h₁]
  have hBig' : ∀ t ∈ A, ∃ p ∈ I, (P p:ℝ)^(1-β) ≤ ‖plainSet (S p) t‖ := by
    intro t ht
    obtain ⟨p,hp,hBigp⟩ := hBig t ht
    refine ⟨p,hp,le_trans ?_ hBigp.le⟩
    have hP : (1:ℝ) ≤ (P p:ℝ) := by exact_mod_cast (show 1≤P p from (by decide : 1≤2).trans (hP₂ p hp))
    apply (Real.rpow_le_rpow_of_exponent_le hP (by linarith : 1-β ≤ 1-β')).trans
    apply bLargeFromAnchor _ (bA ρ j) β' hv.1.le hv.2 hβ'.le hβ'_1 p (hRange p hp).1
    have ha' : β'/2 ≤ β'-bA ρ j := by have hh := (bA_bounds ρ hρ.le j).2; unfold ρ at hh; linarith
    have hp₁ : (1:ℝ) ≤ p := (bPr j).trans (Nat.cast_le.mpr (hPr p hp))
    apply le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hp₁ ha')
    have hW' : 1 ≤ z*(β'/2) := by
      have h := (div_le_iff₀ hβ').mp hW
      linarith
    have hp' : (Real.exp z) ≤ p := hTail.trans (Nat.cast_le.mpr (hPr p hp))
    calc
      _ ≤ Real.exp (z*(β'/2)) := by linarith [Real.add_one_le_exp (z*(β'/2))]
      _ = (Real.exp z)^(β'/2) := by rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp] <;> (congr 1 <;> ring)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hp' (by positivity)
  exact hWin ε he L hL A hA hSub I S P k hCard' hData (fun t ht _ => hBig' t ht)

end GP1201
end

noncomputable section
namespace GP1201
open Finset MeasureTheory Filter
open scoped BigOperators Topology Real

theorem bErrMVT (X : ℕ) (hX : 0 < X) (ε L : ℝ) (hL : 1 ≤ L)
    (J : Finset (Finset ℕ)) (j : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (u : ℕ → ℕ)
    (hJ : bS j ∈ J) (hD : ∀ S ∈ J, S ≠ bS j → Disjoint S (bS j))
    (hP : ∀ S ∈ J, ∀ q ∈ S, q.Prime)
    (hQC : (bQ j:ℝ) ≤ cutoff ε X) (hU : freezeAnchor (bS j) u (bV ρ j)) :
    (∫ t in band X L, ‖plainSet (freezeCommonSet X ε J) t-bApprox X ε J (bS j) u t‖^2) ≤
      (8*ramC/((bP j:ℝ)-1)+10*freezeErrC*bV ρ j)*(X:ℝ)^2+4*freezeErrC*X := by
  let T : ℝ := (X:ℝ)/L
  have hT : T ≤ 8*(X:ℝ) := by
    have hh : T ≤ (X:ℝ) := by
      unfold T
      rw [div_le_iff₀ (by linarith)]
      exact le_mul_of_one_le_right (by positivity) hL
    linarith [Nat.cast_nonneg (α:=ℝ) X]
  have hv := bVBounds ρ hρ j
  have hCut q (hq : q ∈ bS j) : bP j ≤ q ∧ (q:ℝ) ≤ cutoff ε X := by
    have hh := bSpr j q hq
    exact ⟨hh.2.1.le,(Nat.cast_le.mpr hh.2.2).trans hQC⟩
  have h := freezeCoreMVT X hX ε J (bS j) hJ hD hP (bP j) (bP2 j) hCut u T (bV ρ j) hv.1.le hv.2 hT hU
  have hcont : Continuous fun t => ‖plainSet (freezeCommonSet X ε J) t-bApprox X ε J (bS j) u t‖^2 := by
    apply Continuous.pow
    apply Continuous.norm
    apply Continuous.sub _ (bApproxCont X ε J (bS j) u)
    unfold plainSet unitPhase
    fun_prop
  have hM : (∫ t in band X L, ‖plainSet (freezeCommonSet X ε J) t-bApprox X ε J (bS j) u t‖^2) ≤
      ∫ t in Set.Icc (-T) T, ‖plainSet (freezeCommonSet X ε J) t-bApprox X ε J (bS j) u t‖^2 :=
    setIntegral_mono_set hcont.integrableOn_Icc (.of_forall fun _ => sq_nonneg _) (.of_forall (bBandBox' X L))
  exact hM.trans ((show (∫ t in Set.Icc (-T) T, ‖plainSet (freezeCommonSet X ε J) t-bApprox X ε J (bS j) u t‖^2) ≤ _
      from h).trans_eq (by ring))

theorem bStageLoss (X : ℕ) (hX : 0 < X) (ε L : ℝ) (he : ε ≤ 1/4) (hL : 1 ≤ L)
    (j₀ J : ℕ) (h0 : 0 < j₀) (hMean : ∀ i ≥ j₀, ((i:ℝ)^2)/20 ≤ nMean (bS i))
    (hQ : ∀ i < J, bQ (j₀+i) ≤ X) :
    (∫ t in band X L, ‖plainSet (exceptionalPrime ε X \ freezeCommonSet X ε
      ((range J).image (fun i => bS (j₀+i)))) t‖^2) ≤
      (120*ramC)*(2/(j₀:ℝ))*(X:ℝ)^2 := by
  classical
  let T := (range J).image (fun i => bS (j₀+i))
  have hPr S (hS : S ∈ T) q (hq : q ∈ S) : q.Prime := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    exact (bSpr _ q hq).1
  have hM (i : ℕ) : 0 < nMean (bS (j₀+i)) := by
    have hz : (0:ℝ) < ((j₀+i:ℕ):ℝ) := by exact_mod_cast (show 0<j₀+i by omega)
    exact lt_of_lt_of_le (by positivity) (hMean (j₀+i) (by omega))
  have hMeanPos S (hS : S ∈ T) : 0 < nMean S := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    exact hM i
  have hinj : Set.InjOn (fun i => bS (j₀+i)) (range J) := by
    intro i hi k hk hEq
    by_contra hn
    have hd := glueScalePairwise 1 1 (by decide : (1:ℕ)≤1) (show j₀+i ≠ j₀+k by omega)
    change Disjoint (bS (j₀+i)) (bS (j₀+k)) at hd
    change bS (j₀+i) = bS (j₀+k) at hEq
    rw [←hEq,disjoint_self] at hd
    have hh : bS (j₀+i) = ∅ := by simpa using hd
    have hz := hM i
    rw [hh] at hz
    simp [nMean] at hz
  have hCard (i : ℕ) (hi : i < J) : ((bS (j₀+i)).card:ℝ) ≤ X := by
    have hS : bS (j₀+i) ⊆ Ioc 0 X := by
      intro q hq
      have hh := bSpr (j₀+i) q hq
      exact mem_Ioc.mpr ⟨hh.1.pos,hh.2.2.trans (hQ i hi)⟩
    have h := card_le_card hS
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    exact_mod_cast h
  have hSum :
      (∑ S ∈ T, (4*(X:ℝ)+2*S.card)/nMean S) ≤ 120*(X:ℝ)*(2/(j₀:ℝ)) := by
    unfold T
    rw [sum_image hinj]
    calc
      _ ≤ ∑ i ∈ range J, 120*(X:ℝ)*(1/((j₀+i:ℕ):ℝ)^2) := by
        apply sum_le_sum
        intro i hi
        have h₁ := hCard i (mem_range.mp hi)
        have h₂ := hMean (j₀+i) (by omega)
        have hz : (0:ℝ) < ((j₀+i:ℕ):ℝ) := by exact_mod_cast (show 0<j₀+i by omega)
        have hX' : (0:ℝ) < X := by exact_mod_cast hX
        calc
          _ ≤ 6*(X:ℝ)/nMean (bS (j₀+i)) := div_le_div_of_nonneg_right (by linarith) (hM i).le
          _ ≤ 6*(X:ℝ)/((((j₀+i:ℕ):ℝ)^2)/20) := div_le_div_of_nonneg_left (by positivity) (by positivity) h₂
          _ = _ := by ring
      _ = 120*(X:ℝ)*(∑ i ∈ range J, 1/((j₀+i:ℕ):ℝ)^2) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (bTail j₀ J h0) (by positivity)
  have hh := bWinLoss X hX ε he L hL T hPr hMeanPos
  exact hh.trans ((mul_le_mul_of_nonneg_left hSum (by unfold ramC; positivity)).trans_eq (by ring))

theorem bTailShift (j₀ J : ℕ) (h0 : 0 < j₀) :
    (∑ i ∈ range J, (1:ℝ)/(((j₀+i:ℕ):ℝ)+1)^2) ≤ 2/(j₀:ℝ) := by
  apply le_trans ?_ (bTail j₀ J h0)
  apply sum_le_sum
  intro i _
  have hz : (0:ℝ) < ((j₀+i:ℕ):ℝ) := by exact_mod_cast (show 0<j₀+i by omega)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem bTailConstant (j₀ J : ℕ) (h0 : 0 < j₀) (C : ℝ) (hC : 0 ≤ C) :
    (∑ i ∈ range J, C*(1/(((j₀+i:ℕ):ℝ)+1)^2)) ≤ C*(2/(j₀:ℝ)) := by
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (bTailShift j₀ J h0) hC

end GP1201
end

noncomputable section
namespace GP1201
open Finset MeasureTheory Filter
open scoped BigOperators Topology Real

set_option maxHeartbeats 2500000 in
theorem bBilinear : BilinearInput := by
  classical
  intro ε he he' δ hδ
  let η : ℝ := δ/100
  have hη : 0 < η := by unfold η; positivity
  have hram : 0 < ramC := by unfold ramC; positivity
  have hfreeze : 0 < freezeErrC := by unfold freezeErrC; positivity
  have hmoment : 0 < primeMomentC := by unfold primeMomentC; positivity
  have hthin : 0 < thinC := by unfold thinC chebC; positivity
  let α : ℝ := min (1/4) (η/thinC)
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  have hα' : α ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hαη : thinC*α ≤ η := by
    have hh : α ≤ η/thinC := min_le_right _ _
    rw [mul_comm]
    exact (le_div_iff₀ hthin).mp hh
  obtain ⟨ρ,hρ,hρ',hTerminal⟩ := bTerminal α η hα hη
  let C₁ := 8*ramC+10*freezeErrC
  let C₂ := 432*primeMomentC
  let C₃ := 120*ramC
  let C := 1+C₁+C₂+C₃
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hC₃ : 0 ≤ C₃ := by unfold C₃; positivity
  have hC : 0 < C := by unfold C; positivity
  have hSchedule : ∀ᶠ j : ℕ in atTop,
      (∃ u : ℕ → ℕ, freezeAnchor (bS j) u (bV ρ j) ∧ (∀ q ∈ bS j, bP j ≤ u q) ∧
        ((bS j).image u).card ≤ 3*(bP j:ℝ)^(bD ρ j/32)) ∧
      (bV ρ j ≤ 1/((j:ℝ)+1)^2 ∧ 1/((bP j:ℝ)-1) ≤ 1/((j:ℝ)+1)^2 ∧
        (bP j:ℝ)^(-(45*bD ρ j/32)) ≤ 1/((j:ℝ)+1)^2) ∧
      ((j:ℝ)^2)/20 ≤ nMean (bS j) := by
    filter_upwards [bChoose ρ hρ,bEdgeDecay ρ hρ 1 (by norm_num),glueScaleMean 1 1 (by decide)] with j h₁ h₂ h₃
    exact ⟨h₁,by simpa only [one_mul] using h₂,by simpa only [one_mul,Nat.cast_pow] using h₃⟩
  have hStart := hSchedule.and ((bAdjMain ρ hρ hρ').and
    ((bFirstRate ρ hρ (1/η) (by positivity)).and (eventually_ge_atTop (max 1 ⌈2*C/η⌉₊))))
  obtain ⟨j₀,hj⟩ := eventually_atTop.1 hStart
  have hj₀ : 0 < j₀ := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (hj j₀ le_rfl).2.2.2)
  have hsmall : C*(2/(j₀:ℝ)) ≤ η := by
    have hjr : (0:ℝ) < j₀ := by exact_mod_cast hj₀
    have hceil : 2*C/η ≤ (j₀:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast
      (le_trans (le_max_right _ _) (hj j₀ le_rfl).2.2.2))
    have hh := (div_le_iff₀ hη).mp hceil
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hjr).mpr (by linarith)
  have hsmall₁ : C₁*(2/(j₀:ℝ)) ≤ η :=
    (mul_le_mul_of_nonneg_right (by unfold C; linarith : C₁≤C) (by positivity)).trans hsmall
  have hsmall₂ : C₂*(2/(j₀:ℝ)) ≤ η :=
    (mul_le_mul_of_nonneg_right (by unfold C; linarith : C₂≤C) (by positivity)).trans hsmall
  have hsmall₃ : C₃*(2/(j₀:ℝ)) ≤ η :=
    (mul_le_mul_of_nonneg_right (by unfold C; linarith : C₃≤C) (by positivity)).trans hsmall
  have hSchedule' (i : ℕ) :
      ∃ u : ℕ → ℕ, freezeAnchor (bS (j₀+i)) u (bV ρ (j₀+i)) ∧
        (∀ q ∈ bS (j₀+i), bP (j₀+i) ≤ u q) ∧
        ((bS (j₀+i)).image u).card ≤ 3*(bP (j₀+i):ℝ)^(bD ρ (j₀+i)/32) :=
    (hj (j₀+i) (by omega)).1.1
  choose u hu hLow hN using hSchedule'
  let L : ℝ := bQ j₀
  have hL : 2 ≤ L := by unfold L; exact_mod_cast bQ2 j₀
  refine ⟨L,hL,?_⟩
  filter_upwards [glueScalePick 1 1 (by decide) (by decide) j₀,hTerminal,
    tinyMVT α hα hα',bSubpower 1 1 (1/2) (by norm_num) (by norm_num) (by norm_num),
    bSubpower 1 (4*freezeErrC/η) 1 (by norm_num) (by positivity) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with X hPick hTerminalX hTinyX hCut hEdge hX
  obtain ⟨j,hj₁,hQmax,hPmin⟩ := hPick
  let J := j+1-j₀
  have hJ : 0 < J := by unfold J; omega
  have hs : j₀+(J-1)=j := by unfold J; omega
  let T := (range J).image (fun i => bS (j₀+i))
  let I (i : ℕ) := (bS (j₀+i)).image (u i)
  let Q (i p : ℕ) := plainSet (bBin (bS (j₀+i)) (u i) p)
  let a (i : ℕ) := bA ρ (j₀+i)
  let M := ⌊(X:ℝ)^α⌋₊
  let g (i : ℕ) := bApprox X ε T (bS (j₀+i)) (u i)
  let B := band X L
  let Err (i : ℕ) : ℝ := C₁*(1/(((j₀+i:ℕ):ℝ)+1)^2)*(X:ℝ)^2+4*freezeErrC*X
  let Main (i : ℕ) : ℝ := if i=0 then η*(X:ℝ)^2 else C₂*(1/(((j₀+(i-1):ℕ):ℝ)+1)^2)*(X:ℝ)^2
  have hX₀ : 0 < X := by omega
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have hBQ (i : ℕ) (hi : i < J) : (bQ (j₀+i):ℝ) ≤ Real.exp (Real.sqrt (Real.log (X:ℝ))) :=
    (Nat.cast_le.mpr (glueScaleQMono 1 1 (show j₀+i≤j by unfold J at hi; omega))).trans hQmax
  have hQcut (i : ℕ) (hi : i < J) : (bQ (j₀+i):ℝ) ≤ cutoff ε X :=
    (hBQ i hi).trans ((by simpa only [one_mul] using hCut : Real.exp (Real.sqrt (Real.log (X:ℝ))) ≤ (X:ℝ)^(1/2:ℝ)).trans
      (bCutoffUpper X hX ε he'))
  have hQX (i : ℕ) (hi : i < J) : bQ (j₀+i) ≤ X := by
    have hh : (X:ℝ)^(1/2:ℝ) ≤ X := (Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)).trans_eq (Real.rpow_one _)
    exact_mod_cast (hBQ i hi).trans ((by simpa only [one_mul] using hCut :
      Real.exp (Real.sqrt (Real.log (X:ℝ))) ≤ (X:ℝ)^(1/2:ℝ)).trans hh)
  have hJQ : (J:ℝ) ≤ (bQ j:ℝ) := by
    exact_mod_cast (show J ≤ bQ j from (show J≤j by unfold J; omega).trans (glueScaleQGrowth 1 1 j (by decide)))
  have hEdge' : 4*freezeErrC*(J:ℝ) ≤ η*X := by
    have h := (mul_le_mul_of_nonneg_left (hJQ.trans hQmax) (show 0 ≤ 4*freezeErrC/η by positivity)).trans
      (by simpa only [one_mul,Real.rpow_one] using hEdge : (4*freezeErrC/η)*
        Real.exp (Real.sqrt (Real.log (X:ℝ))) ≤ (X:ℝ))
    have h' : (4*freezeErrC*(J:ℝ))/η ≤ (X:ℝ) := by
      calc
        _ = (4*freezeErrC/η)*(J:ℝ) := by ring
        _ ≤ _ := h
    linarith only [(div_le_iff₀ hη).mp h']
  have hPr S (hS : S ∈ T) q (hq : q ∈ S) : q.Prime := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    exact (bSpr (j₀+i) q hq).1
  have hCont i p (_hp : p ∈ I i) : Continuous (Q i p) := bBinCont _ _ _
  have hSubFirst i : glueFirst I Q a B i ⊆ B := fun _ h => h.1.1
  have hSubLast : glueLast I Q a B J ⊆ B := fun _ h => h.1
  have hMeasFirst i := glueFirstMeas I Q a B i (bBandMeas X L) hCont
  have hMeasLast := glueLastMeas I Q a B J (bBandMeas X L) hCont
  have hErr (i : ℕ) (hi : i < J) :
      (∫ t in B, ‖plainSet (freezeCommonSet X ε T) t-g i t‖^2) ≤ Err i := by
    have hS : bS (j₀+i) ∈ T := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    have hDS : ∀ S ∈ T, S ≠ bS (j₀+i) → Disjoint S (bS (j₀+i)) := by
      intro S hS hs
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hS
      exact glueScalePairwise 1 1 (by decide) (fun h => hs (congrArg bS h))
    have hh := bErrMVT X hX₀ ε L (by linarith) T (j₀+i) ρ hρ (u i) hS hDS hPr (hQcut i hi) (hu i)
    obtain ⟨hV,hI,hM⟩ := (hj (j₀+i) (by omega)).1.2.1
    have hR₁ : 8*ramC/((bP (j₀+i):ℝ)-1) ≤ (8*ramC)*(1/(((j₀+i:ℕ):ℝ)+1)^2) := by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hI (show 0≤8*ramC by positivity)
    have hR : 8*ramC/((bP (j₀+i):ℝ)-1)+10*freezeErrC*bV ρ (j₀+i) ≤
        C₁*(1/(((j₀+i:ℕ):ℝ)+1)^2) :=
      (_root_.add_le_add hR₁ (mul_le_mul_of_nonneg_left hV (by positivity))).trans_eq (by unfold C₁; ring)
    exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right hR (sq_nonneg (X:ℝ))) _)
  have hMain (i : ℕ) (hi : i < J) :
      (∫ t in glueFirst I Q a B i, ‖g i t‖^2) ≤ Main i := by
    cases i with
    | zero =>
      have hh := bFirstMain X hX₀ ε L j₀ le_rfl T ρ hρ (u 0)
        (by simpa only [Nat.add_zero] using hLow 0)
        (by simpa only [Nat.add_zero] using hu 0) (by simpa only [Nat.add_zero] using hN 0)
        (glueFirst I Q a B 0) (hMeasFirst 0) (hSubFirst 0)
        (fun t ht p hp => ht.1.2 p (by simpa only [I,Nat.add_zero] using hp))
      have hR := (hj j₀ le_rfl).2.2.1
      have hR' : 144*primeMomentC*(bP j₀:ℝ)^(-2*bA ρ j₀+bD ρ j₀/16) ≤ η :=
        hR.trans_eq (one_div_one_div η)
      simpa only [g,Main,Nat.add_zero,if_pos rfl] using hh.trans (mul_le_mul_of_nonneg_right hR' (sq_nonneg _))
    | succ i =>
      have hBase := (hj (j₀+i) (by omega)).2.1
      have hR := hBase X ε L T hX₀ (by simpa only [Nat.add_assoc,Nat.succ_eq_add_one] using hQX (i+1) hi)
        (by linarith) (u i) (u (i+1)) (hu i) (by simpa only [Nat.add_assoc] using hu (i+1))
        (hLow i) (by simpa only [Nat.add_assoc] using hLow (i+1)) (hN i)
        (by simpa only [Nat.add_assoc] using hN (i+1)) (glueFirst I Q a B (i+1))
        (hMeasFirst (i+1)) (hSubFirst (i+1))
        (fun t ht p hp => ht.1.2 p (by simpa only [I,Nat.add_assoc] using hp))
        (fun t ht => gluePrevious I Q a B i t ht)
      have hd := (hj (j₀+i) (by omega)).1.2.1.2.2
      have hm : (bP (j₀+i+1):ℝ)^(-(45*bD ρ (j₀+i)/32)) ≤ 1/(((j₀+i:ℕ):ℝ)+1)^2 :=
        (Real.rpow_le_rpow_of_nonpos (bPrPos _) (Nat.cast_le.mpr (glueScalePMono 1 (show j₀+i≤j₀+i+1 by omega)))
          (by linarith [bD_pos ρ hρ (j₀+i)])).trans hd
      have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC₂) (sq_nonneg (X:ℝ))
      simpa only [Main,g,C₂,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.succ_eq_add_one,Nat.add_assoc] using hR.trans hbound
  have hLast : (∫ t in glueLast I Q a B J, ‖clipped ε X M t‖^2) ≤ η*(X:ℝ)^2 := by
    have hPrev t (ht : t ∈ glueLast I Q a B J) :
        ∃ p ∈ I (J-1), (p:ℝ)^(1-a (J-1)) < ‖Q (J-1) p t‖ := by
      have hh := ht.2 (J-1) (by omega)
      change ¬∀ p ∈ I (J-1), ‖Q (J-1) p t‖ ≤ (p:ℝ)^(1-a (J-1)) at hh
      by_contra hn
      apply hh
      intro p hp
      exact le_of_not_gt (fun h => hn ⟨p,hp,h⟩)
    apply hTerminalX j ε L he' (by linarith) hQmax hPmin (u (J-1))
      (by simpa only [hs] using hu (J-1)) (by simpa only [hs] using hLow (J-1))
      (by simpa only [hs] using hN (J-1)) _ hMeasLast hSubLast
    intro t ht
    simpa only [I,Q,a,hs] using hPrev t ht
  have hLoss : (∫ t in B, ‖plainSet (exceptionalPrime ε X \ freezeCommonSet X ε T) t‖^2) ≤ η*(X:ℝ)^2 :=
    (bStageLoss X hX₀ ε L he' (by linarith) j₀ J hj₀ (fun i hi => (hj i hi).1.2.2) hQX).trans
      (mul_le_mul_of_nonneg_right hsmall₃ (sq_nonneg _))
  have hTiny : (∫ t in B, ‖plainSet (exceptionalPrime ε X ∩ tiny X M) t‖^2) ≤ η*(X:ℝ)^2 :=
    (hTinyX _ Finset.inter_subset_right L hL).trans (mul_le_mul_of_nonneg_right hαη (sq_nonneg _))
  have hErrSum : (∑ i ∈ range J, Err i) ≤ 2*η*(X:ℝ)^2 := by
    unfold Err
    rw [sum_add_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul]
    have h := (bTailConstant j₀ J hj₀ C₁ hC₁).trans hsmall₁
    have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg (X:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right hEdge' (Nat.cast_nonneg (α:=ℝ) X)
    nlinarith only [h₁,h₂]
  have hAux (n : ℕ) :
      (∑ i ∈ range (n+1), Main i) =
        η*(X:ℝ)^2+∑ i ∈ range n, C₂*(1/(((j₀+i:ℕ):ℝ)+1)^2)*(X:ℝ)^2 := by
    induction n with
    | zero => simp [Main]
    | succ n ih =>
      rw [sum_range_succ,ih,sum_range_succ]
      simp only [Main,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
      ring
  have hMainSum : (∑ i ∈ range J, Main i) ≤ 2*η*(X:ℝ)^2 := by
    obtain ⟨n,hn⟩ : ∃ n : ℕ, J=n+1 := ⟨J-1,by omega⟩
    rw [hn,hAux,←sum_mul]
    have h := (bTailConstant j₀ n hj₀ C₂ hC₂).trans hsmall₂
    have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg (X:ℝ))
    linarith
  have H := glueBandAssembly X hX ε he' L (by linarith) M (bTinyBound X hX ε he' α hα.le hα')
    T I Q a J hCont g (fun i _ => bApproxCont _ _ _ _ _) Err Main
      (η*(X:ℝ)^2) (η*(X:ℝ)^2) (η*(X:ℝ)^2) hErr hMain hLoss hTiny hLast
  have hn : (0:ℝ) ≤ (X:ℝ)^2 := sq_nonneg _
  have hη' : 0 ≤ η*(X:ℝ)^2 := by positivity
  unfold η at hErrSum hMainSum H hη'
  nlinarith only [H,hErrSum,hMainSum,hη']


end GP1201
end

open scoped Classical in
theorem Erdos1201.full :
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      Filter.atTop.liminf (fun x : ℕ ↦
        (((Nat.count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal) :=
  GP1201.erdos_1201_of_bilinear GP1201.bBilinear

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R1.H2 := fun ε hε _ => Erdos1201.full ε hε
