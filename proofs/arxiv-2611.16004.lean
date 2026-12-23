import OMAStatements.S_arxiv_2611_16004

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

lemma compare_on {a b : ℝ} {G : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt G d x ∧ 0 ≤ d) : G a ≤ G b := by
  have hd (x) (hx : x ∈ Icc a b) : DifferentiableAt ℝ G x :=
    (h x hx).choose_spec.1.differentiableAt
  have hm : MonotoneOn G (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd', hpos⟩ := h x (interior_subset hx)
      rwa [hd'.deriv]
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

def testValue (A I F : ℝ → ℝ) (d h σ t x : ℝ) : ℝ :=
  let b := 1 + σ * (x - t)
  b ^ 2 * I x - σ * b ^ 3 * F x / 3 - d * A x + h * x

def WindowHyp (A I F : ℝ → ℝ) (t d h : ℝ) : Prop :=
  ∀ x ∈ Icc (t - 1) (t + 1), ∃ a i f,
    HasDerivAt A a x ∧ HasDerivAt I i x ∧ HasDerivAt F f x ∧
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
        2 * b * |I x| + b ^ 2 * F x + b ^ 3 * |f| / 3 ≤ b ^ 2 * i - d * a + h

lemma test_increases {A I F : ℝ → ℝ} {t d h σ x : ℝ}
    (hyp : WindowHyp A I F t d h) (hs : σ = 1 ∨ σ = -1)
    (hx : x ∈ Icc (t - 1) (t + 1)) (hb : 1 + σ * (x - t) ≤ 1) :
    ∃ z, HasDerivAt (testValue A I F d h σ t) z x ∧ 0 ≤ z := by
  obtain ⟨a, i, f, ha, hi, hf, hle⟩ := hyp x hx
  let B := fun u : ℝ => 1 + σ * (u - t)
  have hB : HasDerivAt B σ x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const t).const_mul σ).const_add 1
  have hb0 : 0 ≤ B x := by
    unfold B
    rcases hs with rfl | rfl <;> linarith only [hx.1, hx.2]
  have h1 := hle (B x) hb0 hb
  have h2 : -(2 * B x * σ * I x) ≤ 2 * B x * |I x| := by
    have hsig : -σ * I x ≤ |I x| := by
      rcases hs with rfl | rfl
      · simpa using neg_le_abs (I x)
      · simpa using le_abs_self (I x)
    linarith only [mul_le_mul_of_nonneg_left hsig hb0]
  have h3 : σ * B x ^ 3 * f ≤ B x ^ 3 * |f| := by
    have hsig : σ * f ≤ |f| := by
      rcases hs with rfl | rfl
      · simpa using le_abs_self (f)
      · simpa using neg_le_abs f
    linarith only [mul_le_mul_of_nonneg_left hsig (pow_nonneg hb0 3)]
  have hd := (((((hB.pow 2).mul hi).sub
    ((((hB.pow 3).const_mul σ).mul hf).div_const 3)).sub (ha.const_mul d)).add
    ((hasDerivAt_id' x).const_mul h))
  refine ⟨_, hd, ?_⟩
  have heq : σ * σ = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linarith only [h1, h2, h3, congrArg (fun v => v * B x ^ 2 * F x) heq]

theorem window_bound {A I F : ℝ → ℝ} {t d h : ℝ}
    (hyp : WindowHyp A I F t d h) :
    2 * F t ≤ 6 * h + 3 * d * (A (t - 1) - A (t + 1)) := by
  have h₁ : testValue A I F d h 1 t (t - 1) ≤ testValue A I F d h 1 t t := by
    apply compare_on (by linarith)
    intro x hx
    exact test_increases hyp (.inl rfl) ⟨hx.1, by linarith [hx.2]⟩ (by linarith [hx.2])
  have h₂ : testValue A I F d h (-1) t t ≤ testValue A I F d h (-1) t (t + 1) := by
    apply compare_on (by linarith)
    intro x hx
    exact test_increases hyp (.inr rfl) ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1])
  unfold testValue at h₁ h₂
  linarith only [h₁, h₂]

end HamzaZaag

end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

structure Params where
  p : ℝ
  a : ℝ
  hp : 1 < p
  ha : a < 0

def ell (u : ℝ) := Real.log (u ^ 2 + 2)

lemma ell_lo (u : ℝ) : Real.log 2 ≤ ell u :=
  Real.log_le_log (by norm_num) (by nlinarith [sq_nonneg u])
lemma ell_pos (u : ℝ) : 0 < ell u := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le (ell_lo u)
lemma ell_deriv (u : ℝ) : HasDerivAt ell (2 * u / (u ^ 2 + 2)) u := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2 + 2) (2*u) u := by
    simpa using (((hasDerivAt_id' u).pow 2).add_const 2)
  exact h.log (by dsimp; positivity)

namespace Params
variable (r : Params)

def al := 2 / (r.p - 1)
def be := -r.a / (r.p - 1)
def mu (s : ℝ) := r.al + r.be / s
def phi := similarityScale r.p r.a
def fn := nonlinearity r.p r.a
def F (u : ℝ) := ∫ v in (0:ℝ)..u, r.fn v
def G (u : ℝ) := |u| ^ (r.p + 1) * ell u ^ r.a
def V (u : ℝ) := |u| ^ (r.p - 1) * ell u ^ r.a
def coeff (s : ℝ) := Real.exp (-s) ^ 2 / r.phi s ^ 2
def P (s w : ℝ) := r.coeff s * r.F (r.phi s * w)
def N (s w : ℝ) := r.coeff s * r.G (r.phi s * w)
def f (s w : ℝ) := Real.exp (-s) ^ 2 / r.phi s * r.fn (r.phi s * w)
def error (s w : ℝ) :=
  (2 + 2 * r.mu s) * r.P s w - r.mu s * r.N s w

lemma ap : 0 < r.al := div_pos (by norm_num) (sub_pos.mpr r.hp)
lemma bp : 0 < r.be := div_pos (neg_pos.mpr r.ha) (sub_pos.mpr r.hp)
lemma mu_pos {s : ℝ} (hs : 0 < s) : 0 < r.mu s :=
  add_pos r.ap (div_pos r.bp hs)

lemma phi_eq (s : ℝ) : r.phi s = Real.exp (r.al * s) * s ^ r.be := by
  unfold phi similarityScale al be
  rw [show 2 * s / (r.p - 1) = 2 / (r.p - 1) * s by ring]

lemma phi_pos {s : ℝ} (hs : 0 < s) : 0 < r.phi s := by
  rw [phi_eq]
  positivity

lemma coeff_pos {s : ℝ} (hs : 0 < s) : 0 < r.coeff s :=
  div_pos (sq_pos_of_pos (Real.exp_pos _)) (sq_pos_of_pos (r.phi_pos hs))

lemma fn_cont : Continuous r.fn := by
  have h₁ : Continuous (fun u : ℝ => |u| ^ (r.p - 1)) :=
    continuous_id.abs.rpow_const (fun _ => .inr (sub_nonneg.mpr r.hp.le))
  have h₂ : Continuous ell := continuous_iff_continuousAt.mpr (fun u => (ell_deriv u).continuousAt)
  exact (h₁.mul continuous_id).mul (h₂.rpow_const (fun u => .inl (ell_pos u).ne'))

lemma F_deriv (u : ℝ) : HasDerivAt r.F (r.fn u) u :=
  intervalIntegral.integral_hasDerivAt_right (r.fn_cont.intervalIntegrable _ _)
    (r.fn_cont.stronglyMeasurableAtFilter _ _) r.fn_cont.continuousAt

lemma F_cont : Continuous r.F :=
  continuous_iff_continuousAt.mpr (fun u => (r.F_deriv u).continuousAt)

lemma F_zero : r.F 0 = 0 := by simp [F]
lemma G_zero : r.G 0 = 0 := by
  have hp : r.p + 1 ≠ 0 := by linarith [r.hp]
  simp [G, Real.zero_rpow hp]
lemma fn_neg (u : ℝ) : r.fn (-u) = -r.fn u := by simp [fn, nonlinearity]
lemma F_neg (u : ℝ) : r.F (-u) = r.F u := by
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := u) r.fn
  simp only [r.fn_neg, intervalIntegral.integral_neg, neg_zero] at he
  rw [intervalIntegral.integral_symm 0 (-u)] at he
  unfold F
  exact (neg_injective he).symm

lemma V_pos (u : ℝ) : 0 ≤ r.V u := mul_nonneg
  (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (ell_pos u) _).le

lemma fn_eq (u : ℝ) : r.fn u = r.V u * u := by
  unfold fn V nonlinearity ell
  ring

lemma G_eq (u : ℝ) : r.G u = r.fn u * u := by
  rw [fn_eq]
  unfold G V
  rw [show r.p + 1 = (r.p - 1) + 2 by ring, Real.rpow_add_of_nonneg
    (abs_nonneg u) (sub_nonneg.mpr r.hp.le) (by norm_num), Real.rpow_two, sq_abs]
  ring

lemma G_nonneg (u : ℝ) : 0 ≤ r.G u := by
  rw [G_eq, fn_eq, mul_assoc, ← sq]
  exact mul_nonneg (r.V_pos u) (sq_nonneg _)

lemma abs_pow (u : ℝ) {q : ℝ} (_hq : 0 ≤ q) :
    |u| ^ q = (u ^ 2) ^ (q / 2) := by
  rw [← sq_abs u, ← Real.rpow_natCast_mul (abs_nonneg u)]
  norm_num
  rw [show (2 : ℝ) * (q / 2) = q by ring]

lemma G_deriv (u : ℝ) : HasDerivAt r.G
    ((r.p + 1 + 2 * r.a * (u ^ 2 / (u ^ 2 + 2)) / ell u) * r.fn u) u := by
  have hu : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    convert (hasDerivAt_id' u).pow 2 using 1 <;> first | rfl | norm_num
  have hv := hu.rpow_const (p := (r.p + 1) / 2) (.inr (by linarith [r.hp]))
  have hw := (ell_deriv u).rpow_const (p := r.a) (.inl (ell_pos u).ne')
  have hv' : (fun x : ℝ => (x ^ 2) ^ ((r.p + 1) / 2)) = fun x : ℝ => |x| ^ (r.p + 1) :=
    funext fun x => (abs_pow x (by linarith [r.hp] : 0 ≤ r.p + 1)).symm
  rw [hv'] at hv
  rw [show (r.p + 1) / 2 - 1 = (r.p - 1) / 2 by ring,
    ← abs_pow u (sub_nonneg.mpr r.hp.le)] at hv
  convert hv.mul hw using 1 <;> try rfl
  · rw [Real.rpow_sub_one (ell_pos u).ne']
    rw [show |u| ^ (r.p + 1) = |u| ^ (r.p - 1) * u ^ 2 by
      rw [show r.p + 1 = r.p - 1 + 2 by ring, Real.rpow_add_of_nonneg (abs_nonneg u)
        (sub_nonneg.mpr r.hp.le) (by norm_num), Real.rpow_two, sq_abs]]
    rw [fn_eq]
    unfold V
    have h₁ := ell_pos u
    have h₂ : 0 < u ^ 2 + 2 := by positivity
    field_simp
    <;> ring

lemma primitive_bound (u : ℝ) : r.G u ≤ (r.p + 1) * r.F u := by
  have h : ∀ y : ℝ, 0 ≤ y → r.G y ≤ (r.p + 1) * r.F y := by
    intro y hy
    have ht : (r.p + 1) * r.F 0 - r.G 0 ≤ (r.p + 1) * r.F y - r.G y := by
      apply compare_on (G := fun x => (r.p + 1) * r.F x - r.G x) hy
      intro x hx
      refine ⟨_, ((r.F_deriv x).const_mul _).sub (r.G_deriv x), ?_⟩
      have hfn : 0 ≤ r.fn x := by rw [fn_eq]; exact mul_nonneg (r.V_pos x) hx.1
      have ha := mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (show 2 * r.a ≤ 0 by linarith [r.ha])
            (show 0 ≤ x ^ 2 / (x ^ 2 + 2) by positivity)) (ell_pos x).le) hfn
      linarith only [ha]
    rw [F_zero, G_zero] at ht
    linarith
  rcases le_total 0 u with hu | hu
  · exact h u hu
  · have hn := h (-u) (neg_nonneg.mpr hu)
    rwa [r.F_neg, show r.G (-u) = r.G u by simp [G, ell]] at hn

lemma F_nonneg (u : ℝ) : 0 ≤ r.F u := by
  exact nonneg_of_mul_nonneg_right ((r.G_nonneg u).trans (r.primitive_bound u))
    (show 0 < r.p + 1 by linarith [r.hp])

end Params
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Params

variable (r : Params)

def delta (s u : ℝ) := 2 * s - r.a - ell u / r.al
def rem (s u : ℝ) := 2 - (r.p - 1) * r.mu s -
  2 * r.mu s * r.a * (u ^ 2 / (u ^ 2 + 2)) / ell u
def forceConst := (Real.log 2) ^ r.a * Real.exp (-r.a)
def potentialConst := -r.a * (1 + 2 * (r.al / Real.log 2)) * r.forceConst

lemma lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma forceConst_pos : 0 < r.forceConst :=
  mul_pos (Real.rpow_pos_of_pos lp _) (Real.exp_pos _)
lemma potentialConst_pos : 0 < r.potentialConst := by
  exact mul_pos (mul_pos (neg_pos.mpr r.ha)
    (add_pos zero_lt_one (mul_pos (by norm_num) (div_pos r.ap lp)))) r.forceConst_pos

lemma mu_eq {s : ℝ} (hs : 0 < s) :
    (r.p - 1) * r.mu s = 2 - r.a / s := by
  unfold mu al be
  have hp := sub_pos.mpr r.hp
  field_simp
  <;> ring

lemma delta_eq {s : ℝ} (hs : 0 < s) (u : ℝ) :
    r.al * r.delta s u = 2 * r.mu s * s - ell u := by
  have hh := r.mu_eq hs
  have hp := sub_pos.mpr r.hp
  unfold delta al
  field_simp at hh ⊢
  <;> linarith only [hh]

lemma exp_V (s u : ℝ) :
    Real.exp (-s) ^ 2 * r.V u * Real.exp (r.delta s u) ≤ r.forceConst := by
  have h₁ : |u| ^ (r.p - 1) ≤ Real.exp (ell u / r.al) := by
    rw [abs_pow u (sub_nonneg.mpr r.hp.le)]
    calc
      _ ≤ (u ^ 2 + 2) ^ ((r.p - 1) / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith [r.hp])
      _ = _ := by
        rw [Real.rpow_def_of_pos (by positivity)]
        unfold ell al
        congr 1
        rw [div_div_eq_mul_div]
        ring
  have h₂ := Real.rpow_le_rpow_of_nonpos lp (ell_lo u) r.ha.le
  have h₃ := mul_le_mul h₁ h₂ (Real.rpow_pos_of_pos (ell_pos u) r.a).le (Real.exp_pos _).le
  unfold V
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg (Real.exp (-s)))) (Real.exp_pos (r.delta s u)).le).trans ?_
  unfold forceConst
  rw [sq]
  calc
    _ = (Real.log 2) ^ r.a * (Real.exp (-s) * Real.exp (-s) *
        Real.exp (ell u / r.al) * Real.exp (r.delta s u)) := by ring
    _ ≤ _ := by
      simp only [← Real.exp_add]
      rw [show -s + -s + ell u / r.al + r.delta s u = -r.a by unfold delta; ring]

lemma rem_raw {s : ℝ} (hs : 0 < s) (u : ℝ) :
    s ^ 2 * r.rem s u ≤ -r.a * (r.al * r.delta s u * s / ell u) := by
  have hv : u ^ 2 / (u ^ 2 + 2) ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < u ^ 2 + 2)).mpr (by linarith)
  have he := mul_le_mul_of_nonpos_left hv
    (show 2 * r.mu s * r.a ≤ 0 from
      mul_nonpos_of_nonneg_of_nonpos (by have := r.mu_pos hs; positivity) r.ha.le)
  have h' := div_le_div_of_nonneg_right he (ell_pos u).le
  unfold rem
  rw [r.mu_eq hs, r.delta_eq hs]
  calc
    _ ≤ s ^ 2 * (2 - (2 - r.a / s) - 2 * r.mu s * r.a / ell u) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [mul_one] at h'
      exact sub_le_sub_left h' _
    _ = _ := by
      have hel := ell_pos u
      field_simp
      <;> ring

lemma poly_est {s : ℝ} (hs : 0 < s) (u : ℝ) (hd : 0 ≤ r.delta s u) :
    r.al * r.delta s u * s / ell u ≤ (1 + 2 * (r.al / Real.log 2)) *
      Real.exp (r.delta s u) := by
  let t := r.delta s u
  have h1 : 2 * r.al * s ≤ r.al * t + ell u := by
    have he : r.al * t = 2 * r.mu s * s - ell u := r.delta_eq hs u
    unfold mu at he
    have hk : r.al * t = 2 * r.al * s + 2 * r.be - ell u := by
      rw [he]
      field_simp
      <;> ring
    linarith only [hk, r.bp]
  have h2 := mul_le_mul_of_nonneg_right h1 hd
  have h3 := div_le_div_of_nonneg_left r.ap.le lp (ell_lo u)
  have h4 : r.al * t * s / ell u ≤ t + (r.al / Real.log 2) * t ^ 2 := by
    apply (div_le_iff₀ (ell_pos u)).mpr
    have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ (ell_pos u)).mp h3) (sq_nonneg t)
    change 2 * r.al * s * t ≤ (r.al * t + ell u) * t at h2
    linarith only [h2, ht, mul_nonneg (ell_pos u).le hd, mul_nonneg r.ap.le (sq_nonneg t)]
  have h5 : t ^ 2 ≤ 2 * Real.exp t := by
    have hv := Real.pow_div_factorial_le_exp t hd 2
    norm_num [Nat.factorial] at hv
    linarith
  exact h4.trans (by
    change _ ≤ (1 + 2 * (r.al / Real.log 2)) * Real.exp t
    linarith only [Real.add_one_le_exp t, mul_le_mul_of_nonneg_left h5 (div_pos r.ap lp).le])

lemma rem_bound {s : ℝ} (hs : 0 < s) (u : ℝ) :
    s ^ 2 * r.rem s u * (Real.exp (-s) ^ 2 * r.V u) ≤ r.potentialConst := by
  have hv := mul_nonneg (sq_nonneg (Real.exp (-s))) (r.V_pos u)
  have h₁ := r.rem_raw hs u
  rcases le_total 0 (r.delta s u) with hd | hd
  · have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (r.poly_est hs u hd) (neg_pos.mpr r.ha).le)
    have hp := mul_nonneg (neg_pos.mpr r.ha).le
      (show 0 ≤ 1 + 2 * (r.al / Real.log 2) by have := r.ap; have := lp; positivity)
    unfold potentialConst
    linarith only [mul_le_mul_of_nonneg_right h₂ hv, mul_le_mul_of_nonneg_left (r.exp_V s u) hp]
  · have hneg := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos r.ap.le hd) hs.le) (ell_pos u).le
    exact (mul_nonpos_of_nonpos_of_nonneg
      (h₁.trans (mul_nonpos_of_nonneg_of_nonpos (neg_pos.mpr r.ha).le hneg)) hv).trans r.potentialConst_pos.le

end Params
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004
namespace Params
variable (r : Params)

lemma raw_bound {s : ℝ} (hs : 0 < s) (u : ℝ) :
    s ^ 2 * Real.exp (-s) ^ 2 *
      ((2 + 2 * r.mu s) * r.F u - r.mu s * r.G u) ≤ r.potentialConst * u ^ 2 / 2 := by
  let B := fun x => r.potentialConst * x ^ 2 / 2 -
    s ^ 2 * Real.exp (-s) ^ 2 * ((2 + 2 * r.mu s) * r.F x - r.mu s * r.G x)
  have ha (z : ℝ) (hz : 0 ≤ z) : 0 ≤ B z := by
    have hz' : B 0 = 0 := by simp [B, r.F_zero, r.G_zero]
    rw [← hz']
    apply compare_on hz
    intro x hx
    have hder := (((r.F_deriv x).const_mul (2 + 2 * r.mu s)).sub
      ((r.G_deriv x).const_mul (r.mu s))).const_mul (s ^ 2 * Real.exp (-s) ^ 2)
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).pow 2 using 1 <;> first | rfl | norm_num
    refine ⟨_, ((hpow.const_mul r.potentialConst).div_const 2).sub hder, ?_⟩
    have h := mul_le_mul_of_nonneg_right (r.rem_bound hs x) hx.1
    rw [r.fn_eq]
    unfold rem at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hab := ha |u| (abs_nonneg u)
  have he : r.F |u| = r.F u := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, F_neg]
  dsimp only [B] at hab
  rw [sq_abs, he, show r.G |u| = r.G u by simp [G, ell]] at hab
  exact sub_nonneg.mp hab

lemma error_upper {s : ℝ} (hs : 0 < s) (w : ℝ) :
    s ^ 2 * r.error s w ≤ r.potentialConst * w ^ 2 / 2 := by
  have hv := div_le_div_of_nonneg_right (r.raw_bound hs (r.phi s * w)) (sq_nonneg (r.phi s))
  have hp := r.phi_pos hs
  unfold error P N coeff
  field_simp at hv ⊢
  <;> linarith only [hv]

lemma P_nonneg {s : ℝ} (hs : 0 < s) (w : ℝ) : 0 ≤ r.P s w :=
  mul_nonneg (r.coeff_pos hs).le (r.F_nonneg _)

lemma N_nonneg {s : ℝ} (hs : 0 < s) (w : ℝ) : 0 ≤ r.N s w :=
  mul_nonneg (r.coeff_pos hs).le (r.G_nonneg _)

lemma N_le {s : ℝ} (hs : 0 < s) (w : ℝ) : r.N s w ≤ (r.p + 1) * r.P s w := by
  unfold N P
  rw [mul_left_comm (r.p + 1)]
  exact mul_le_mul_of_nonneg_left (r.primitive_bound _) (r.coeff_pos hs).le

lemma error_identity {s : ℝ} (hs : 0 < s) (w : ℝ) :
    r.error s w = r.a / s * r.P s w + r.mu s * ((r.p + 1) * r.P s w - r.N s w) := by
  unfold error
  linarith only [congrArg (fun y => y * r.P s w) (r.mu_eq hs)]

lemma error_lower {s : ℝ} (hs : 0 < s) (w : ℝ) :
    r.a / s * r.P s w ≤ r.error s w := by
  rw [r.error_identity hs]
  exact le_add_of_nonneg_right
    (mul_nonneg (r.mu_pos hs).le (sub_nonneg.mpr (r.N_le hs w)))

lemma N_diff {s : ℝ} (hs : 1 ≤ s) (w : ℝ) :
    r.al * s * ((r.p + 1) * r.P s w - r.N s w) ≤
      r.potentialConst * w ^ 2 / 2 - r.a * r.P s w := by
  have hp : 0 < s := by linarith
  have he := r.error_upper hp w
  have hc := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ r.potentialConst * w ^ 2 / 2 by have := r.potentialConst_pos; positivity)
  have he' : s * r.error s w ≤ r.potentialConst * w ^ 2 / 2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [he, hc]
  rw [r.error_identity hp] at he'
  have hμ : r.al ≤ r.mu s := le_add_of_nonneg_right (div_pos r.bp hp).le
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hp.le)
    (sub_nonneg.mpr (r.N_le hp w))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne'] at he'
  linarith only [he', h]

lemma f_mul (s w : ℝ) : r.f s w * w = r.N s w := by
  unfold f N coeff
  rw [G_eq]
  by_cases h : r.phi s = 0
  · simp [h]
  · field_simp

lemma phi_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt r.phi (r.mu s * r.phi s) s := by
  have hh := (((hasDerivAt_id' s).const_mul r.al).exp).mul
    (Real.hasDerivAt_rpow_const (p := r.be) (.inl hs.ne'))
  rw [show r.phi = (fun t => Real.exp (r.al * t) * t ^ r.be) by funext; apply r.phi_eq]
  convert hh using 1 <;> try rfl
  rw [Real.rpow_sub_one hs.ne']
  unfold mu
  ring

lemma coeff_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt r.coeff (-(2 + 2 * r.mu s) * r.coeff s) s := by
  have hh := (((hasDerivAt_id' s).neg.exp).pow 2).div ((r.phi_deriv hs).pow 2)
    (show r.phi s ^ 2 ≠ 0 by have := r.phi_pos hs; positivity)
  have hp := r.phi_pos hs
  convert hh using 1 <;> try rfl
  simp only [coeff, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  <;> ring

lemma P_deriv {s : ℝ} (hs : 0 < s) {w : ℝ → ℝ} {v : ℝ} (hw : HasDerivAt w v s) :
    HasDerivAt (fun x => r.P x (w x)) (r.f s (w s) * v - r.error s (w s)) s := by
  have h := (r.coeff_deriv hs).mul ((r.F_deriv _).comp s ((r.phi_deriv hs).mul hw))
  have hp := r.phi_pos hs
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.mul_apply, f, error, P, N, G_eq, coeff]
  field_simp
  <;> ring

lemma P_space {s : ℝ} (hs : 0 < s) (w : ℝ) : HasDerivAt (r.P s) (r.f s w) w := by
  have hp := r.phi_pos hs
  have h := ((r.F_deriv _).comp w ((hasDerivAt_id' w).const_mul (r.phi s))).const_mul (r.coeff s)
  convert h using 1 <;> try rfl
  unfold coeff f
  field_simp

end Params
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004
namespace Params
variable (r : Params)

lemma pow_scale {s : ℝ} (hs : 0 < s) :
    Real.exp (-s) ^ 2 * r.phi s ^ (r.p - 1) = 1 / s ^ r.a := by
  have h₁ : r.al * s * (r.p - 1) = 2 * s := by
    unfold al
    have := sub_pos.mpr r.hp
    field_simp
  have h₂ : r.be * (r.p - 1) = -r.a := by
    unfold be
    exact div_mul_cancel₀ _ (sub_pos.mpr r.hp).ne'
  rw [phi_eq, Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos hs _).le,
    ← Real.rpow_mul hs.le, h₂, Real.rpow_neg hs.le, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, h₁, ← mul_assoc, sq, ← Real.exp_add, ← Real.exp_add,
    show -s + -s + 2 * s = 0 by ring, Real.exp_zero, one_mul, one_div]

lemma factor_eq {s : ℝ} (hs : 0 < s) (w : ℝ) :
    Real.exp (-s) ^ 2 * r.V (r.phi s * w) =
      |w| ^ (r.p - 1) * ell (r.phi s * w) ^ r.a / s ^ r.a := by
  unfold V
  rw [abs_mul, abs_of_pos (r.phi_pos hs), Real.mul_rpow (r.phi_pos hs).le (abs_nonneg _),
    ← mul_assoc, ← mul_assoc, r.pow_scale hs]
  ring

lemma f_eq {s : ℝ} (hs : 0 < s) (w : ℝ) :
    r.f s w = Real.exp (-s) ^ 2 * r.V (r.phi s * w) * w := by
  have := r.phi_pos hs
  rw [f, fn_eq]
  field_simp

lemma density_eq {s : ℝ} (hs : 0 < s) (w y : ℝ) :
    nonlinearDensity r.p r.a s w y = r.N s w * similarityWeight r.p y := by
  rw [← r.f_mul, r.f_eq hs, r.factor_eq hs]
  unfold nonlinearDensity ell
  rw [show r.p + 1 = r.p - 1 + 2 by ring, Real.rpow_add_of_nonneg
    (abs_nonneg _) (sub_nonneg.mpr r.hp.le) (by norm_num), Real.rpow_two, sq_abs,
    add_comm 2]
  change |w| ^ (r.p - 1) * w ^ 2 * Real.log ((r.phi s * w) ^ 2 + 2) ^ r.a /
    s ^ r.a * _ = _
  ring

lemma V_low {s u : ℝ} (hs : 0 < s) (hu : ell u ≤ r.al * s) :
    Real.exp (-s) ^ 2 * r.V u ≤ r.forceConst := by
  have hd : 0 ≤ r.delta s u := by
    have hh := (div_le_iff₀ r.ap).mpr (by linarith only [hu] : ell u ≤ s * r.al)
    unfold delta
    linarith only [hh, hs, r.ha]
  exact (le_mul_of_one_le_right
    (mul_nonneg (sq_nonneg (Real.exp (-s))) (r.V_pos u))
    (Real.one_le_exp_iff.mpr hd)).trans (r.exp_V s u)

lemma V_high {s : ℝ} (hs : 0 < s) (w : ℝ)
    (hu : r.al * s ≤ ell (r.phi s * w)) :
    Real.exp (-s) ^ 2 * r.V (r.phi s * w) ≤ |w| ^ (r.p - 1) * r.al ^ r.a := by
  rw [factor_eq _ hs, mul_div_assoc, ← Real.div_rpow (ell_pos _).le hs.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    r.ap ((le_div_iff₀ hs).mpr hu) r.ha.le) (Real.rpow_nonneg (abs_nonneg _) _)

lemma weight_power {g : ℝ} (hg : 0 ≤ g) (w : ℝ) (hw : g ^ r.al * w ^ 2 ≤ 1) :
    g * |w| ^ (r.p - 1) ≤ 1 := by
  have hp := sub_pos.mpr r.hp
  have h := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hg _) (sq_nonneg _)) hw
    (show 0 ≤ (r.p - 1) / 2 by linarith)
  rw [Real.mul_rpow (Real.rpow_nonneg hg _) (sq_nonneg _), ← Real.rpow_mul hg,
    show r.al * ((r.p - 1) / 2) = 1 by unfold al; field_simp, Real.rpow_one,
    ← abs_pow w hp.le, Real.one_rpow] at h
  exact h

def forceBound := r.forceConst + r.al ^ r.a
lemma forceBound_pos : 0 < r.forceBound :=
  add_pos r.forceConst_pos (Real.rpow_pos_of_pos r.ap _)

lemma slope_bound {s g : ℝ} (hs : 0 < s) (hg : 0 ≤ g) (hg' : g ≤ 1) (w : ℝ)
    (hw : g ^ r.al * w ^ 2 ≤ 1) :
    g * (Real.exp (-s) ^ 2 * r.V (r.phi s * w)) ≤ r.forceBound := by
  unfold forceBound
  rcases le_total (ell (r.phi s * w)) (r.al * s) with hu | hu
  · exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (r.V_pos _)) hg').trans
      ((r.V_low hs hu).trans (le_add_of_nonneg_right (Real.rpow_pos_of_pos r.ap _).le))
  · apply (mul_le_mul_of_nonneg_left (r.V_high hs w hu) hg).trans
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos r.ap _).le
      (r.weight_power hg w hw)).trans (le_add_of_nonneg_left r.forceConst_pos.le)

theorem force_sq {s g : ℝ} (hs : 0 < s) (hg : 0 ≤ g) (hg' : g ≤ 1) (w : ℝ) :
    g * r.f s w ^ 2 ≤ r.forceBound * (r.p + 1) * r.P s w +
      (r.p + 1) ^ 2 * (g * g ^ r.al * r.P s w) * r.P s w := by
  have hn := r.N_le hs w
  have hp := r.P_nonneg hs w
  have hq : 0 < r.p + 1 := by linarith [r.hp]
  have ht := r.forceBound_pos
  have hr := Real.rpow_nonneg hg r.al
  rcases le_total (g ^ r.al * w ^ 2) 1 with hw | hw
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have he : g * r.f s w ^ 2 = g * (Real.exp (-s) ^ 2 * r.V (r.phi s * w)) * r.N s w := by
      rw [← r.f_mul, r.f_eq hs]
      ring
    rw [he, mul_assoc r.forceBound]
    exact mul_le_mul (r.slope_bound hs hg hg' w hw) hn (r.N_nonneg hs _) ht.le
  · apply le_add_of_nonneg_of_le (by positivity)
    have hs' := mul_le_mul_of_nonneg_left hw (mul_nonneg hg (sq_nonneg (r.f s w)))
    have he := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (r.N_nonneg hs w) hn 2) (mul_nonneg hg hr)
    rw [← r.f_mul] at he
    linarith only [hs', he]

end Params
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

abbrev Y := Ioo (-1 : ℝ) 1
def g (y : ℝ) := 1 - y ^ 2
lemma g_pos {y : ℝ} (hy : y ∈ Y) : 0 < g y := by
  unfold g
  nlinarith only [hy.1, hy.2, mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)]
lemma g_le (y : ℝ) : g y ≤ 1 := sub_le_self _ (sq_nonneg _)
lemma g_cont : Continuous g := by unfold g; fun_prop
lemma g_deriv (y : ℝ) : HasDerivAt g (-2*y) y := by
  convert ((hasDerivAt_id' y).pow 2).const_sub 1 using 1 <;> first | rfl | norm_num <;> ring

namespace Params
variable (r : Params)

def rho (y : ℝ) := g y ^ r.al
def ker (y : ℝ) := r.rho y / g y

lemma rho_pos {y : ℝ} (hy : y ∈ Y) : 0 < r.rho y := Real.rpow_pos_of_pos (g_pos hy) _
lemma rho_le {y : ℝ} (hy : y ∈ Y) : r.rho y ≤ 1 :=
  Real.rpow_le_one (g_pos hy).le (g_le _) r.ap.le
lemma ker_pos {y : ℝ} (hy : y ∈ Y) : 0 < r.ker y :=
  div_pos (r.rho_pos hy) (g_pos hy)
lemma ker_mul {y : ℝ} (hy : y ∈ Y) : r.ker y * g y = r.rho y :=
  div_mul_cancel₀ _ (g_pos hy).ne'
lemma rho_cont : Continuous r.rho := g_cont.rpow_const (fun _ => .inr r.ap.le)
lemma rho_deriv {y : ℝ} (hy : y ∈ Y) :
    HasDerivAt r.rho (-2*y*r.al*r.ker y) y := by
  unfold rho ker
  unfold rho
  rw [← Real.rpow_sub_one (g_pos hy).ne']
  exact (g_deriv y).rpow_const (.inl (g_pos hy).ne')

lemma ker_int : IntegrableOn r.ker Y := by
  have hh := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 2)
    (show -1 < r.al - 1 by linarith [r.ap])
  have h1 : IntervalIntegrable (fun x : ℝ => (1+x) ^ (r.al - 1)) volume (-1) 1 := by
    convert hh.comp_add_left 1 using 1 <;> norm_num
  have h2 : IntervalIntegrable (fun x : ℝ => (1-x) ^ (r.al - 1)) volume (-1) 1 := by
    convert (hh.comp_sub_left 1).symm using 1 <;> norm_num
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (μ := volume) (f := fun x : ℝ => (1+x) ^ (r.al - 1)) (by norm_num : (-1:ℝ) ≤ 1)).mp h1
  have h' := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (μ := volume) (f := fun x : ℝ => (1-x) ^ (r.al - 1)) (by norm_num : (-1:ℝ) ≤ 1)).mp h2
  have hp : Continuous (fun x : ℝ => (1 + x) ^ r.al) :=
    (continuous_const.add continuous_id).rpow_const (fun _ => .inr r.ap.le)
  have hm : Continuous (fun x : ℝ => (1 - x) ^ r.al) :=
    (continuous_const.sub continuous_id).rpow_const (fun _ => .inr r.ap.le)
  have hz := ((h.mul_continuousOn hm.continuousOn isCompact_Icc).add
    (h'.mul_continuousOn hp.continuousOn isCompact_Icc)).const_mul (1/2 : ℝ)
  apply (IntegrableOn.mono_set hz (show Y ⊆ Icc (-1 : ℝ) 1 from Ioo_subset_Icc_self)).congr_fun _ measurableSet_Ioo
  intro y hy
  have ha : 0 < 1 + y := by linarith [hy.1]
  have hb := sub_pos.mpr hy.2
  simp only [Pi.add_apply, ker, rho, show g y = (1+y)*(1-y) by unfold g; ring,
    Real.mul_rpow ha.le hb.le, Real.rpow_sub_one ha.ne', Real.rpow_sub_one hb.ne']
  field_simp
  <;> ring

lemma weighted_int {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => r.ker y * f y) Y := by
  have h : IntegrableOn r.ker (Icc (-1) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (f := r.ker)).mpr r.ker_int
  exact (h.mul_continuousOn hf.continuousOn isCompact_Icc).mono_set Ioo_subset_Icc_self

def avg (f : ℝ → ℝ) := ∫ y in Y, r.ker y * f y
def mean (f : ℝ → ℝ) := ∫ y in Y, f y * r.rho y

structure Rep (f : ℝ → ℝ) (a : ℝ) : Prop where
  int : IntegrableOn (fun y => r.ker y * f y) Y
  eq : r.avg f = a

lemma rep {f : ℝ → ℝ} (hf : Continuous f) : r.Rep f (r.avg f) :=
  ⟨r.weighted_int hf, rfl⟩

lemma rep_mean {f : ℝ → ℝ} (hf : Continuous f) :
    r.Rep (fun y => g y * f y) (r.mean f) := by
  refine ⟨r.weighted_int (g_cont.mul hf), setIntegral_congr_fun measurableSet_Ioo ?_⟩
  intro y hy
  dsimp
  rw [← mul_assoc, r.ker_mul hy, mul_comm]

lemma mass : r.mean (fun _ => 1) ≤ 2 := by
  have hi := (continuous_const (y := (1:ℝ))).integrableOn_Icc (μ := volume) (a := (-1:ℝ)) (b := 1)
  have h₁ : IntegrableOn (fun y => (1:ℝ) * r.rho y) Y :=
    ((continuous_const.mul r.rho_cont).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have he := setIntegral_mono_on h₁ (hi.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    (fun y hy => by simpa using r.rho_le hy)
  unfold mean
  refine he.trans ?_
  simp [Y, Real.volume_Ioo]
  <;> norm_num

namespace Rep
variable {r : Params} {f h : ℝ → ℝ} {a b : ℝ}

lemma le (hf : r.Rep f a) (hh : r.Rep h b) (hl : ∀ y ∈ Y, f y ≤ h y) : a ≤ b := by
  rw [← hf.eq, ← hh.eq]
  exact setIntegral_mono_on hf.int hh.int measurableSet_Ioo
    (fun y hy => mul_le_mul_of_nonneg_left (hl y hy) (r.ker_pos hy).le)

lemma nonneg (hf : r.Rep f a) (hl : ∀ y ∈ Y, 0 ≤ f y) : 0 ≤ a := by
  rw [← hf.eq]
  exact setIntegral_nonneg measurableSet_Ioo (fun y hy => mul_nonneg (r.ker_pos hy).le (hl y hy))

lemma add (hf : r.Rep f a) (hh : r.Rep h b) :
    r.Rep (fun y => f y + h y) (a + b) := by
  constructor
  · simp only [mul_add]
    exact hf.int.add hh.int
  · rw [← hf.eq, ← hh.eq]
    simp only [avg, mul_add, integral_add hf.int hh.int]

lemma sub (hf : r.Rep f a) (hh : r.Rep h b) :
    r.Rep (fun y => f y - h y) (a - b) := by
  constructor
  · simp only [mul_sub]
    exact hf.int.sub hh.int
  · rw [← hf.eq, ← hh.eq]
    simp only [avg, mul_sub, integral_sub hf.int hh.int]

lemma scale (hf : r.Rep f a) (k : ℝ) : r.Rep (fun y => k * f y) (k * a) := by
  constructor
  · simp only [mul_left_comm (r.ker _) k]
    exact hf.int.const_mul _
  · rw [← hf.eq]
    simp only [avg, mul_left_comm (r.ker _) k, integral_const_mul]

lemma abs_le (hf : r.Rep f a) (hh : r.Rep h b) (hl : ∀ y ∈ Y, |f y| ≤ h y) : |a| ≤ b := by
  apply _root_.abs_le.mpr
  constructor
  · have hc := (hf.scale (-1)).le hh (fun y hy => by
      simpa using (neg_le_abs _).trans (hl y hy))
    linarith
  · exact hf.le hh (fun y hy => (le_abs_self _).trans (hl y hy))

lemma congr (hf : r.Rep f a) (he : ∀ y ∈ Y, f y = h y) : r.Rep h a := by
  have he' : EqOn (fun y => r.ker y * f y) (fun y => r.ker y * h y) Y :=
    fun y hy => congrArg _ (he y hy)
  exact ⟨hf.int.congr_fun he' measurableSet_Ioo,
    (setIntegral_congr_fun measurableSet_Ioo he').symm.trans hf.eq⟩

end Rep

lemma flux {B b : ℝ → ℝ} (hB : Continuous B) (hb : Continuous b)
    (hd : ∀ y ∈ Y, HasDerivAt B (b y) y) :
    r.Rep (fun y => g y * b y - 2 * y * r.al * B y) 0 := by
  let f := fun y => g y * b y - 2 * y * r.al * B y
  have hi : IntegrableOn (fun y => r.ker y * f y) Y :=
    r.weighted_int (by unfold f; have := g_cont; fun_prop)
  have hh : ∀ y ∈ Y, HasDerivAt (fun x => r.rho x * B x) (r.ker y * f y) y := by
    intro y hy
    convert (r.rho_deriv hy).mul (hd y hy) using 1 <;> try rfl
    unfold f
    rw [← r.ker_mul hy]
    ring
  refine ⟨hi, ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
    (r.rho_cont.mul hB).continuousOn hh
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr hi)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at he
  exact he.trans (by simp [rho, g, Real.zero_rpow r.ap.ne'])

end Params
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Params
variable (r : Params)
def massCoeff := r.al * (r.al + 1)
lemma mass_pos : 0 < r.massCoeff := mul_pos r.ap (add_pos r.ap zero_lt_one)
lemma mass_eq : r.massCoeff / 2 = (r.p + 1) / (r.p - 1) ^ 2 := by
  unfold massCoeff al
  have := sub_pos.mpr r.hp
  field_simp
  <;> ring
lemma P_cont (s : ℝ) : Continuous (r.P s) :=
  continuous_const.mul (r.F_cont.comp (continuous_const.mul continuous_id))
lemma G_cont : Continuous r.G := continuous_iff_continuousAt.mpr (fun x => (r.G_deriv x).continuousAt)
lemma N_cont (s : ℝ) : Continuous (r.N s) :=
  continuous_const.mul (r.G_cont.comp (continuous_const.mul continuous_id))
lemma f_cont (s : ℝ) : Continuous (r.f s) :=
  continuous_const.mul (r.fn_cont.comp (continuous_const.mul continuous_id))

lemma Rep.trace {r : Params} {H h F : ℝ → ℝ} {a : ℝ}
    (hF : r.Rep F a) (hp : ∀ x ∈ Y, 0 ≤ F x) (hc : Continuous H)
    (h₀ : H (-1) = 0) (hd : ∀ x ∈ Y, HasDerivAt H (r.ker x * h x) x)
    (hi : Continuous h) (hle : ∀ x ∈ Y, h x ≤ F x) {y : ℝ} (hy : y ∈ Y) :
    H y ≤ a := by
  have hs : Ioo (-1) y ⊆ Y := Ioo_subset_Ioo le_rfl hy.2.le
  have hh := (r.weighted_int hi).mono_set hs
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1.le hc.continuousOn
    (fun x hx => hd x (hs hx))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le).mpr hh)
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo, h₀, sub_zero] at ht
  rw [← ht, ← hF.eq]
  apply (setIntegral_mono_on hh (hF.int.mono_set hs) measurableSet_Ioo
    (fun x hx => mul_le_mul_of_nonneg_left (hle x (hs hx)) (r.ker_pos (hs hx)).le)).trans
  refine setIntegral_mono_set hF.int ?_ (Eventually.of_forall fun x hx => hs hx)
  filter_upwards [ae_restrict_mem (show MeasurableSet Y from measurableSet_Ioo)] with x hx
  exact mul_nonneg (r.ker_pos hx).le (hp x hx)
end Params

structure Slice where
  w : ℝ → ℝ
  h : ℝ → ℝ
  v : ℝ → ℝ
  cw : Continuous w
  ch : Continuous h
  cv : Continuous v
  dw : ∀ y ∈ Y, HasDerivAt w (h y) y

namespace Slice
variable (z : Slice) (r : Params) (s : ℝ)

def q (y : ℝ) := (g y * z.h y ^ 2 + z.v y ^ 2 + r.massCoeff * z.w y ^ 2) / 2
def Q := r.mean (z.q r)
def P := r.mean (fun y => r.P s (z.w y))
def N := r.mean (fun y => r.N s (z.w y))
def I := r.mean (fun y => z.w y * z.v y)
def H := r.avg (fun y => z.w y ^ 2)
def D := r.avg (fun y => z.v y ^ 2)
def X := r.mean (fun y => g y * r.f s (z.w y) ^ 2)
def W := r.mean (fun y => z.w y ^ 2)
def U (y : ℝ) := g y * r.rho y * r.P s (z.w y)
def G := r.mean (fun y => g y * z.h y ^ 2)

lemma cq : Continuous (z.q r) := by
  have := z.cw
  have := z.ch
  have := z.cv
  have := g_cont
  unfold q
  fun_prop
lemma repQ : r.Rep (fun y => g y * z.q r y) (z.Q r) := r.rep_mean (z.cq r)
lemma repP : r.Rep (fun y => g y * r.P s (z.w y)) (z.P r s) :=
  r.rep_mean ((r.P_cont s).comp z.cw)
lemma repN : r.Rep (fun y => g y * r.N s (z.w y)) (z.N r s) :=
  r.rep_mean ((r.N_cont s).comp z.cw)
lemma repH : r.Rep (fun y => z.w y ^ 2) (z.H r) := r.rep (z.cw.pow 2)
lemma repD : r.Rep (fun y => z.v y ^ 2) (z.D r) := r.rep (z.cv.pow 2)
lemma repI : r.Rep (fun y => g y * (z.w y * z.v y)) (z.I r) :=
  r.rep_mean (z.cw.mul z.cv)
lemma repX : r.Rep (fun y => g y * (g y * r.f s (z.w y) ^ 2)) (z.X r s) :=
  r.rep_mean (g_cont.mul (((r.f_cont s).comp z.cw).pow 2))
lemma repW : r.Rep (fun y => g y * z.w y ^ 2) (z.W r) := r.rep_mean (z.cw.pow 2)
lemma repG : r.Rep (fun y => g y * (g y * z.h y ^ 2)) (z.G r) :=
  r.rep_mean (g_cont.mul (z.ch.pow 2))

lemma qpos {y : ℝ} (hy : y ∈ Y) : 0 ≤ z.q r y := by
  have := g_pos hy
  have := r.mass_pos
  unfold q
  positivity
lemma Qpos : 0 ≤ z.Q r := (z.repQ r).nonneg fun _ hy =>
  mul_nonneg (g_pos hy).le (z.qpos r hy)
lemma Dpos : 0 ≤ z.D r := (z.repD r).nonneg fun _ _ => sq_nonneg _
lemma Xpos : 0 ≤ z.X r s := (z.repX r s).nonneg fun _ hy =>
  mul_nonneg (g_pos hy).le (mul_nonneg (g_pos hy).le (sq_nonneg _))
lemma Wpos : 0 ≤ z.W r := (z.repW r).nonneg fun _ hy => mul_nonneg (g_pos hy).le (sq_nonneg _)
lemma Gpos : 0 ≤ z.G r := (z.repG r).nonneg fun _ hy =>
  mul_nonneg (g_pos hy).le (mul_nonneg (g_pos hy).le (sq_nonneg _))
lemma Ppos (hs : 0 < s) : 0 ≤ z.P r s := (z.repP r s).nonneg fun _ hy =>
  mul_nonneg (g_pos hy).le (r.P_nonneg hs _)
lemma Npos (hs : 0 < s) : 0 ≤ z.N r s := (z.repN r s).nonneg fun _ hy =>
  mul_nonneg (g_pos hy).le (r.N_nonneg hs _)

lemma coercive : z.G r + r.massCoeff * z.W r ≤ 2 * z.Q r := by
  apply ((z.repG r).add ((z.repW r).scale r.massCoeff)).le ((z.repQ r).scale 2)
  intro y hy
  dsimp [q]
  linarith only [mul_nonneg (g_pos hy).le (sq_nonneg (z.v y))]

lemma spatial : z.G r ≤ 2 * z.Q r := by
  linarith only [z.coercive r, mul_nonneg r.mass_pos.le (z.Wpos r)]

lemma weight : z.W r ≤ 2 / r.massCoeff * z.Q r := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ r.mass_pos).mpr
  linarith only [z.coercive r, z.Gpos r]

lemma virial_small : |z.I r| ≤ (1 + 1 / r.massCoeff) * z.Q r := by
  have hb : |z.I r| ≤ z.Q r + (1 / 2) * z.W r := by
    apply (z.repI r).abs_le ((z.repQ r).add ((z.repW r).scale (1/2)))
    intro y hy
    rw [abs_mul, abs_of_pos (g_pos hy)]
    rw [mul_left_comm (1 / 2), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (g_pos hy).le
    apply abs_le.mpr
    unfold q
    have hg := mul_nonneg (g_pos hy).le (sq_nonneg (z.h y))
    have hw := mul_nonneg r.mass_pos.le (sq_nonneg (z.w y))
    constructor <;> linarith only [hg, hw, sq_nonneg (z.w y + z.v y), sq_nonneg (z.w y - z.v y)]
  have ht := z.weight r
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [hb, ht]

lemma hardy : r.al ^ 2 * z.H r ≤ 2 * z.Q r := by
  have hB : Continuous (fun y => y * z.w y ^ 2) := continuous_id.mul (z.cw.pow 2)
  have hb : Continuous (fun y => z.w y ^ 2 + 2 * y * z.w y * z.h y) := by
    have := z.cw
    have := z.ch
    fun_prop
  have hz := r.flux hB hb (by
    intro y hy
    convert (hasDerivAt_id' y).mul ((z.dw y hy).pow 2) using 1 <;> try rfl
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring)
  have ht : r.al ^ 2 * z.H r + r.al * 0 ≤ z.G r + r.al * (r.al + 1) * z.W r := by
    apply (((z.repH r).scale (r.al ^ 2)).add (hz.scale r.al)).le
      ((z.repG r).add ((z.repW r).scale (r.al * (r.al + 1))))
    intro y hy
    dsimp [g]
    linarith only [sq_nonneg ((1 - y ^ 2) * z.h y - r.al * y * z.w y)]
  have hc := z.coercive r
  unfold Params.massCoeff at hc
  linarith only [ht, hc]

end Slice
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Slice

variable (z : Slice) (r : Params) (s : ℝ)

lemma U_deriv (hs : 0 < s) {y : ℝ} (hy : y ∈ Y) :
    HasDerivAt (z.U r s) (r.ker y * (g y * (g y * r.f s (z.w y) * z.h y -
      2 * (1 + r.al) * y * r.P s (z.w y)))) y := by
  have hh := ((g_deriv y).mul (r.rho_deriv hy)).mul
    ((r.P_space hs _).comp y (z.dw y hy))
  convert hh using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [← r.ker_mul hy]
  ring

lemma amplitude (hs : 0 < s) {k : ℝ} (hk : 0 ≤ k) {y : ℝ} (hy : y ∈ Y) :
    k * z.U r s y ≤ (1/2) * z.X r s + k ^ 2 * z.Q r + 2 * (1 + r.al) * k * z.P r s := by
  let F := fun x => k * g x * (g x * r.f s (z.w x) * z.h x -
    2 * (1 + r.al) * x * r.P s (z.w x))
  have hf : Continuous F := by
    have hw := z.cw
    have hh := z.ch
    have hg := g_cont
    have hv := r.f_cont s
    have hu := r.P_cont s
    unfold F
    fun_prop
  have hu : Continuous (fun x => k * z.U r s x) :=
    continuous_const.mul ((g_cont.mul r.rho_cont).mul ((r.P_cont s).comp z.cw))
  have hl : ∀ x ∈ Y, HasDerivAt (fun t => k * z.U r s t) (r.ker x * F x) x := by
    intro x hx
    convert (z.U_deriv r s hs hx).const_mul k using 1 <;> try rfl
    unfold F
    ring
  have hrep := (((z.repX r s).scale (1/2)).add ((z.repQ r).scale (k ^ 2))).add
    ((z.repP r s).scale (2 * (1 + r.al) * k))
  refine hrep.trace ?_ hu (by simp [U,g]) hl hf ?_ hy
  · intro x hx
    have := z.qpos r hx
    have := r.P_nonneg hs (z.w x)
    have := g_pos hx
    have := r.ap
    positivity
  · intro x hx
    have hp := r.P_nonneg hs (z.w x)
    have hx' := g_pos hx
    have hq : g x * z.h x ^ 2 ≤ 2 * z.q r x := by
      unfold q
      linarith only [sq_nonneg (z.v x), mul_nonneg r.mass_pos.le (sq_nonneg (z.w x))]
    have h₁ := mul_nonneg (sq_nonneg (g x)) (sq_nonneg (r.f s (z.w x) - k * z.h x))
    have h₂ := mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg k) hx'.le)
    have h₃ := mul_nonneg (show 0 ≤ 1 + x by linarith only [hx.1])
      (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one r.ap.le) hk) hx'.le) hp)
    dsimp only [F]
    linarith only [h₁, h₂, h₃]

lemma force_estimate (hs : 0 < s) : z.X r s ≤
    2 * (r.forceBound * (r.p + 1) * z.P r s +
    ((r.p + 1) ^ 2 * z.P r s) ^ 2 * z.Q r +
    2 * (1 + r.al) * ((r.p + 1) ^ 2 * z.P r s) * z.P r s) := by
  let k := (r.p + 1) ^ 2 * z.P r s
  let B := 1/2 * z.X r s + k ^ 2 * z.Q r + 2 * (1 + r.al) * k * z.P r s
  have hbound : ∃ M : ℝ, (∀ y ∈ Y, z.U r s y ≤ M) ∧ k * M ≤ B := by
    have hcont := (g_cont.mul r.rho_cont).mul ((r.P_cont s).comp z.cw)
    have hne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by constructor <;> norm_num⟩
    obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
    refine ⟨z.U r s y, fun x hx => hm (Ioo_subset_Icc_self hx), ?_⟩
    have hk : 0 ≤ k := mul_nonneg (sq_nonneg _) (z.Ppos r s hs)
    have hb : 0 ≤ B := by
      have := z.Xpos r s
      have := z.Qpos r
      have := z.Ppos r s hs
      have := r.ap
      unfold B
      positivity
    rcases hy.1.eq_or_lt with hl | hl
    · subst y
      simpa [U,g] using hb
    rcases hy.2.eq_or_lt with hr | hr
    · subst y
      simpa [U,g] using hb
    exact z.amplitude r s hs hk ⟨hl,hr⟩
  obtain ⟨M, hm, hm'⟩ := hbound
  have hX : z.X r s ≤ (r.forceBound * (r.p + 1)) * z.P r s +
      ((r.p + 1) ^ 2 * M) * z.P r s := by
    apply (z.repX r s).le (((z.repP r s).scale _).add ((z.repP r s).scale _))
    intro y hy
    rw [mul_left_comm (r.forceBound * _), mul_left_comm ((r.p+1)^2 * M), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (g_pos hy).le
    refine (r.force_sq hs (g_pos hy).le (g_le _) (z.w y)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm y hy) (sq_nonneg _)) (r.P_nonneg hs _))
  unfold B k at hm'
  linarith only [hX, hm']

end Slice
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

structure Motion (z : Slice) where
  h' : ℝ → ℝ
  v' : ℝ → ℝ
  a : ℝ → ℝ
  ch : Continuous h'
  cv : Continuous v'
  ca : Continuous a
  dh : ∀ y ∈ Y, HasDerivAt z.h (h' y) y
  dv : ∀ y ∈ Y, HasDerivAt z.v (v' y) y

namespace Motion

variable {z : Slice} (m : Motion z) (r : Params) (s : ℝ)

def residual (y : ℝ) := m.a y - (g y * m.h' y - 2 * (r.al + 1) * y * z.h y -
  2 * y * m.v' y - (2 * r.al + 1) * z.v y - r.massCoeff * z.w y + r.f s (z.w y))

def qdot (y : ℝ) := g y * z.h y * m.v' y + z.v y * m.a y + r.massCoeff * z.w y * z.v y
def jdot (y : ℝ) := z.v y ^ 2 + z.w y * m.a y
def pdot (z : Slice) (r : Params) (s y : ℝ) :=
  r.f s (z.w y) * z.v y - r.error s (z.w y)
def e := r.mean (m.qdot r) - r.mean (pdot z r s)
def i := r.mean m.jdot
def v (z : Slice) (r : Params) (s : ℝ) := r.mean (pdot z r s)
def T := r.mean (fun y => g y * m.residual r s y ^ 2)

lemma qcont : Continuous (m.qdot r) := by
  have := z.cw
  have := z.ch
  have := z.cv
  have := m.ca
  have := m.cv
  have := g_cont
  unfold qdot
  fun_prop

lemma jcont : Continuous m.jdot := (z.cv.pow 2).add (z.cw.mul m.ca)

lemma pcont (z : Slice) (r : Params) (s : ℝ) : Continuous (pdot z r s) := by
  have hw := z.cw
  have hv := z.cv
  have hf := r.f_cont s
  have hp := r.P_cont s
  have hn := r.N_cont s
  unfold pdot Params.error
  fun_prop

lemma rescont : Continuous (m.residual r s) := by
  have := z.cw
  have := z.ch
  have := z.cv
  have := m.ca
  have := m.cv
  have := m.ch
  have := g_cont
  have := r.f_cont s
  unfold residual
  fun_prop

lemma repT : r.Rep (fun y => g y * (g y * m.residual r s y ^ 2)) (m.T r s) :=
  r.rep_mean (g_cont.mul ((m.rescont r s).pow 2))

lemma repE : r.Rep (fun y => -2 * r.al * z.v y ^ 2 +
    g y * (m.residual r s y * z.v y + r.error s (z.w y))) (m.e r s) := by
  let B := fun y => g y * z.h y * z.v y - y * z.v y ^ 2
  let b := fun y => (-2 * y * z.h y + g y * m.h' y) * z.v y + g y * z.h y * m.v' y -
    (z.v y ^ 2 + y * (2 * z.v y * m.v' y))
  have h₁ := g_cont
  have h₂ := z.ch
  have h₃ := z.cv
  have h₄ := m.ch
  have h₅ := m.cv
  have hd : ∀ y ∈ Y, HasDerivAt B (b y) y := by
    intro y hy
    convert (((g_deriv y).mul (m.dh y hy)).mul (m.dv y hy)).sub
      ((hasDerivAt_id' y).mul ((m.dv y hy).pow 2)) using 1 <;> try rfl
    simp only [b, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
  have h0 := r.flux (show Continuous B by unfold B; fun_prop)
    (show Continuous b by unfold b; fun_prop) hd
  have h := ((r.rep_mean (m.qcont r)).sub (r.rep_mean (pcont z r s))).sub h0
  rw [sub_zero] at h
  apply h.congr
  intro y hy
  dsimp only [qdot, pdot, b, B, residual, g]
  ring

def cross (r : Params) (y : ℝ) := (1 - 2 * r.al) * g y - 4 * r.al * y ^ 2

lemma repVirial :
    r.Rep (fun y => 2 * g y * z.v y ^ 2 + cross r y * z.w y * z.v y +
      2 * y * g y * z.h y * z.v y + g y * z.w y * m.residual r s y)
      (m.i r - (z.N r s - 2 * z.Q r)) := by
  let B := fun y => g y * z.h y * z.w y - 2 * y * z.w y * z.v y
  let b := fun y => (-2 * y * z.h y + g y * m.h' y) * z.w y + g y * z.h y * z.h y -
    ((2 * z.w y + 2 * y * z.h y) * z.v y + 2 * y * z.w y * m.v' y)
  have h₁ := g_cont
  have h₂ := z.ch
  have h₃ := z.cv
  have h₄ := m.ch
  have h₅ := m.cv
  have h₆ := z.cw
  have hd : ∀ y ∈ Y, HasDerivAt B (b y) y := by
    intro y hy
    convert (((g_deriv y).mul (m.dh y hy)).mul (z.dw y hy)).sub
      ((((hasDerivAt_id' y).const_mul 2).mul (z.dw y hy)).mul (m.dv y hy)) using 1 <;> try rfl
    simp only [b, Pi.mul_apply, mul_one]
  have h0 := r.flux (show Continuous B by unfold B; fun_prop)
    (show Continuous b by unfold b; fun_prop) hd
  have h := ((r.rep_mean m.jcont).sub ((z.repN r s).sub ((z.repQ r).scale 2))).sub h0
  rw [sub_zero] at h
  apply h.congr
  intro y hy
  dsimp only [jdot, Slice.q, cross, b, B, residual]
  rw [← r.f_mul]
  unfold g
  ring

end Motion
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

lemma product_le {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    2 * |a * b| ≤ k * a ^ 2 + 1 / k * b ^ 2 := by
  rw [abs_mul]
  apply le_of_mul_le_mul_left _ hk
  rw [mul_add, ← mul_assoc k (1 / k), mul_one_div_cancel hk.ne']
  linarith only [sq_nonneg (k * |a| - |b|), show (k * |a|) ^ 2 = k ^ 2 * a ^ 2 by
    rw [mul_pow, sq_abs], show |b| ^ 2 = b ^ 2 from sq_abs b]

lemma product_bound {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    |a * b| ≤ k * a ^ 2 + 1 / k * b ^ 2 :=
  (by linarith only [abs_nonneg (a*b)] : |a*b| ≤ 2 * |a*b|).trans (product_le hk a b)

namespace Slice
variable (z : Slice) (r : Params) (s : ℝ)

lemma potential_gap (hs : 1 ≤ s) : 0 ≤ (r.p + 1) * z.P r s - z.N r s ∧
    r.al * s * ((r.p + 1) * z.P r s - z.N r s) ≤
      (r.potentialConst / 2) * z.W r - r.a * z.P r s := by
  have h := ((z.repP r s).scale (r.p+1)).sub (z.repN r s)
  constructor
  · apply h.nonneg
    intro y hy
    rw [mul_left_comm, ← mul_sub]
    exact mul_nonneg (g_pos hy).le (sub_nonneg.mpr (r.N_le (by linarith : 0 < s) _))
  · apply (h.scale _).le (((z.repW r).scale _).sub ((z.repP r s).scale _))
    intro y hy
    linarith only [mul_le_mul_of_nonneg_left (r.N_diff hs (z.w y)) (g_pos hy).le]

lemma J_est {k b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) :
    2 * b * |z.I r| ≤ k * b ^ 2 * z.H r + (1 / k) * z.D r := by
  rw [← abs_of_nonneg (show 0 ≤ 2*b by positivity), ← abs_mul]
  apply ((z.repI r).scale _).abs_le (((z.repH r).scale _).add ((z.repD r).scale _))
  intro y hy
  have ht := product_le hk (b * z.w y) (g y * z.v y)
  have hg := pow_le_one₀ (g_pos hy).le (g_le y) (n := 2)
  rw [show 2*b*(g y*(z.w y*z.v y)) = 2*((b*z.w y)*(g y*z.v y)) by ring,
    abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [mul_pow, mul_pow] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hg (sq_nonneg (z.v y))) (one_div_pos.mpr hk).le]

end Slice

namespace Motion
variable {z : Slice} (m : Motion z) (r : Params) (s : ℝ)

lemma energy_bound (hs : 0 < s) :
    m.e r s ≤ -r.al * z.D r + (1 / r.al) * m.T r s +
      (r.potentialConst / 2 / s ^ 2) * z.W r := by
  apply (m.repE r s).le ((((z.repD r).scale _).add ((m.repT r s).scale _)).add
    ((z.repW r).scale _))
  intro y hy
  have h₁ := product_bound r.ap (z.v y) (g y * m.residual r s y)
  have h₂ := (le_div_iff₀ (sq_pos_of_pos hs)).mpr (show r.error s (z.w y) * s ^ 2 ≤
      r.potentialConst * z.w y ^ 2 / 2 by rw [mul_comm]; exact r.error_upper hs _)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (g_pos hy).le
  rw [mul_pow] at h₁
  have h₄ := (le_abs_self _).trans h₁
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith only [h₃, h₄]

lemma Pdot_bound (z : Slice) (r : Params) {s k : ℝ} (hs : 1 ≤ s) (hk : 0 < k) :
    |v z r s| ≤ k * z.X r s + (1 / k) * z.D r +
      (1 / s) * (r.potentialConst / 2 * z.W r - r.a * z.P r s) := by
  apply (r.rep_mean (pcont z r s)).abs_le ((((z.repX r s).scale _).add
    ((z.repD r).scale _)).add ((((z.repW r).scale _).sub ((z.repP r s).scale _)).scale _))
  intro y hy
  have hy' := (g_pos hy).le
  have hs' : 0 < s := by linarith
  have h₁ := product_bound hk (g y * r.f s (z.w y)) (z.v y)
  rw [mul_pow] at h₁
  have h₂ := r.error_lower hs' (z.w y)
  have h₃ : r.error s (z.w y) ≤ (r.potentialConst * z.w y ^ 2 / 2) / s := by
    have hx : 0 ≤ r.potentialConst * z.w y ^ 2 / 2 := by have := r.potentialConst_pos; positivity
    apply (le_div_iff₀ hs').mpr
    apply le_of_mul_le_mul_left _ hs'
    linarith only [r.error_upper hs' (z.w y), mul_le_mul_of_nonneg_right hs hx]
  have h₄ : |r.error s (z.w y)| ≤ 1 / s *
      (r.potentialConst / 2 * z.w y ^ 2 - r.a * r.P s (z.w y)) := by
    have hu := mul_nonneg (one_div_pos.mpr hs').le (mul_nonneg r.potentialConst_pos.le
      (sq_nonneg (z.w y)))
    have hd := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hs').le
      (mul_nonpos_of_nonpos_of_nonneg r.ha.le (r.P_nonneg hs' (z.w y)))
    simp only [div_eq_mul_inv] at hu hd h₂ h₃ ⊢
    apply abs_le.mpr
    constructor <;> linarith only [h₂, h₃, hu, hd]
  unfold pdot
  rw [mul_sub, ← mul_assoc]
  apply (abs_sub _ _).trans
  rw [abs_mul (g y) (r.error _ _), abs_of_nonneg hy']
  linarith only [h₁, mul_le_mul_of_nonneg_left h₄ hy']

lemma cross_le {y : ℝ} (hy : y ∈ Y) :
    (cross r y) ^ 2 ≤ (1 + 6 * r.al) ^ 2 := by
  have ha := mul_nonneg r.ap.le (g_pos hy).le
  have hb := mul_nonneg r.ap.le (sq_nonneg y)
  apply sq_le_sq.mpr
  rw [abs_of_pos (show 0 < 1 + 6 * r.al by have := r.ap; positivity)]
  unfold cross
  have hg := g_pos hy
  have ht := g_le y
  have he := mul_le_mul_of_nonneg_left ht r.ap.le
  have hy' : r.al * y ^ 2 ≤ r.al := by unfold g at ha; linarith
  apply abs_le.mpr
  constructor <;> linarith

def virialCost (r : Params) (k : ℝ) := 2 + (1 / k) * ((1 + 6 * r.al) ^ 2 + 4)

lemma virial_bound (hs : 0 < s) {k : ℝ} (hk : 0 < k) :
    |m.i r - (z.N r s - 2 * z.Q r)| ≤ k * (z.H r + z.G r) +
      virialCost r k * z.D r + (1/s * z.H r + s * m.T r s) := by
  apply (m.repVirial r s).abs_le (((((z.repH r).add (z.repG r)).scale _).add
    ((z.repD r).scale _)).add (((z.repH r).scale _).add ((m.repT r s).scale _)))
  intro y hy
  have hg := (g_pos hy).le
  have h₁ := product_bound hk (z.w y) (cross r y * z.v y)
  have h₂ := product_bound hk (g y * z.h y) (2 * y * z.v y)
  have h₃ := product_bound hs (g y * m.residual r s y) (z.w y)
  rw [mul_pow] at h₁
  rw [mul_pow, mul_pow, mul_pow] at h₂
  rw [mul_pow] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (cross_le r hy)
    (mul_nonneg (one_div_pos.mpr hk).le (sq_nonneg (z.v y)))
  have hy2 : y ^ 2 ≤ 1 := by unfold g at hg; linarith
  have h₅ := mul_le_mul_of_nonneg_right hy2
    (mul_nonneg (one_div_pos.mpr hk).le (sq_nonneg (z.v y)))
  have h₆ := mul_le_mul_of_nonneg_right (g_le y) (sq_nonneg (z.v y))
  have h₇ := mul_nonneg hg (sq_nonneg (z.v y))
  unfold virialCost
  obtain ⟨ha,ha'⟩ := abs_le.mp h₁
  obtain ⟨hb,hb'⟩ := abs_le.mp h₂
  obtain ⟨hc,hc'⟩ := abs_le.mp h₃
  apply abs_le.mpr
  constructor <;> linarith only [ha,ha',hb,hb',hc,hc',h₄,h₅,h₆,h₇,sq_nonneg (z.v y)]

end Motion
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Params
variable (r : Params)

def Xcoeff := 2 * (r.forceBound * (r.p+1) + ((r.p+1)^2)^2 + 2*(1+r.al)*(r.p+1)^2)
def hCoeff := 2 / r.al ^ 2
def wCoeff := r.potentialConst / 2 * (2 / r.massCoeff) - r.a
def vCoeff (k : ℝ) := Motion.virialCost r k + 1 / k

lemma hp' : 0 < r.p + 1 := by linarith [r.hp]
lemma hc : 0 < r.hCoeff := div_pos (by norm_num) (sq_pos_of_pos r.ap)
lemma vc {k : ℝ} (hk : 0 < k) : 0 < r.vCoeff k := by
  unfold vCoeff Motion.virialCost
  positivity

structure Large (R L : ℝ) : Prop where
  pos : 0 ≤ R
  one : 1 ≤ L
  force : r.Xcoeff ≤ L
  weight : r.wCoeff ≤ L
  pot : r.wCoeff ≤ r.al * L
  damping : (1/r.al)*R + r.potentialConst/2 * (2/r.massCoeff) ≤ L
  small : 1 + 1/r.massCoeff ≤ L
  grad : 2 * r.hCoeff + 2 ≤ L
  rem : r.hCoeff + R ≤ L

lemma large_exists {R : ℝ} (hR : 0 ≤ R) : ∃ L, r.Large R L := by
  have hh : ∀ᶠ L : ℝ in atTop, r.Large R L := by
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop r.Xcoeff,
      eventually_ge_atTop r.wCoeff, eventually_ge_atTop (r.wCoeff / r.al),
      eventually_ge_atTop ((1/r.al)*R + r.potentialConst/2 * (2/r.massCoeff)),
      eventually_ge_atTop (1 + 1/r.massCoeff), eventually_ge_atTop (2*r.hCoeff + 2),
      eventually_ge_atTop (r.hCoeff + R)] with L h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨hR,h1,h2,h3,by rw [mul_comm]; exact (div_le_iff₀ r.ap).mp h4,h5,h6,h7,h8⟩
  exact hh.exists

structure Law (L s Q P N J D e i v : ℝ) : Prop where
  large : 1 ≤ L
  time : 1 ≤ s
  q : 0 ≤ Q
  p : 0 ≤ P
  n : 0 ≤ N
  d : 0 ≤ D
  Jsmall : |J| ≤ L * Q
  potential : 0 ≤ (r.p + 1) * P - N ∧ s * ((r.p + 1) * P - N) ≤ L * (Q + P)
  energy : e ≤ -r.al * D + L * (1 + Q) / s ^ 2
  virial : ∀ k : ℝ, 0 < k → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
    2*b*|J| + b^2 * |i - (N - 2*Q)| ≤
      k*b^2*L*Q + r.vCoeff k * D + b^2 * (L * (1+Q) / s)
  pder : ∀ k : ℝ, 0 < k →
    |v| ≤ k * (L * (1+P)^2 * (1+Q)) + (1/k)*D + L*(Q+P)/s

end Params

namespace Slice
variable (z : Slice) (r : Params) (s : ℝ)

lemma H_bound : z.H r ≤ r.hCoeff * z.Q r := by
  rw [Params.hCoeff, div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos r.ap)).mpr (by linarith only [z.hardy r])

lemma W_bound (hs : 0 < s) : r.potentialConst / 2 * z.W r - r.a * z.P r s ≤
    r.wCoeff * (z.Q r + z.P r s) := by
  have hp := r.potentialConst_pos
  have hm := r.mass_pos
  unfold Params.wCoeff
  linarith only [mul_le_mul_of_nonneg_left (z.weight r) (by positivity : 0 ≤ r.potentialConst / 2),
    mul_nonpos_of_nonpos_of_nonneg r.ha.le (z.Qpos r),
    mul_nonneg (by positivity : 0 ≤ r.potentialConst/2 * (2/r.massCoeff)) (z.Ppos r s hs)]

lemma X_bound (hs : 0 < s) : z.X r s ≤ r.Xcoeff * (1+z.P r s)^2 * (1+z.Q r) := by
  have hp := z.Ppos r s hs
  have hq := z.Qpos r
  have h₁ : z.P r s ≤ (1+z.P r s)^2 * (1+z.Q r) :=
    (show z.P r s ≤ (1+z.P r s)^2 by nlinarith).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  have h₂ : z.P r s ^ 2 * z.Q r ≤ (1+z.P r s)^2 * (1+z.Q r) := by gcongr <;> linarith
  have h₃ : z.P r s ^ 2 ≤ (1+z.P r s)^2 * (1+z.Q r) :=
    (show z.P r s ^ 2 ≤ (1+z.P r s)^2 by nlinarith).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  have := r.ap
  unfold Params.Xcoeff
  linarith only [z.force_estimate r s hs, mul_le_mul_of_nonneg_left h₁
    (mul_nonneg r.forceBound_pos.le r.hp'.le), mul_le_mul_of_nonneg_left h₂ (sq_nonneg ((r.p+1)^2)),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*(1+r.al)*(r.p+1)^2 by positivity)]
end Slice

namespace Motion
variable {z : Slice} (m : Motion z) (r : Params) {s R L : ℝ}

lemma law_virial (hs : 0 < s) (hL : r.Large R L)
    (ht : s^2 * m.T r s ≤ R * (1+z.Q r)) {k b : ℝ} (hk : 0 < k)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    2*b*|z.I r| + b^2 * |m.i r - (z.N r s - 2*z.Q r)| ≤
      k*b^2*L*z.Q r + r.vCoeff k * z.D r + b^2 * (L * (1+z.Q r) / s) := by
  have hq := z.Qpos r
  have h₁ : 2*z.H r + z.G r ≤ L * z.Q r := by
    linarith only [z.H_bound r, z.spatial r, mul_le_mul_of_nonneg_right hL.grad hq]
  have h₂ : 1/s * z.H r + s * m.T r s ≤ L * (1+z.Q r) / s := by
    apply (le_div_iff₀ hs).mpr
    rw [add_mul, mul_right_comm (1/s), one_div_mul_cancel hs.ne']
    linarith only [ht, z.H_bound r, mul_le_mul_of_nonneg_right hL.rem
      (add_nonneg zero_le_one hq), r.hc]
  have hv : 0 ≤ virialCost r k := by unfold virialCost; positivity
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb' (n := 2)) (mul_nonneg hv (z.Dpos r))
  unfold Params.vCoeff
  linarith only [z.J_est r hk hb,
    mul_le_mul_of_nonneg_left (m.virial_bound r s hs hk) (sq_nonneg b),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hk.le (sq_nonneg b)),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg b), h₃]

lemma law (hs : 1 ≤ s) (hL : r.Large R L) (ht : s^2 * m.T r s ≤ R * (1+z.Q r)) :
    r.Law L s (z.Q r) (z.P r s) (z.N r s) (z.I r) (z.D r)
      (m.e r s) (m.i r) (v z r s) := by
  have hs' : 0 < s := by linarith
  have hq := z.Qpos r
  have hp := z.Ppos r s hs'
  have hB := z.W_bound r s hs'
  refine ⟨hL.one,hs,hq,hp,z.Npos r s hs',z.Dpos r,
    (z.virial_small r).trans (mul_le_mul_of_nonneg_right hL.small hq),
    ⟨(z.potential_gap r s hs).1, ?_⟩, ?_, fun k hk b hb hb' =>
      m.law_virial r hs' hL ht hk hb hb', ?_⟩
  · apply le_of_mul_le_mul_left _ r.ap
    linarith only [(z.potential_gap r s hs).2,hB,
      mul_le_mul_of_nonneg_right hL.pot (add_nonneg hq hp)]
  · apply (m.energy_bound r s hs').trans
    rw [add_assoc]
    apply add_le_add le_rfl
    apply (le_div_iff₀ (sq_pos_of_pos hs')).mpr
    rw [add_mul, mul_right_comm (r.potentialConst / 2 / s ^ 2),
      div_mul_cancel₀ _ (sq_pos_of_pos hs').ne']
    have := r.potentialConst_pos
    have := r.mass_pos
    linarith only [mul_le_mul_of_nonneg_left ht (one_div_pos.mpr r.ap).le,
      mul_le_mul_of_nonneg_left (z.weight r) (by positivity : 0 ≤ r.potentialConst / 2),
      mul_le_mul_of_nonneg_right hL.damping (add_nonneg zero_le_one hq),
      (by positivity : 0 ≤ r.potentialConst / 2 * (2 / r.massCoeff))]
  · intro k hk
    apply (Pdot_bound z r hs hk).trans
    apply add_le_add
    · apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ hk.le
      exact (z.X_bound r s hs').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL.force (sq_nonneg _))
          (add_nonneg zero_le_one hq))
    · rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (hB.trans (mul_le_mul_of_nonneg_right hL.weight (add_nonneg hq hp))) hs'.le

end Motion
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

structure Rates where
  c : ℝ
  k : ℝ
  C : ℝ
  hc : 2 ≤ c
  hk : 0 ≤ k
  hC : 1 ≤ C

namespace Rates

variable (r : Rates)

def cutoff := 1 + r.k + 4 * r.C
def offset := 2 * r.c + r.C

lemma pos : 0 < r.C := by linarith [r.hC]
lemma cpos : 0 < r.c := by linarith [r.hc]
lemma opos : 0 < r.offset := by unfold offset; linarith [r.hc, r.hC]
lemma cut : 1 ≤ r.cutoff := by unfold cutoff; linarith [r.hk, r.hC]

def value (s Q P I : ℝ) := (1 + r.k / s) * (Q - P) - I / s ^ 2 + r.offset / s

structure Control (s Q P I D e i v : ℝ) : Prop where
  time : r.cutoff ≤ s
  qpos : 0 ≤ Q
  ppos : 0 ≤ P
  dpos : 0 ≤ D
  small : |I| ≤ r.C * Q
  energy : e ≤ -2 * D + r.c * (1 + Q) / s ^ 2
  virial : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
    2 * b * |I| + b ^ 2 * (4 * r.c * Q - r.k * (Q - P)) ≤
      b ^ 2 * i + r.C * (1 + D)
  logder : |v| ≤ r.C * (1 + P) * (1 + Q + D)

variable {r} {s Q P I D e i v : ℝ}

lemma factors (hs : r.cutoff ≤ s) :
    1 ≤ s ∧ 0 ≤ r.k / s ∧ r.k / s ≤ 1 ∧ 4 * r.C ≤ s ^ 2 ∧ 4 * r.C ≤ s := by
  have ht := r.cut.trans hs
  have ht' : 0 < s := by linarith
  unfold cutoff at hs
  exact ⟨ht, div_nonneg r.hk ht'.le, (div_le_iff₀ ht').mpr (by linarith [r.hC]),
    by nlinarith [r.hk], by linarith [r.hk]⟩

def slope (r : Rates) (s Q P I e i : ℝ) :=
  (1 + r.k / s) * e - r.k * (Q - P) / s ^ 2 -
  i / s ^ 2 + 2 * I / s ^ 3 - r.offset / s ^ 2

lemma Control.drop (h : r.Control s Q P I D e i v) :
    r.slope s Q P I e i ≤ -D := by
  obtain ⟨ht, hk, hk', hC, hC'⟩ := factors h.time
  have hs : 0 < s := by linarith
  have he : (1 + r.k / s) * e ≤ -2 * D + 2 * r.c * (1 + Q) / s ^ 2 := by
    have he₁ := mul_le_mul_of_nonneg_left h.energy (by linarith : 0 ≤ 1 + r.k / s)
    have he₂ := mul_nonneg hk h.dpos
    have he₃ := mul_le_mul_of_nonneg_right hk'
      (div_nonneg (mul_nonneg r.cpos.le (add_nonneg zero_le_one h.qpos)) (sq_nonneg s))
    simp only [div_eq_mul_inv] at he₁ he₂ he₃ ⊢
    linarith only [he₁, he₂, he₃]
  have hi : 4 * r.c * Q - r.k * (Q - P) ≤ i + r.C * (1 + D) := by
    linarith only [h.virial 1 zero_le_one le_rfl, abs_nonneg I]
  have hq : 2 * I / s ^ 3 ≤ Q / s ^ 2 := by
    rw [show s ^ 3 = s * s ^ 2 by ring, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg s)
    apply (div_le_iff₀ hs).mpr
    linarith only [(le_abs_self I).trans h.small,
      mul_le_mul_of_nonneg_right hC' h.qpos, mul_nonneg hs.le h.qpos]
  have hd : r.C * D ≤ s ^ 2 * D := by
    exact mul_le_mul_of_nonneg_right (by linarith [r.hC]) h.dpos
  have hl : 2 * r.c * (1 + Q) - r.k * (Q - P) - i + Q - r.offset ≤ s ^ 2 * D := by
    unfold offset
    linarith only [hi, hd, mul_le_mul_of_nonneg_right r.hc h.qpos, h.qpos]
  have hl' := div_le_div_of_nonneg_right hl (sq_nonneg s)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne')] at hl'
  unfold slope
  simp only [div_eq_mul_inv] at he hq hl' ⊢
  linarith only [he, hq, hl']

lemma deriv_value {q p j : ℝ → ℝ} (hs : 0 < s)
    (h : HasDerivAt (fun t => q t - p t) e s)
    (hj : HasDerivAt j i s) :
    HasDerivAt (fun t => r.value t (q t) (p t) (j t))
      (r.slope s (q s) (p s) (j s) e i) s := by
  have ht := hasDerivAt_id' s
  have hk := (hasDerivAt_const s r.k).div ht hs.ne'
  have hi := hj.div (ht.pow 2) (show s ^ 2 ≠ 0 from pow_ne_zero _ hs.ne')
  have ho := (hasDerivAt_const s r.offset).div ht hs.ne'
  convert ((((hk.const_add 1).mul h).sub hi).add ho) using 1
  all_goals try rfl
  all_goals simp only [slope, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  all_goals field_simp
  all_goals ring

lemma Control.linear (h : r.Control s Q P I D e i v) :
    -2 * P ≤ r.value s Q P I ∧ r.value s Q P I ≤ 3 * Q + r.offset ∧
    P ≤ 3 * Q + r.offset - r.value s Q P I ∧ Q ≤ 2 * P + r.offset + r.value s Q P I + Q / 4 ∧
    (0 ≤ r.value s Q P I → r.k * (Q - P) ≤ r.k * r.value s Q P I + Q) := by
  obtain ⟨ht, hk, hk', hC, hC'⟩ := factors h.time
  have hs : 0 < s := by linarith
  have hi : |I / s ^ 2| ≤ Q / 4 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg s)]
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    linarith only [h.small, mul_le_mul_of_nonneg_right hC h.qpos]
  have ho : r.offset / s ≤ r.offset := by
    exact div_le_self r.opos.le ht
  have h₀ := div_nonneg r.opos.le hs.le
  have hq := mul_nonneg hk h.qpos
  have hp := mul_nonneg hk h.ppos
  have hp' := mul_le_mul_of_nonneg_right hk' h.ppos
  have hq' := mul_le_mul_of_nonneg_right hk' h.qpos
  have hm : r.k * (I / s ^ 2) ≤ Q := by
    have hbound : r.k * |I| ≤ Q * s ^ 2 := by
      have hks : r.k ≤ s := (div_le_one hs).mp hk'
      have hcs : r.C ≤ s := by linarith [r.hC]
      linarith only [mul_le_mul_of_nonneg_left h.small r.hk,
        mul_le_mul_of_nonneg_right (mul_le_mul hks hcs r.pos.le hs.le) h.qpos]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (sq_pos_of_pos hs)).mpr
      ((mul_le_mul_of_nonneg_left (le_abs_self _) r.hk).trans hbound)
  unfold value
  obtain ⟨h₁, h₂⟩ := abs_le.mp hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h₂, hq, hp', h₀, h.qpos]
  · linarith only [h₁, hq', hp, ho, h.ppos, h.qpos]
  · linarith only [h₁, hp, ho, hq', h.qpos]
  · linarith only [h₂, hq, hp', h₀, r.opos]
  · intro ha
    rcases le_total P Q with hle | hle
    · linarith only [hm, mul_nonneg r.hk (mul_nonneg hk (sub_nonneg.mpr hle)),
        mul_nonneg r.hk h₀]
    · exact (mul_nonpos_of_nonneg_of_nonpos r.hk (sub_nonpos.mpr hle)).trans
        (add_nonneg (mul_nonneg r.hk ha) h.qpos)

end Rates
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Params
def tau (r : Params) := (r.p - 1) / 4
lemma tau_pos (r : Params) : 0 < r.tau := div_pos (sub_pos.mpr r.hp) (by norm_num)
lemma tau_eq (r : Params) : r.p + 1 = 2 + 4 * r.tau := by unfold tau; ring
end Params

structure Tuning (r : Params) (L : ℝ) where
  rates : Rates
  m : ℝ
  k : ℝ
  hm : 0 < m
  hk : 0 < k
  hc : L ≤ rates.c
  hmτ : 4 * rates.c = m * r.tau
  hkl : k * L = r.tau / 2
  hK : rates.k = m * (2 + 2 * r.tau)
  hdelay : L / r.tau ≤ rates.C
  hI : m * L ≤ rates.C
  hD : m * r.vCoeff k ≤ rates.C * (r.al / 2)
  hP : 2 * L ≤ rates.C
  hP' : 1 ≤ rates.C * (r.al / 2)

namespace Tuning
variable {r : Params} {L : ℝ}
lemma exists_tuning (r : Params) (hL : 1 ≤ L) : Nonempty (Tuning r L) := by
  let c := L + 1
  let k := (r.tau / 2) / L
  let m := 4 * c / r.tau
  have h0 : 0 < L := by linarith
  have h1 := r.tau_pos
  have ha : 0 < r.al / 2 := by have := r.ap; positivity
  have hm : 0 < m := by unfold m c; positivity
  obtain ⟨C,hC,hτ,hI,hD,hP,hP'⟩ := (show ∀ᶠ C : ℝ in atTop,
      1 ≤ C ∧ L / r.tau ≤ C ∧ m * L ≤ C ∧ m * r.vCoeff k ≤ C * (r.al/2) ∧
      2*L ≤ C ∧ 1 ≤ C * (r.al/2) from by
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (L/r.tau),
      eventually_ge_atTop (m*L),eventually_ge_atTop (m*r.vCoeff k/(r.al/2)),
      eventually_ge_atTop (2*L),eventually_ge_atTop (1/(r.al/2))]
      with x a b d e f g
    exact ⟨a,b,d,(div_le_iff₀ ha).mp e,f,(div_le_iff₀ ha).mp g⟩).exists
  let R : Rates := ⟨c, m*(2+2*r.tau), C, by unfold c; linarith, by positivity, hC⟩
  exact ⟨⟨R,m,k,hm,by unfold k; positivity,by change L ≤ L+1; linarith,
    (div_mul_cancel₀ _ h1.ne').symm,div_mul_cancel₀ _ h0.ne',rfl,hτ,hI,hD,hP,hP'⟩⟩

variable (u : Tuning r L) {s Q P N J D e i v : ℝ}
lemma virial (h : r.Law L s Q P N J D e i v) (ht : u.rates.cutoff ≤ s)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    2*b*|J| + b^2*(r.tau*Q - (2+2*r.tau)*(Q-P)) ≤
      b^2*i + L + r.vCoeff u.k * D := by
  have hs : 0 < s := by linarith [h.time]
  have hd : 4*L ≤ s*r.tau := by
    have hk := (div_le_iff₀ r.tau_pos).mp u.hdelay
    linarith only [hk, mul_le_mul_of_nonneg_right (Rates.factors ht).2.2.2.2 r.tau_pos.le]
  have hg : r.tau/2 * Q + L * (1+Q) / s + (r.tau*Q - (2+2*r.tau)*(Q-P)) ≤
      N - 2*Q + L := by
    have hp := h.potential.2
    rw [r.tau_eq] at hp
    apply le_of_mul_le_mul_left _ hs
    have hm : s * (L * (1+Q) / s) = L * (1+Q) := mul_div_cancel₀ _ hs.ne'
    linarith only [hp, hm, mul_le_mul_of_nonneg_right hd h.q,
      mul_le_mul_of_nonneg_right hd h.p, mul_le_mul_of_nonneg_right h.time
        (show 0 ≤ L by linarith [h.large]), mul_nonneg
          (mul_nonneg hs.le r.tau_pos.le) h.p]
  have hbase := h.virial u.k u.hk b hb hb'
  have he := mul_le_mul_of_nonneg_left (neg_le_abs (i - (N - 2*Q))) (sq_nonneg b)
  have hf := mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb' (n := 2))
    (show 0 ≤ L by linarith [h.large])
  linarith only [he, hf, hbase, mul_le_mul_of_nonneg_left hg (sq_nonneg b),
    congrArg (fun t => t * b ^ 2 * Q) u.hkl]

lemma logder (h : r.Law L s Q P N J D e i v) :
    |v| ≤ u.rates.C * (1+P) * (1+Q+r.al/2*D) := by
  have hp : 0 < 1 + P := by linarith [h.p]
  have hs : 0 < s := by linarith [h.time]
  have hl : 0 ≤ L := by linarith [h.large]
  have he := h.pder (1/(1+P)) (one_div_pos.mpr hp)
  rw [one_div_one_div, show 1/(1+P)*(L*(1+P)^2*(1+Q)) = L*(1+P)*(1+Q) by field_simp] at he
  have hb := div_le_self (mul_nonneg hl (add_nonneg h.q h.p)) h.time
  have hr : Q+P ≤ (1+P)*(1+Q) := by linarith only [mul_nonneg h.p h.q]
  linarith only [he, hb, mul_le_mul_of_nonneg_left hr hl,
    mul_le_mul_of_nonneg_right u.hP (mul_nonneg hp.le (add_nonneg zero_le_one h.q)),
    mul_le_mul_of_nonneg_right u.hP' (mul_nonneg hp.le h.d)]

lemma control (h : r.Law L s Q P N J D e i v) (ht : u.rates.cutoff ≤ s) :
    u.rates.Control s Q P (u.m * J) (r.al/2 * D) e (u.m * i) v := by
  refine ⟨ht,h.q,h.p,mul_nonneg (by have := r.ap; positivity) h.d,?_,?_,?_,u.logder h⟩
  · rw [abs_mul, abs_of_pos u.hm]
    exact (mul_le_mul_of_nonneg_left h.Jsmall u.hm.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right u.hI h.q)
  · apply h.energy.trans
    rw [show -2*(r.al/2*D) = -r.al*D by ring]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right u.hc (add_nonneg zero_le_one h.q)) (sq_nonneg _))
  · intro b hb hb'
    rw [abs_mul, abs_of_pos u.hm, u.hmτ, u.hK]
    linarith only [mul_le_mul_of_nonneg_left (u.virial h ht hb hb') u.hm.le,
      u.hI, mul_le_mul_of_nonneg_right u.hD h.d]

end Tuning
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Tuning
variable {r : Params} {L : ℝ} (u : Tuning r L)

def corrected (Q P J s : ℝ) := u.rates.value s Q P (u.m*J)
def shift (M : ℝ) :=
  u.rates.k * M + u.m * (L * M) + u.rates.offset
def errConst (M : ℝ) := (r.p+1) * u.shift M + L*(M+M)
def jetConst (L M : ℝ) := L*M + L*(1+M)^2*(1+M)
def jetTime (L M : ℝ) := L*(1+M)+L*(M+M)

variable {M s Q P N J D e i v a : ℝ}

lemma near (h : r.Law L s Q P N J D e i v) (hq : Q ≤ M) (hp : P ≤ M) :
    s * |u.corrected Q P J s - (Q-P)| ≤ u.shift M := by
  have hs : 0 < s := by linarith [h.time]
  have hl : 0 ≤ L := by linarith [h.large]
  have hb : |Q-P| ≤ M := abs_le.mpr (by constructor <;> linarith [h.q,h.p])
  have hj : |J|/s ≤ L*M :=
    (div_le_self (abs_nonneg _) h.time).trans
      (h.Jsmall.trans (mul_le_mul_of_nonneg_left hq hl))
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, show s * (u.corrected Q P J s - (Q-P)) =
      u.rates.k * (Q-P) - u.m*(J/s) + u.rates.offset by
        unfold corrected Rates.value; field_simp; ring]
  unfold shift
  apply (abs_add_le _ _).trans
  rw [abs_of_pos u.rates.opos]
  apply add_le_add _ le_rfl
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg u.rates.hk, abs_of_pos u.hm, abs_of_pos hs]
  exact add_le_add (mul_le_mul_of_nonneg_left hb u.rates.hk)
    (mul_le_mul_of_nonneg_left hj u.hm.le)

lemma close (h : r.Law L s Q P N J D e i v) (hq : Q ≤ M) (hp : P ≤ M) :
    |(r.p+1)*Q-N - (r.p+1)*u.corrected Q P J s| ≤ u.errConst M / s ∧
    |N-2*Q - ((r.p-1)*P - 2*u.corrected Q P J s)| ≤ u.errConst M / s := by
  have hs : 0 < s := by linarith [h.time]
  have hl : 0 ≤ L := by linarith [h.large]
  have hd := h.potential.2.trans (mul_le_mul_of_nonneg_left (add_le_add hq hp) hl)
  have hz := mul_nonneg hs.le h.potential.1
  have ht := u.near h hq hp
  have hu : 0 ≤ u.shift M := (mul_nonneg hs.le (abs_nonneg _)).trans ht
  have hv := mul_le_mul_of_nonneg_left ht r.hp'.le
  have hw := mul_le_mul_of_nonneg_right (by linarith [r.hp] : (2:ℝ) ≤ r.p+1) hu
  rw [← mul_assoc, ← abs_of_pos (mul_pos r.hp' hs), ← abs_mul] at hv
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs] at ht
  obtain ⟨hl₁,hu₁⟩ := abs_le.mp ht
  obtain ⟨hl₂,hu₂⟩ := abs_le.mp hv
  unfold errConst
  constructor <;> apply (le_div_iff₀ hs).mpr <;>
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs] <;> apply abs_le.mpr <;>
    constructor <;> linarith only [hd,hz,hl₁,hu₁,hl₂,hu₂,hw]

lemma jet_bound (h : r.Law L s Q P N J D e i v) (hq : Q ≤ M) (hp : P ≤ M)
    {k : ℝ} (hk : 0 < k) :
    2*|J| + |i - (N-2*Q)| + |v| ≤ k * jetConst L M +
      jetTime L M / s + (r.vCoeff k + 1/k) * D := by
  have hs : 0 < s := by linarith [h.time]
  have hl : 0 ≤ L := by linarith [h.large]
  have hq' := h.q
  have hp' := h.p
  have hm := h.q.trans hq
  have h₁ : k*L*Q ≤ k*L*M := by gcongr
  have h₂ : k*(L*(1+P)^2*(1+Q)) ≤ k*(L*(1+M)^2*(1+M)) := by gcongr
  have h₃ : L*(1+Q)/s ≤ L*(1+M)/s := by gcongr
  have h₄ : L*(Q+P)/s ≤ L*(M+M)/s := by gcongr
  unfold jetConst jetTime
  rw [add_div]
  linarith only [h₁,h₂,h₃,h₄,h.virial k hk 1 zero_le_one le_rfl,h.pder k hk]

def diss (r : Params) (k : ℝ) :=
  ((r.p+1) * (r.vCoeff k + 1/k) / (r.al/2) + 2) / (r.p+1)

lemma diss_nonneg {k : ℝ} (hk : 0 < k) : 0 ≤ diss r k := by
  unfold diss
  have := r.vc hk
  have := r.hp'
  have := r.ap
  positivity

lemma sharp (h : r.Law L s Q P N J D e i v) (hq : Q ≤ M) (hp : P ≤ M)
    (ha : a ≤ -(r.al/2 * D)) {k : ℝ} (hk : 0 < k) :
    2 * |J| + |i - ((r.p-1)*P-2*u.corrected Q P J s)| + |(r.p-1)*v-2*a| / 3 ≤
      (r.p+1) * (k * jetConst L M) + ((r.p+1)*jetTime L M + u.errConst M) / s -
      diss r k * ((r.p+1)*a) := by
  let W := (r.p-1)*P-2*u.corrected Q P J s
  have h₁ := (abs_sub_le i (N-2*Q) W).trans
    (add_le_add le_rfl (u.close h hq hp).2)
  have ha' := ha.trans (neg_nonpos.mpr (mul_nonneg
    (div_pos r.ap (by norm_num)).le h.d))
  have h₂ := abs_sub ((r.p-1)*v) (2*a)
  rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr r.hp), abs_of_nonpos ha',
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
  have hv := mul_le_mul_of_nonneg_left (jet_bound h hq hp hk) r.hp'.le
  have hx : 0 ≤ (r.p+1)*(r.vCoeff k + 1/k)/(r.al/2) := by
    have := r.ap
    have := r.vc hk
    have := r.hp'
    positivity
  have he : diss r k * ((r.p+1)*a) =
      (r.p+1)*(r.vCoeff k+1/k)/(r.al/2)*a + 2*a := by
    unfold diss
    rw [← mul_assoc, div_mul_cancel₀ _ r.hp'.ne']
    ring
  have hh := mul_le_mul_of_nonneg_left ha hx
  rw [mul_neg, ← mul_assoc, div_mul_cancel₀ _ (by have := r.ap; positivity : r.al/2 ≠ 0)] at hh
  have ht := mul_nonneg (show 0 ≤ r.p by linarith [r.hp])
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg J)) (abs_nonneg (i-(N-2*Q))))
  rw [he]
  dsimp only [W] at h₁
  simp only [div_eq_mul_inv] at h₁ hv hh ⊢
  linarith only [h₁,h₂,ha',hv,hh,ht,abs_nonneg v,
    mul_nonneg (show 0 ≤ r.p by linarith [r.hp]) (abs_nonneg v)]

end Tuning
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

structure Flow where
  Q : ℝ → ℝ
  P : ℝ → ℝ
  N : ℝ → ℝ
  I : ℝ → ℝ

namespace Flow

def A (w : Flow) (r : Rates) (s : ℝ) := r.value s (w.Q s) (w.P s) (w.I s)
def L (w : Flow) (r : Rates) (s : ℝ) := Real.log (1 + w.P s) / r.C

structure Good (w : Flow) (r : Rates) (S B : ℝ) : Prop where
  init : w.Q S ≤ B
  decay : Tendsto w.P atTop (𝓝 0)
  diff : ∀ s, S ≤ s → ∃ D e i v, r.Control s (w.Q s) (w.P s) (w.I s) D e i v ∧
    HasDerivAt (fun t => w.Q t - w.P t) e s ∧
    HasDerivAt w.I i s ∧ HasDerivAt w.P v s

variable {w : Flow} {r : Rates} {S B s : ℝ}

lemma Good.at_time (h : w.Good r S B) (hs : S ≤ s) :
    ∃ D a i v e, r.Control s (w.Q s) (w.P s) (w.I s) D e i v ∧
      HasDerivAt (w.A r) a s ∧ a ≤ -D ∧ HasDerivAt w.I i s ∧ HasDerivAt w.P v s := by
  obtain ⟨D, e, i, v, hc, he, hi, hv⟩ := h.diff s hs
  have hpos : 0 < s := lt_of_lt_of_le zero_lt_one (r.cut.trans hc.time)
  exact ⟨D, _, i, v, e, hc, Rates.deriv_value hpos he hi, hc.drop, hi, hv⟩

lemma Good.mono (h : w.Good r S B) (hs : S ≤ s) {t : ℝ} (ht : s ≤ t) :
    w.A r t ≤ w.A r s := by
  apply neg_le_neg_iff.mp
  apply compare_on (G := fun u => -w.A r u) ht
  intro x hx
  obtain ⟨D, a, i, v, e, hc, ha, hd, -⟩ := h.at_time (hs.trans hx.1)
  exact ⟨_, ha.neg, by linarith only [hd, hc.dpos]⟩

lemma Good.bounds (h : w.Good r S B) (hs : S ≤ s) : 0 ≤ w.A r s ∧
    w.A r s ≤ 3 * B + r.offset := by
  constructor
  · have hl : Tendsto (fun x => -2 * w.P x) atTop (𝓝 0) := by
      simpa using h.decay.const_mul (-2)
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop s] with x hx
    obtain ⟨D, e, i, v, hc, -⟩ := h.diff x (hs.trans hx)
    exact hc.linear.1.trans (h.mono hs hx)
  · obtain ⟨D, e, i, v, hc, -⟩ := h.diff S le_rfl
    exact (h.mono le_rfl hs).trans (hc.linear.2.1.trans (by linarith only [h.init]))

def cost (r : Rates) (B : ℝ) := r.C + r.offset + 1 + r.k * (3 * B + r.offset)

lemma Good.logtest (h : w.Good r S B) (hs : S + 1 ≤ s) :
    WindowHyp (w.A r) w.I (w.L r) s (r.C + 1) (cost r B) := by
  intro x hx
  have hx' : S ≤ x := by linarith only [hs, hx.1]
  obtain ⟨D, a, i, v, e, hc, ha, hd, hi, hv⟩ := h.at_time hx'
  have hp : 0 < 1 + w.P x := by linarith only [hc.ppos]
  have hl : HasDerivAt (w.L r) (v / (1 + w.P x) / r.C) x :=
    ((hv.const_add 1).log hp.ne').div_const _
  refine ⟨a, i, _, ha, hi, hl, ?_⟩
  intro b hb hb'
  have h1 := hc.virial b hb hb'
  have hb₂ : b ^ 2 ≤ 1 := by nlinarith
  have hb₃ : b ^ 3 ≤ b ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg b)]
  have hxpos := (h.bounds hx').1
  have hxle := (h.bounds hx').2
  have h2 : r.k * (w.Q x - w.P x) ≤ r.k * (3 * B + r.offset) + w.Q x :=
    (hc.linear.2.2.2.2 hxpos).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hxle r.hk) _)
  have h3 : w.L r x ≤ 3 * w.Q x + r.offset := by
    unfold L
    apply (div_le_iff₀ r.pos).mpr
    have ho := add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hc.qpos) r.opos.le
    change 0 ≤ r.value x (w.Q x) (w.P x) (w.I x) at hxpos
    linarith only [Real.log_le_sub_one_of_pos hp, hc.linear.2.2.1, hxpos,
      mul_le_mul_of_nonneg_left r.hC ho]
  have h4 : |v / (1 + w.P x) / r.C| ≤ 1 + w.Q x + D := by
    rw [abs_div, abs_div, abs_of_pos hp, abs_of_pos r.pos]
    apply (div_le_iff₀ r.pos).mpr
    apply (div_le_iff₀ hp).mpr
    linarith only [hc.logder]
  have h5 : b ^ 3 * |v / (1 + w.P x) / r.C| / 3 ≤ 1 + b ^ 2 * w.Q x + D := by
    have h₁ := mul_le_mul_of_nonneg_left h4 (pow_nonneg hb 3)
    have h₂ := mul_le_mul_of_nonneg_right hb₃ hc.qpos
    have h₃ := mul_le_mul_of_nonneg_right (hb₃.trans hb₂) hc.dpos
    linarith only [h₁, h₂, h₃, hb₃, hb₂, hc.dpos, mul_nonneg (sq_nonneg b) hc.qpos]
  have h6 : w.L r x + w.Q x - (4 * r.c * w.Q x - r.k * (w.Q x - w.P x)) ≤
      r.offset + r.k * (3 * B + r.offset) := by
    linarith only [h2, h3, hc.qpos, mul_le_mul_of_nonneg_right r.hc hc.qpos]
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg b)
  have h8 := mul_le_mul_of_nonneg_right hb₂
    (add_nonneg r.opos.le (mul_nonneg r.hk (hxpos.trans hxle)))
  unfold cost
  linarith only [h1, h5, h7, h8, hd, mul_le_mul_of_nonneg_left hd r.pos.le]

def bound (r : Rates) (B : ℝ) :=
  Real.exp ((3 * cost r B + 2 * (r.C + 1) * (3 * B + r.offset)) * r.C)

theorem Good.uniform (h : w.Good r S B) (hs : S + 1 ≤ s) :
    w.P s ≤ bound r B ∧ w.Q s ≤ 4 * (bound r B + 3 * B + 2 * r.offset) := by
  have hb := window_bound (h.logtest hs)
  have hu := (h.bounds (show S ≤ s - 1 by linarith)).2
  have hl := (h.bounds (show S ≤ s + 1 by linarith)).1
  have hz := (h.bounds (show S ≤ s by linarith))
  have hd := mul_le_mul_of_nonneg_left
    (show w.A r (s-1) - w.A r (s+1) ≤ 3 * B + r.offset by linarith)
    (show 0 ≤ r.C + 1 by linarith [r.hC])
  have hv := mul_nonneg (show 0 ≤ r.C + 1 by linarith [r.hC]) (hz.1.trans hz.2)
  have hf : w.L r s ≤ 3 * cost r B + 2 * (r.C + 1) * (3 * B + r.offset) := by
    linarith only [hb, hd, hv]
  obtain ⟨D, e, i, v, hc, -⟩ := h.diff s (by linarith)
  have he : 1 + w.P s ≤ bound r B :=
    (Real.log_le_iff_le_exp (by linarith [hc.ppos])).mp ((div_le_iff₀ r.pos).mp hf)
  have hq : w.Q s ≤ 2 * w.P s + r.offset + w.A r s + w.Q s / 4 :=
    hc.linear.2.2.2.1
  constructor <;> linarith only [he, hq, hz.2, hz.1, r.opos, hc.ppos]

end Flow
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

def gap (p : ℝ) (Q N : ℝ → ℝ) (s : ℝ) := (p + 1) * Q s - N s
def defect (Q N : ℝ → ℝ) (s : ℝ) := N s - 2 * Q s

structure Tail (R B : ℝ → ℝ) (ε L d : ℝ) : Prop where
  lower : ∀ s, L < s → -ε ≤ R s
  order : ∀ s t, L < s → s < t → R t ≤ R s + ε
  balance : ∀ r s t, L < r → r + 1 < s → s + 1 < t →
    |B s| ≤ ε + d * (R r - R t)

theorem Tail.limit {ι : Type*} {l : Filter ι} [l.NeBot] {ε L d : ℝ}
    {R B : ℝ → ℝ} {U V σ : ι → ℝ → ℝ}
    (h : ∀ᶠ n in l, Tail (U n) (V n) ε L d)
    (hs : ∀ s, L < s → Tendsto (fun n => σ n s) l (𝓝 s))
    (hr : ∀ s, L < s → Tendsto (fun n => U n (σ n s)) l (𝓝 (R s)))
    (hb : ∀ s, L < s → Tendsto (fun n => V n (σ n s)) l (𝓝 (B s))) :
    Tail R B ε L d := by
  constructor
  · intro s hLs
    apply ge_of_tendsto (hr s hLs)
    filter_upwards [h, (hs s hLs).eventually (Ioi_mem_nhds hLs)] with n hn hn'
    exact hn.lower _ hn'
  · intro s t hLs hst
    have hLt := hLs.trans hst
    apply le_of_tendsto_of_tendsto (hr t hLt) ((hr s hLs).add_const ε)
    filter_upwards [h, (hs s hLs).eventually (Ioi_mem_nhds hLs),
      (hs s hLs).eventually_lt (hs t hLt) hst] with n hn hl hst'
    exact hn.order _ _ hl hst'
  · intro r s t hLr hrs hst
    have hLs : L < s := by linarith
    have hLt : L < t := by linarith
    apply le_of_tendsto_of_tendsto (hb s hLs).abs
      ((((hr r hLr).sub (hr t hLt)).const_mul d).const_add ε)
    filter_upwards [h, (hs r hLr).eventually (Ioi_mem_nhds hLr),
      ((hs r hLr).add_const 1).eventually_lt (hs s hLs) hrs,
      ((hs s hLs).add_const 1).eventually_lt (hs t hLt) hst] with n hn hl h1 h2
    exact hn.balance _ _ _ hl h1 h2

theorem tail_convergence {R B : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ L d, Tail R B ε L d) :
    ∃ A : ℝ, 0 ≤ A ∧ Tendsto R atTop (𝓝 A) ∧ Tendsto B atTop (𝓝 0) := by
  have hc : CauchySeq R := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨L, d, hL⟩ := h (ε / 3) (by positivity)
    let X := R '' Ioi L
    have hx : X.Nonempty := ⟨R (L + 1), L + 1, show L < L + 1 by linarith, rfl⟩
    have hl : BddBelow X := by
      use -(ε / 3)
      rintro _ ⟨s, hs, rfl⟩
      exact hL.lower s hs
    obtain ⟨_, ⟨s, (hs : L < s), rfl⟩, he⟩ := exists_lt_of_csInf_lt hx
      (show sInf X < sInf X + ε / 3 by linarith)
    have ht (t : ℝ) (ht : s + 1 ≤ t) : sInf X ≤ R t ∧ R t < sInf X + ε := by
      refine ⟨csInf_le hl ⟨t, show L < t by linarith, rfl⟩, ?_⟩
      linarith only [hL.order s t hs (by linarith), hε, he]
    refine ⟨s + 1, fun x hx y hy => ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [(ht x hx).1, (ht x hx).2, (ht y hy).1, (ht y hy).2]
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨A, ?_, hA, ?_⟩
  · by_contra! hneg
    obtain ⟨L, d, hL⟩ := h (-A / 2) (by linarith)
    have hlow : -(-A / 2) ≤ A := ge_of_tendsto hA
      ((eventually_gt_atTop L).mono fun s hs => hL.lower s hs)
    linarith
  · refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨L, d, hL⟩ := h (ε / 2) (by positivity)
    have hm : Tendsto (fun x : ℝ => x - 2) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id)
    have hp : Tendsto (fun x : ℝ => x + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_id
    have hd : Tendsto (fun x => ε / 2 + d * (R (x - 2) - R (x + 2))) atTop
        (𝓝 (ε / 2)) := by
      simpa only [Function.comp_def, sub_self, mul_zero, add_zero] using
        (((hA.comp hm).sub (hA.comp hp)).const_mul d).const_add (ε / 2)
    filter_upwards [eventually_gt_atTop (L + 2),
      hd.eventually (Iio_mem_nhds (show ε / 2 < ε by linarith))] with x hx hx'
    rw [Real.dist_eq, sub_zero]
    exact (hL.balance (x-2) x (x+2) (by linarith) (by linarith) (by linarith)).trans_lt hx'

theorem both_limits {p : ℝ} {Q N : ℝ → ℝ} (hp : 1 < p)
    (h : ∀ ε : ℝ, 0 < ε → ∃ L d, Tail (gap p Q N) (defect Q N) ε L d) :
    ∃ E : ℝ, 0 ≤ E ∧ Tendsto Q atTop (𝓝 ((p + 1) / (p - 1) * E)) ∧
      Tendsto N atTop (𝓝 ((2 * p + 2) / (p - 1) * E)) := by
  obtain ⟨A, ha, hr, hb⟩ := tail_convergence h
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < p + 1 := by linarith
  refine ⟨A / (p + 1), by positivity, ?_, ?_⟩
  · have he : (p + 1) / (p - 1) * (A / (p + 1)) = (A + 0) / (p - 1) := by
      field_simp
      ring
    rw [he]
    apply ((hr.add hb).div_const (p - 1)).congr'
    filter_upwards with s
    dsimp [gap, defect]
    field_simp
    ring
  · have he : (2 * p + 2) / (p - 1) * (A / (p + 1)) =
        (2 * A + (p + 1) * 0) / (p - 1) := by
      field_simp
      ring
    rw [he]
    apply (((hr.const_mul 2).add (hb.const_mul (p + 1))).div_const (p - 1)).congr'
    filter_upwards with s
    dsimp [gap, defect]
    field_simp
    ring

end HamzaZaag

end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

structure Accurate (A J W : ℝ → ℝ) (η d T : ℝ) : Prop where
  cost : 0 ≤ d
  local_est : ∀ x, T < x → ∃ a j f, HasDerivAt A a x ∧ HasDerivAt J j x ∧
    HasDerivAt W f x ∧ 2 * |J x| + |j - W x| + |f| / 3 ≤ η - d * a

variable {A J W R B : ℝ → ℝ} {η d T s : ℝ}

lemma Accurate.center (h : Accurate A J W η d T) (hs : T + 1 < s) :
    |W s| ≤ 3 * η + 2 * d * (A (s - 1) - A (s + 1))
    ∨ A (s - 1) < A (s + 1) := by
  by_cases hlt : A (s - 1) < A (s + 1)
  · exact Or.inr hlt
  left
  have hp : 0 ≤ d * (A (s - 1) - A (s + 1)) :=
    mul_nonneg h.cost (sub_nonneg.mpr (le_of_not_gt hlt))
  have hh (x : ℝ) (hx : x ∈ Icc (s-1) (s+1)) := h.local_est x (by linarith only [hs, hx.1])
  have he {x j f a : ℝ} (hj : 2 * |J x| + |j - W x| + |f| / 3 ≤ η - d * a)
      {b : ℝ} (hb : 0 ≤ b) (h1 : b ≤ 1) :
      2 * b * |J x| + b ^ 2 * |j - W x| + b ^ 3 * |f| / 3 ≤ η - d * a := by
    linarith only [hj, mul_le_mul_of_nonneg_right h1 (abs_nonneg (J x)),
      mul_le_mul_of_nonneg_right (pow_le_one₀ hb h1 (n := 2)) (abs_nonneg (j - W x)),
      mul_le_mul_of_nonneg_right (pow_le_one₀ hb h1 (n := 3)) (abs_nonneg f)]
  apply abs_le.mpr
  constructor
  · have hw : WindowHyp A (fun x => -J x) (fun x => -W x) s d η := by
      intro x hx
      obtain ⟨a, j, f, ha, hj, hf, hle⟩ := hh x hx
      refine ⟨a, -j, -f, ha, hj.neg, hf.neg, ?_⟩
      intro b hb h1
      rw [abs_neg, abs_neg]
      linarith only [he hle hb h1,
        mul_le_mul_of_nonneg_left (le_abs_self (j - W x)) (sq_nonneg b)]
    linarith only [window_bound hw, hp]
  · have hw : WindowHyp A J W s d η := by
      intro x hx
      obtain ⟨a, j, f, ha, hj, hf, hle⟩ := hh x hx
      refine ⟨a, j, f, ha, hj, hf, ?_⟩
      intro b hb h1
      linarith only [he hle hb h1,
        mul_le_mul_of_nonneg_left (neg_le_abs (j - W x)) (sq_nonneg b)]
    linarith only [window_bound hw, hp]

lemma make_tail {t : ℝ} (h : Accurate A J W η d T) (hη : 0 < η)
    (hl : ∀ x, T < x → 0 ≤ A x)
    (hm : ∀ x y, T < x → x ≤ y → A y ≤ A x)
    (ht : ∀ x, t < x → |R x - A x| ≤ η / (1+4*d) ∧ |B x - W x| ≤ η / (1+4*d)) :
    Tail R B (6 * η) (max T t) (2 * d) := by
  let δ := η / (1 + 4 * d)
  have hd := h.cost
  have hpos : 0 < 1 + 4 * d := by linarith
  have hδ : 0 < δ := div_pos hη hpos
  have he : δ * (1 + 4 * d) = η := div_mul_cancel₀ _ hpos.ne'
  have hδη : δ ≤ η := by linarith only [he, mul_nonneg hδ.le hd]
  constructor
  · intro x hx
    obtain ⟨hxT, hxt⟩ := max_lt_iff.mp hx
    linarith only [(abs_le.mp (ht x hxt).1).1, hl x hxT, hδη, hη]
  · intro x y hx hy
    obtain ⟨hxT, hxt⟩ := max_lt_iff.mp hx
    linarith only [(abs_le.mp (ht x hxt).1).1, (abs_le.mp (ht y (hxt.trans hy)).1).2,
      hm _ _ hxT hy.le, hδη, hη]
  · intro x y z hx hy hz
    obtain ⟨hxT, hxt⟩ := max_lt_iff.mp hx
    have hyt : t < y := by linarith
    have hzt : t < z := by linarith
    have hwa := hm (y-1) (y+1) (by linarith) (by linarith)
    have hw := (h.center (show T + 1 < y by linarith)).resolve_right (not_lt.mpr hwa)
    have he' : A (y-1) - A (y+1) ≤ R x - R z + 2 * δ := by
      linarith only [hm x (y-1) hxT (by linarith), hm (y+1) z (by linarith) hz.le,
        (abs_le.mp (ht x hxt).1).1, (abs_le.mp (ht z hzt).1).2]
    have hb := (abs_sub_abs_le_abs_sub (B y) (W y)).trans (ht y hyt).2
    linarith only [hw, hb, mul_le_mul_of_nonneg_left he' hd, he, hη]

end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

structure Schedule where
  start : ℝ
  bound : ℝ
  time : ℝ → ℝ
  cost : ℝ → ℝ
  delayed : ∀ ε, 0 < ε → start ≤ time ε
  pos : 0 ≤ bound

structure Fits (p : ℝ) (c : Schedule) (Q N : ℝ → ℝ) : Prop where
  size : ∀ s, c.start ≤ s → Q s ≤ c.bound ∧ N s ≤ c.bound
  tail : ∀ ε, 0 < ε → Tail (gap p Q N) (defect Q N) ε (c.time ε) (c.cost ε)

theorem Fits.limit {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ} {c : Schedule}
    {Q N : ℝ → ℝ} {U V σ : ι → ℝ → ℝ}
    (h : ∀ᶠ n in l, Fits p c (U n) (V n))
    (hs : ∀ s, c.start ≤ s → Tendsto (fun n => σ n s) l (𝓝 s))
    (he : ∀ s, c.start ≤ s → ∀ᶠ n in l, c.start ≤ σ n s)
    (hq : ∀ s, c.start ≤ s → Tendsto (fun n => U n (σ n s)) l (𝓝 (Q s)))
    (hn : ∀ s, c.start ≤ s → Tendsto (fun n => V n (σ n s)) l (𝓝 (N s))) :
    Fits p c Q N := by
  constructor
  · intro s ht
    have hh := (h.and (he s ht)).mono (fun n h' => h'.1.size _ h'.2)
    exact ⟨le_of_tendsto (hq s ht) (hh.mono fun _ h' => h'.1),
      le_of_tendsto (hn s ht) (hh.mono fun _ h' => h'.2)⟩
  · intro ε hε
    have ht (x) (hx : c.time ε < x) := (c.delayed ε hε).trans hx.le
    apply Tail.limit (σ := σ) (U := fun i => gap p (U i) (V i)) (V := fun i => defect (U i) (V i))
      (h.mono fun i hi => hi.tail ε hε) (fun x hx => hs x (ht x hx))
    · exact fun x hx => ((hq x (ht x hx)).const_mul (p+1)).sub (hn x (ht x hx))
    · exact fun x hx => (hn x (ht x hx)).sub ((hq x (ht x hx)).const_mul 2)

theorem Fits.limits {p : ℝ} {c : Schedule} {Q N : ℝ → ℝ} (hf : Fits p c Q N) (hp : 1 < p) :
    ∃ E : ℝ, 0 ≤ E ∧ Tendsto Q atTop (𝓝 ((p + 1) / (p - 1) * E)) ∧
      Tendsto N atTop (𝓝 ((2 * p + 2) / (p - 1) * E)) :=
  both_limits hp (fun ε hε => ⟨_, _, hf.tail ε hε⟩)

namespace Tuning
variable {r : Params} {L : ℝ} (u : Tuning r L)

structure Regular (S B : ℝ) (w : Flow) : Prop where
  time : u.rates.cutoff ≤ S
  init : w.Q S ≤ B
  decay : Tendsto w.P atTop (𝓝 0)
  diff : ∀ s, S ≤ s → ∃ D e i v, r.Law L s (w.Q s) (w.P s) (w.N s) (w.I s) D e i v ∧
    HasDerivAt (fun t => w.Q t - w.P t) e s ∧
    HasDerivAt w.I i s ∧ HasDerivAt w.P v s

def scaled (w : Flow) : Flow := ⟨w.Q,w.P,w.N,fun s => u.m*w.I s⟩
def A (w : Flow) (s : ℝ) := u.corrected (w.Q s) (w.P s) (w.I s) s
def R (w : Flow) (s : ℝ) := (r.p + 1)*u.A w s
def W (w : Flow) (s : ℝ) := (r.p - 1)*w.P s - 2*u.A w s
def M (B : ℝ) := max (Flow.bound u.rates B)
  (4*(Flow.bound u.rates B + 3*B + 2*u.rates.offset))

variable {u} {w : Flow} {S B s : ℝ}
lemma Regular.good (h : u.Regular S B w) : (u.scaled w).Good u.rates S B := by
  refine ⟨h.init,h.decay,?_⟩
  intro x hx
  obtain ⟨D,e,i,v,hl,he,hi,hv⟩ := h.diff x hx
  exact ⟨_,_,_,_,u.control hl (h.time.trans hx),he,hi.const_mul _,hv⟩

lemma Regular.size (h : u.Regular S B w) (hs : S+1 ≤ s) :
    w.Q s ≤ u.M B ∧ w.P s ≤ u.M B := by
  have hh := h.good.uniform hs
  exact ⟨hh.2.trans (le_max_right _ _),hh.1.trans (le_max_left _ _)⟩

lemma Regular.close (h : u.Regular S B w) (hs : S+1 ≤ s) :
    |gap r.p w.Q w.N s - u.R w s| ≤ u.errConst (u.M B) / s ∧
    |defect w.Q w.N s - u.W w s| ≤ u.errConst (u.M B) / s := by
  obtain ⟨D,e,i,v,hl,-⟩ := h.diff s (by linarith)
  exact u.close hl (h.size hs).1 (h.size hs).2

lemma Regular.accurate (h : u.Regular S B w) {k T η : ℝ} (hk : 0 < k) (ht : S+1 ≤ T)
    (hk' : (r.p+1) * (k * jetConst L (u.M B)) ≤ η / 2)
    (ht' : ∀ x : ℝ, T < x →
      ((r.p+1)*jetTime L (u.M B) + u.errConst (u.M B)) / x ≤ η / 2) :
    Accurate (u.R w) w.I (u.W w) η (diss r k) T := by
  refine ⟨diss_nonneg hk, ?_⟩
  intro x hx
  have hs : S+1 ≤ x := ht.trans hx.le
  have ht₀ : S ≤ x := by linarith
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one (u.rates.cut.trans (h.time.trans ht₀))
  obtain ⟨D,e,i,v,hl,he,hi,hv⟩ := h.diff x ht₀
  have hd := (u.control hl (h.time.trans ht₀)).drop
  have hd' : HasDerivAt (u.A w)
      (u.rates.slope x (w.Q x) (w.P x) (u.m*w.I x) e (u.m*i)) x :=
    Rates.deriv_value hp he (hi.const_mul _)
  refine ⟨_,i,_,hd'.const_mul (r.p+1),hi,(hv.const_mul (r.p-1)).sub
    (hd'.const_mul 2),?_⟩
  apply (u.sharp hl (h.size hs).1 (h.size hs).2 hd hk).trans
  linarith only [hk', ht' x hx]

lemma uniform_tail (u : Tuning r L) (B start : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T d, start ≤ T ∧ ∀ S w, S+1 ≤ start → u.Regular S B w →
      Tail (gap r.p w.Q w.N) (defect w.Q w.N) ε T d := by
  let η := ε/6
  have hη : 0 < η := by unfold η; positivity
  have hhalf : 0 < η/2 := by positivity
  obtain ⟨k,hk,hk'⟩ : ∃ k : ℝ, 0 < k ∧ (r.p+1)*(k*jetConst L (u.M B)) ≤ η / 2 := by
    have ht : Tendsto (fun x : ℝ => (r.p+1)*(x * jetConst L (u.M B))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (jetConst L (u.M B))).const_mul (r.p+1)
    obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (ht.eventually (gt_mem_nhds hhalf))).exists
    exact ⟨x,hx,hx'.le⟩
  have dh := diss_nonneg (r := r) hk
  have hδ : 0 < η / (1 + 4 * diss r k) := by positivity
  have small (a b : ℝ) (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, a / x ≤ b :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (ge_mem_nhds hb)
  obtain ⟨T,ht⟩ := (((eventually_ge_atTop start).and
    (small ((r.p+1)*jetTime L (u.M B) + u.errConst (u.M B)) _ hhalf)).and
    (small (u.errConst (u.M B)) _ hδ)).exists_forall_of_atTop
  refine ⟨T,2*diss r k,(ht T le_rfl).1.1,?_⟩
  intro S w hs h
  have hh := h.accurate hk (hs.trans (ht T le_rfl).1.1) hk' (fun x hx => (ht x hx.le).1.2)
  have hh' := make_tail (R := gap r.p w.Q w.N) (B := defect w.Q w.N) (t := T) hh hη
    (fun x hx => mul_nonneg r.hp'.le
      (h.good.bounds (show S ≤ x by linarith [(ht x hx.le).1.1])).1)
    (fun x y hx hy => mul_le_mul_of_nonneg_left
      (h.good.mono (show S ≤ x by linarith [(ht x hx.le).1.1]) hy) r.hp'.le)
    (fun x hx => by
      have hc := h.close (hs.trans (ht x hx.le).1.1)
      exact ⟨hc.1.trans (ht x hx.le).2,hc.2.trans (ht x hx.le).2⟩)
  rwa [max_self, show 6*η = ε by unfold η; ring] at hh'

theorem schedule (u : Tuning r L) (B start : ℝ) :
    ∃ c : Schedule, c.start = start ∧ ∀ S w, S+1 ≤ start →
      u.Regular S B w → Fits r.p c w.Q w.N := by
  choose! T d ht using (fun ε hε => u.uniform_tail B start (ε := ε) hε)
  let M := max 0 (max (u.M B) ((r.p+1)*u.M B))
  let c : Schedule := ⟨start,M,T,d,fun ε hε => (ht ε hε).1,le_max_left _ _⟩
  refine ⟨c,rfl,?_⟩
  intro S w hs h
  refine ⟨?_, fun ε hε => (ht ε hε).2 S w hs h⟩
  intro x hx
  obtain ⟨hq,hp⟩ := h.size (hs.trans hx)
  obtain ⟨D,e,i,v,hl,-⟩ := h.diff x (show S ≤ x by linarith [hs.trans hx])
  exact ⟨hq.trans ((le_max_left _ _).trans (le_max_right _ _)),
    ((sub_nonneg.mp hl.potential.1).trans (mul_le_mul_of_nonneg_left hp r.hp'.le)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩
end Tuning
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

lemma fixed_deriv {a b x : ℝ} {F G : ℝ → ℝ → ℝ} {u v : ℝ}
    (hu : u < x) (hv : x < v)
    (hf : ∀ s ∈ Icc u v, Continuous (F s))
    (hg : ∀ s ∈ Icc u v, Continuous (G s))
    (hc : ContinuousOn (Function.uncurry G) (Icc u v ×ˢ uIcc a b))
    (hd : ∀ s ∈ Icc u v, ∀ y : ℝ, HasDerivAt (fun t => F t y) (G s y) s) :
    HasDerivAt (fun t => ∫ y in a..b, F t y) (∫ y in a..b, G x y) x := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hc
  have he := Icc_mem_nhds hu hv
  have hx := mem_of_mem_nhds he
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) he
    (Eventually.mono he (fun t ht => (hf t ht).aestronglyMeasurable))
    ((hf x hx).intervalIntegrable a b) (hg x hx).aestronglyMeasurable
    (Eventually.of_forall (fun y hy t ht => hC (t,y) ⟨ht,uIoc_subset_uIcc hy⟩))
    intervalIntegrable_const
    (Eventually.of_forall (fun y _ t ht => hd t ht y))).2

lemma fixed_deriv_global {F G : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ x y, HasDerivAt (fun z => F z y) (G x y) x) (a b x : ℝ) :
    HasDerivAt (fun t => ∫ y in a..b, F t y) (∫ y in a..b, G x y) x :=
  fixed_deriv (u := x-1) (v := x+1) (by linarith) (by linarith)
    (fun _ _ => hf.comp (continuous_const.prodMk continuous_id))
    (fun _ _ => hg.comp (continuous_const.prodMk continuous_id))
    hg.continuousOn (fun s _ y => hd s y)

lemma moving_cont {X : Type*} [TopologicalSpace X] {F : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => ∫ y in a x..b x, F x y) := by
  let g := fun x y => F x ((b x - a x)*y + a x)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp (continuous_fst.prodMk ((((hb.sub ha).comp continuous_fst).mul
      continuous_snd).add (ha.comp continuous_fst)))
  have hi := (hb.sub ha).mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hg 0 1)
  convert hi using 1
  funext x
  simp only [Pi.mul_apply,Pi.sub_apply,g,intervalIntegral.mul_integral_comp_mul_add,
    mul_zero,zero_add,mul_one,sub_add_cancel]

lemma zero_product_deriv {f g : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x)
    (hz : f x = 0) (hg : ContinuousAt g x) :
    HasDerivAt (fun t => f t * g t) (d * g x) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have ht : Tendsto (fun t : ℝ => x + t) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [add_zero, id_eq] using
      (tendsto_id.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_add x
  simpa only [hz, zero_mul, sub_zero, smul_eq_mul, Function.comp_def, mul_assoc] using
    hf.mul (hg.tendsto.comp ht)

lemma moving_deriv {F G : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ x y, HasDerivAt (fun z => F z y) (G x y) x)
    {q t : ℝ → ℝ} {x q' t' : ℝ}
    (hq : HasDerivAt q q' x) (ht : HasDerivAt t t' x) :
    HasDerivAt (fun z => ∫ y in (0:ℝ)..t z, F (q z) y)
      ((∫ y in (0:ℝ)..t x, G (q x) y) * q' + t' * F (q x) (t x)) x := by
  let H := fun (p : ℝ × ℝ) (y : ℝ) => F p.1 ((p.2 - t x)*y + t x)
  let J := fun p : ℝ × ℝ => ∫ y in (0:ℝ)..1, H p y
  have hc : Continuous J := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hf.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ =>
      (z.1.1,(z.1.2-t x)*z.2+t x)) by fun_prop)
  have hJ : J (q x,t x) = F (q x) (t x) := by
    simp [J,H,intervalIntegral.integral_const]
  have h₁ := (fixed_deriv_global hf hg hd 0 (t x) (q x)).comp x hq
  have h₂ := zero_product_deriv (ht.sub_const (t x)) (sub_self _) (g := fun z => J (q z,t z))
    (hc.continuousAt.comp (hq.continuousAt.prodMk_nhds ht.continuousAt))
  rw [hJ] at h₂
  have he := h₁.add h₂
  refine he.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  have hfc : Continuous (F (q z)) := hf.comp (continuous_const.prodMk continuous_id)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hfc.intervalIntegrable (μ := volume) 0 (t x)) (hfc.intervalIntegrable (μ := volume) (t x) (t z))
  simp only [Pi.add_apply, Function.comp_apply,J,H, intervalIntegral.mul_integral_comp_mul_add,
    mul_zero,zero_add,mul_one,sub_add_cancel]
  exact hsplit.symm

end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

structure Field where
  u : ℝ × ℝ → ℝ
  x : ℝ × ℝ → ℝ
  t : ℝ × ℝ → ℝ

def actual (r : Params) (D : CauchyData) (u : ℝ × ℝ → ℝ) : Field :=
  ⟨u,fun z => (solutionDerivatives r.p r.a D u z.1 z.2).1,
    fun z => (solutionDerivatives r.p r.a D u z.1 z.2).2⟩

def lineInt (F : ℝ × ℝ → ℝ) (b : ℝ) (z : ℝ × ℝ) :=
  ∫ y in (0:ℝ)..z.2, F (z.1 + b*(z.2-y),y)

def coneInt (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  ∫ τ in (0:ℝ)..z.2, ∫ y in (z.1 - (z.2-τ))..(z.1 + (z.2-τ)), F (y,τ)

def linearSol (D : CauchyData) (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  (D.position (z.1-z.2) + D.position (z.1+z.2)) / 2 +
  (∫ x in (z.1-z.2)..(z.1+z.2), D.velocity x) / 2 + coneInt F z / 2

def characteristic (D : CauchyData) (F : ℝ × ℝ → ℝ) (b : ℝ) (z : ℝ × ℝ) :=
  (D.spatialDerivative (z.1+b*z.2) + b*D.velocity (z.1+b*z.2) + b*lineInt F b z) / 2

def linearField (D : CauchyData) (F : ℝ × ℝ → ℝ) : Field :=
  ⟨linearSol D F, fun z => characteristic D F (-1) z + characteristic D F 1 z,
    fun z => characteristic D F 1 z - characteristic D F (-1) z⟩

lemma actual_eq {r : Params} {D : CauchyData} {u : ℝ × ℝ → ℝ} {T : ℝ → ℝ}
    (h : Solves r.p r.a D T u) (z : ℝ × ℝ) (hz : z ∈ influenceDomain T) :
    let U := actual r D u
    let V := linearField D (r.fn ∘ u)
    U.u z = V.u z ∧ U.x z = V.x z ∧ U.t z = V.t z := by
  refine ⟨h.2.2.2 _ _ hz.1 hz.2, ?_, ?_⟩ <;>
    simp only [actual,linearField,characteristic,lineInt,solutionDerivatives,Params.fn,
      Function.comp_apply,one_mul,neg_mul,sub_eq_add_neg] <;> ring

def Along (f fx ft : ℝ × ℝ → ℝ) : Prop :=
  ∀ {x t : ℝ → ℝ} {s a b : ℝ}, HasDerivAt x a s → HasDerivAt t b s →
    HasDerivAt (fun y => f (x y,t y)) (fx (x s,t s)*a+ft (x s,t s)*b) s

structure Smooth (U : Field) (F : ℝ × ℝ → ℝ) where
  xx : ℝ × ℝ → ℝ
  xt : ℝ × ℝ → ℝ
  cu : Continuous U.u
  cx : Continuous U.x
  ct : Continuous U.t
  cxx : Continuous xx
  cxt : Continuous xt
  cf : Continuous F
  du : Along U.u U.x U.t
  dx : Along U.x xx xt
  dt : Along U.t xt (fun z => xx z + F z)

structure Nice (D : CauchyData) (F : ℝ × ℝ → ℝ) where
  g : ℝ → ℝ
  h : ℝ → ℝ
  G : ℝ × ℝ → ℝ
  cg : Continuous g
  ch : Continuous h
  cG : Continuous G
  cF : Continuous F
  pos : ∀ x, HasDerivAt D.position (D.spatialDerivative x) x
  der : ∀ x, HasDerivAt D.spatialDerivative (g x) x
  vel : ∀ x, HasDerivAt D.velocity (h x) x
  frc : ∀ x t, HasDerivAt (fun y => F (y,t)) (G (x,t)) x

lemma line_cont {F : ℝ × ℝ → ℝ} (hF : Continuous F) (b : ℝ) : Continuous (lineInt F b) := by
  apply moving_cont (F := fun z : ℝ × ℝ => fun y => F (z.1+b*(z.2-y),y))
    _ continuous_const continuous_snd
  unfold Function.uncurry
  apply hF.comp
  fun_prop

def primitive (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := ∫ x in (0:ℝ)..z.1, F (x,z.2)

lemma primitive_cont {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Continuous (primitive F) := by
  apply moving_cont (F := fun z : ℝ × ℝ => fun x => F (x,z.2)) _ continuous_const continuous_fst
  unfold Function.uncurry
  apply hF.comp
  fun_prop

lemma primitive_dx {F : ℝ × ℝ → ℝ} (hF : Continuous F) (x t : ℝ) :
    HasDerivAt (fun y => primitive F (y,t)) (F (x,t)) x := by
  have hc : Continuous (fun y => F (y,t)) := hF.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma line_deriv {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x t, HasDerivAt (fun y => F (y,t)) (G (x,t)) x) (b : ℝ)
    {x t : ℝ → ℝ} {s a c : ℝ} (hx : HasDerivAt x a s) (ht : HasDerivAt t c s) :
    HasDerivAt (fun j => lineInt F b (x j,t j))
      (lineInt G b (x s,t s) * (a+b*c) + c*F (x s,t s)) s := by
  let U := fun (z τ : ℝ) => F (z-b*τ,τ)
  let V := fun (z τ : ℝ) => G (z-b*τ,τ)
  have hU : Continuous (Function.uncurry U) := by unfold U Function.uncurry; apply hF.comp; fun_prop
  have hV : Continuous (Function.uncurry V) := by unfold V Function.uncurry; apply hG.comp; fun_prop
  have hd : ∀ z τ, HasDerivAt (fun l => U l τ) (V z τ) z := by
    intro z τ
    simpa only [Function.comp_def,mul_one] using
      (h (z-b*τ) τ).comp z ((hasDerivAt_id' z).sub_const (b*τ))
  have he := moving_deriv hU hV hd (hx.add (ht.const_mul b)) ht
  have eq (x t y : ℝ) : x + b*t - b*y = x + b*(t-y) := by ring
  simp only [Pi.add_apply, U,V,eq,sub_self,mul_zero,add_zero] at he
  exact he

lemma cone_eq {F : ℝ × ℝ → ℝ} (hF : Continuous F) (z : ℝ × ℝ) :
    coneInt F z = lineInt (primitive F) 1 z - lineInt (primitive F) (-1) z := by
  have hl (b : ℝ) : Continuous (fun τ => primitive F (z.1+b*(z.2-τ),τ)) :=
    (primitive_cont hF).comp (by fun_prop)
  unfold lineInt coneInt
  rw [← intervalIntegral.integral_sub ((hl 1).intervalIntegrable _ _) ((hl (-1)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro τ hτ
  have hc : Continuous (fun y => F (y,τ)) := hF.comp (continuous_id.prodMk continuous_const)
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (z.1-(z.2-τ)))
    (hc.intervalIntegrable (μ := volume) (z.1-(z.2-τ)) (z.1+(z.2-τ)))
  simp only [primitive, one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq' ha

namespace Nice
variable {D : CauchyData} {F : ℝ × ℝ → ℝ} (h : Nice D F)

include h in
lemma pos_cont : Continuous D.position := continuous_iff_continuousAt.mpr fun x => (h.pos x).continuousAt
include h in
lemma der_cont : Continuous D.spatialDerivative :=
  continuous_iff_continuousAt.mpr fun x => (h.der x).continuousAt
include h in
lemma vel_cont : Continuous D.velocity := continuous_iff_continuousAt.mpr fun x => (h.vel x).continuousAt

def B (b : ℝ) (z : ℝ × ℝ) :=
  (h.g (z.1+b*z.2)+b*h.h (z.1+b*z.2)+b*lineInt h.G b z)/2

lemma cB (b : ℝ) : Continuous (h.B b) := by
  have := h.cg
  have := h.ch
  have := line_cont h.cG b
  unfold B
  fun_prop

include h in
lemma char_cont (b : ℝ) : Continuous (characteristic D F b) := by
  have := h.der_cont
  have := h.vel_cont
  have := line_cont h.cF b
  unfold characteristic
  fun_prop

lemma char_deriv (d : ℝ) {x t : ℝ → ℝ} {s a b : ℝ}
    (hx : HasDerivAt x a s) (ht : HasDerivAt t b s) :
    HasDerivAt (fun j => characteristic D F d (x j,t j))
      (h.B d (x s,t s)*(a+d*b)+d*b*F (x s,t s)/2) s := by
  have hc := hx.add (ht.const_mul d)
  have h₁ := (h.der _).comp s hc
  have h₂ := (h.vel _).comp s hc
  have h₃ := line_deriv h.cF h.cG h.frc d hx ht
  convert ((h₁.add (h₂.const_mul d)).add (h₃.const_mul d)).div_const 2 using 1 <;> try rfl
  simp only [B,Pi.add_apply]
  ring

end Nice
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

lemma primitive_diff {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    (∫ y in a..b, f y) = (∫ y in (0:ℝ)..b, f y) - ∫ y in (0:ℝ)..a, f y :=
  eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b))

lemma interval_deriv {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ → ℝ} {x a b : ℝ}
    (hp : HasDerivAt p a x) (hq : HasDerivAt q b x) :
    HasDerivAt (fun t => ∫ y in p t..q t, f y) (f (q x)*b-f (p x)*a) x := by
  have h (c : ℝ) := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 c)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  exact (((h _).comp x hq).sub ((h _).comp x hp)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => primitive_diff hf _ _)

namespace Nice
variable {D : CauchyData} {F : ℝ × ℝ → ℝ} (h : Nice D F)

include h in
lemma linear_cont : Continuous (linearSol D F) := by
  have hu := h.pos_cont
  have hv : Continuous (fun z : ℝ × ℝ =>
      ∫ x in (z.1-z.2)..(z.1+z.2), D.velocity x) :=
    moving_cont (F := fun (_ : ℝ × ℝ) x => D.velocity x) (h.vel_cont.comp continuous_snd)
      (continuous_fst.sub continuous_snd) (continuous_fst.add continuous_snd)
  have hc : Continuous (coneInt F) := by
    rw [show coneInt F = fun z => lineInt (primitive F) 1 z -
      lineInt (primitive F) (-1) z from funext (cone_eq h.cF)]
    exact (line_cont (primitive_cont h.cF) _).sub (line_cont (primitive_cont h.cF) _)
  exact (((hu.comp (continuous_fst.sub continuous_snd)).add
    (hu.comp (continuous_fst.add continuous_snd))).div_const 2).add (hv.div_const 2)
    |>.add (hc.div_const 2)

include h in
lemma along_u : Along (linearSol D F) (linearField D F).x (linearField D F).t := by
  intro x t s a b hx ht
  have hl := (h.pos _).comp s (hx.sub ht)
  have hr := (h.pos _).comp s (hx.add ht)
  have hv := interval_deriv h.vel_cont (hx.sub ht) (hx.add ht)
  have hd (c : ℝ) := line_deriv (primitive_cont h.cF) h.cF (primitive_dx h.cF) c hx ht
  have hc : HasDerivAt (fun j => coneInt F (x j,t j))
      ((lineInt F 1 (x s,t s)*(a+1*b)+b*primitive F (x s,t s)) -
       (lineInt F (-1) (x s,t s)*(a+ -1*b)+b*primitive F (x s,t s))) s :=
    ((hd 1).sub (hd (-1))).congr_of_eventuallyEq
      (Eventually.of_forall fun j => cone_eq h.cF _)
  convert ((((hl.add hr).div_const 2).add (hv.div_const 2)).add (hc.div_const 2)) using 1 <;>
    try rfl
  simp only [linearField,characteristic,Pi.add_apply,Pi.sub_apply,one_mul,neg_one_mul,
    ← sub_eq_add_neg]
  ring

def smooth : Smooth (linearField D F) F where
  xx := fun z => h.B (-1) z + h.B 1 z
  xt := fun z => h.B 1 z - h.B (-1) z
  cu := h.linear_cont
  cx := (h.char_cont _).add (h.char_cont _)
  ct := (h.char_cont _).sub (h.char_cont _)
  cxx := (h.cB _).add (h.cB _)
  cxt := (h.cB _).sub (h.cB _)
  cf := h.cF
  du := h.along_u
  dx := by
    intro x t s a b hx ht
    convert (h.char_deriv (-1) hx ht).add (h.char_deriv 1 hx ht) using 1 <;> try rfl
    ring
  dt := by
    intro x t s a b hx ht
    convert (h.char_deriv 1 hx ht).sub (h.char_deriv (-1) hx ht) using 1 <;> try rfl
    ring

end Nice

lemma initial_field (D : CauchyData) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    (linearField D F).u (x,0) = D.position x ∧
    (linearField D F).x (x,0) = D.spatialDerivative x ∧
    (linearField D F).t (x,0) = D.velocity x := by
  simp [linearField,linearSol,coneInt,characteristic,lineInt]
  <;> constructor <;> first | ring | constructor <;> ring

end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

def rad (s : ℝ) := Real.exp (-s)
def point (o T s y : ℝ) := (o + y * rad s, T - rad s)
lemma rad_pos (s : ℝ) : 0 < rad s := Real.exp_pos _
lemma rad_deriv (s : ℝ) : HasDerivAt rad (-rad s) s := by
  convert (hasDerivAt_id' s).neg.exp using 1 <;> first | rfl | simp [rad]

namespace Field

variable (U : Field) (r : Params) (o T s y : ℝ)
def W := U.u (point o T s y) / r.phi s
def H := rad s * U.x (point o T s y) / r.phi s
def K := rad s * U.t (point o T s y) / r.phi s
def V := U.K r o T s y - y * U.H r o T s y - r.mu s * U.W r o T s y

def Qdensity := ((g y * U.H r o T s y ^ 2 + U.V r o T s y ^ 2 +
  r.massCoeff * U.W r o T s y ^ 2) / 2) * r.rho y
def Ndensity := r.N s (U.W r o T s y) * r.rho y
def Q := ∫ x in Y, U.Qdensity r o T s x
def N := ∫ x in Y, U.Ndensity r o T s x

lemma actual_state (D : CauchyData) (u : Solution) :
    let A := actual r D u
    similarityState r.p r.a D u o T s y =
      (A.W r o T s y,A.H r o T s y,A.V r o T s y) := by
  simp only [similarityState,W,H,V,K,rad,point,actual,Params.mu,Params.al,Params.be,Params.phi, div_mul_eq_div_div]
  congr 2
  <;> ring

lemma actual_Q (D : CauchyData) (u : Solution) :
    quadraticDensity r.p (1/2) ((r.p+1)/(r.p-1)^2) (similarityState r.p r.a D u o T s y) y =
    (actual r D u).Qdensity r o T s y := by
  rw [actual_state, ← r.mass_eq]
  unfold Qdensity quadraticDensity Params.rho similarityWeight Params.al g
  ring

lemma actual_N (D : CauchyData) (u : Solution) (hs : 0 < s) :
    nonlinearDensity r.p r.a s (similarityState r.p r.a D u o T s y).1 y =
    (actual r D u).Ndensity r o T s y := by
  rw [actual_state, r.density_eq hs]
  rfl

end Field

namespace Params
lemma mu_deriv (r : Params) {s : ℝ} (hs : 0 < s) : HasDerivAt r.mu (-r.be/s^2) s := by
  unfold mu
  convert (((hasDerivAt_const s r.be).div (hasDerivAt_id' s) hs.ne').const_add r.al) using 1 <;>
    first | rfl | simp
end Params

namespace Smooth
variable {U : Field} {F : ℝ × ℝ → ℝ} (a : Smooth U F) (r : Params) (o T : ℝ)

def hy (s y : ℝ) := rad s ^ 2 * a.xx (point o T s y) / r.phi s
def ky (s y : ℝ) := rad s ^ 2 * a.xt (point o T s y) / r.phi s
def vy (s y : ℝ) :=
  a.ky r o T s y - y * a.hy r o T s y - (1 + r.mu s) * U.H r o T s y

def acc (s y : ℝ) :=
  g y * a.hy r o T s y - 2 * (1 + r.mu s) * y * U.H r o T s y -
    2 * y * a.vy r o T s y - (2 * r.mu s + 1) * U.V r o T s y -
    (r.mu s * (1+r.mu s) - r.be/s^2) * U.W r o T s y +
    rad s ^ 2 / r.phi s * F (point o T s y)

variable (s y : ℝ)

include a in
lemma w_y : HasDerivAt (U.W r o T s) (U.H r o T s y) y := by
  have hx := ((hasDerivAt_id' y).mul_const (rad s)).const_add o
  have ht := hasDerivAt_const y (T-rad s)
  convert (a.du hx ht).div_const (r.phi s) using 1 <;> try rfl
  unfold Field.H point
  ring

lemma h_y : HasDerivAt (U.H r o T s) (a.hy r o T s y) y := by
  have hx := ((hasDerivAt_id' y).mul_const (rad s)).const_add o
  have ht := hasDerivAt_const y (T-rad s)
  convert ((a.dx hx ht).const_mul (rad s)).div_const (r.phi s) using 1 <;> try rfl
  unfold hy point
  ring

lemma k_y : HasDerivAt (U.K r o T s) (a.ky r o T s y) y := by
  have hx := ((hasDerivAt_id' y).mul_const (rad s)).const_add o
  have ht := hasDerivAt_const y (T-rad s)
  convert ((a.dt hx ht).const_mul (rad s)).div_const (r.phi s) using 1 <;> try rfl
  unfold ky point
  ring

lemma v_y : HasDerivAt (U.V r o T s) (a.vy r o T s y) y := by
  have hh := ((a.k_y r o T s y).sub ((hasDerivAt_id' y).mul (a.h_y r o T s y))).sub
    ((a.w_y r o T s y).const_mul (r.mu s))
  convert hh using 1 <;> try rfl
  unfold vy
  ring

include a in
lemma w_s (hs : 0 < s) :
    HasDerivAt (fun t => U.W r o T t y) (U.V r o T s y) s := by
  have hx := ((rad_deriv s).const_mul y).const_add o
  have ht := (rad_deriv s).const_sub T
  have hp := r.phi_pos hs
  convert (a.du hx ht).div (r.phi_deriv hs) hp.ne' using 1 <;> try rfl
  unfold Field.V Field.H Field.K Field.W point
  field_simp
  <;> ring

lemma h_s (hs : 0 < s) :
    HasDerivAt (fun t => U.H r o T t y) (a.vy r o T s y) s := by
  have hx := ((rad_deriv s).const_mul y).const_add o
  have ht := (rad_deriv s).const_sub T
  have hp := r.phi_pos hs
  convert ((rad_deriv s).mul (a.dx hx ht)).div (r.phi_deriv hs) hp.ne' using 1 <;> try rfl
  simp only [vy,ky,hy,Field.H,point,Pi.mul_apply]
  field_simp
  <;> ring

lemma k_s (hs : 0 < s) :
    HasDerivAt (fun t => U.K r o T t y)
      (a.hy r o T s y - y * a.ky r o T s y +
        rad s ^ 2 / r.phi s * F (point o T s y) - (1+r.mu s)*U.K r o T s y) s := by
  have hx := ((rad_deriv s).const_mul y).const_add o
  have ht := (rad_deriv s).const_sub T
  have hp := r.phi_pos hs
  convert ((rad_deriv s).mul (a.dt hx ht)).div (r.phi_deriv hs) hp.ne' using 1 <;> try rfl
  simp only [ky,hy,Field.K,point,Pi.mul_apply]
  field_simp
  <;> ring

lemma v_s (hs : 0 < s) :
    HasDerivAt (fun t => U.V r o T t y) (a.acc r o T s y) s := by
  have hh := ((a.k_s r o T s y hs).sub ((a.h_s r o T s y hs).const_mul y)).sub
    ((r.mu_deriv hs).mul (a.w_s r o T s y hs))
  convert hh using 1 <;> try rfl
  simp only [acc,vy,Field.V,g,div_eq_mul_inv]
  ring

def slice (s : ℝ) : Slice where
  w := U.W r o T s
  h := U.H r o T s
  v := U.V r o T s
  cw := continuous_iff_continuousAt.mpr (fun y => (a.w_y r o T s y).continuousAt)
  ch := continuous_iff_continuousAt.mpr (fun y => (a.h_y r o T s y).continuousAt)
  cv := continuous_iff_continuousAt.mpr (fun y => (a.v_y r o T s y).continuousAt)
  dw := fun y _ => a.w_y r o T s y

def motion (s : ℝ) : Motion (a.slice r o T s) where
  h' := a.hy r o T s
  v' := a.vy r o T s
  a := a.acc r o T s
  ch := by have := a.cxx; unfold hy point; fun_prop
  cv := by
    have := a.cxx
    have := a.cxt
    have := a.cx
    unfold vy hy ky Field.H point
    fun_prop
  ca := by
    have := a.cxx
    have := a.cxt
    have := a.cx
    have := a.ct
    have := a.cu
    have := a.cf
    unfold acc vy hy ky g Field.V Field.H Field.K Field.W point
    fun_prop
  dh := fun y _ => a.h_y r o T s y
  dv := fun y _ => a.v_y r o T s y

end Smooth
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Params
variable (r : Params)

lemma phi_one {s : ℝ} (hs : 1 ≤ s) : 1 ≤ r.phi s := by
  rw [r.phi_eq]
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (mul_nonneg r.ap.le (by linarith)))
    (Real.one_le_rpow hs r.bp.le)

lemma small_radius {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ s * rad s ^ 2 / r.phi s ∧ s * rad s ^ 2 / r.phi s ≤ 1 := by
  have h := r.phi_one hs
  have hs' : 0 < s := by linarith
  have hp := r.phi_pos hs'
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
  have ht : s * rad s ^ 2 ≤ 1 := by
    unfold rad
    rw [Real.exp_neg,inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr
      (by nlinarith [Real.add_one_le_exp s])
  linarith

def drift := r.be * (2*r.al + r.be + 1)
def radiusCost := 8 + 32 * r.be ^ 2 + 4 * r.drift ^ 2 * (2/r.massCoeff)

lemma radius_nonneg : 0 ≤ r.radiusCost := by
  have := r.mass_pos
  unfold radiusCost
  positivity

lemma drift_bound {s : ℝ} (hs : 1 ≤ s) :
    (r.be * (r.mu s + r.al + 1 - 1/s)) ^ 2 ≤ r.drift ^ 2 := by
  have hp : 0 < s := by linarith
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hs
  have ht := div_le_self r.bp.le hs
  have hk := div_nonneg r.bp.le hp.le
  apply pow_le_pow_left₀
  · apply mul_nonneg r.bp.le
    unfold mu
    linarith only [r.ap, he,hk]
  · unfold drift mu
    apply mul_le_mul_of_nonneg_left _ r.bp.le
    linarith only [ht, one_div_pos.mpr hp]

lemma residual_estimate {s y E h v w : ℝ} (hs : 1 ≤ s) (hy : y ∈ Y) (hE : |E| ≤ 1) :
    g y * (s * rad s ^ 2 / r.phi s * E - 2*r.be*(y*h+v) -
      r.be*(r.mu s + r.al + 1 - 1/s)*w)^2 ≤
      4 + 16*r.be^2*(g y*h^2+v^2+r.massCoeff*w^2) + 4*r.drift^2*w^2 := by
  let x := s * rad s ^ 2 / r.phi s * E
  let z := r.be * (r.mu s + r.al + 1 - 1/s)
  have he : x^2 ≤ 1 := by
    have h := r.small_radius hs
    have hx : |x| ≤ 1 := by
      unfold x
      rw [abs_mul, abs_of_nonneg h.1]
      exact (mul_le_of_le_one_right h.1 hE).trans h.2
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hh : (x - 2*r.be*(y*h+v) - z*w)^2 ≤
      4*x^2 + 16*r.be^2*y^2*h^2 + 16*r.be^2*v^2 + 4*z^2*w^2 := by
    linarith only [sq_nonneg (x+z*w),sq_nonneg (2*r.be*y*h-2*r.be*v),
      sq_nonneg ((x-z*w)+(2*r.be*y*h+2*r.be*v))]
  have hg := (g_pos hy).le
  have hy2 : y^2 ≤ 1 := by unfold g at hg; linarith
  have hw : z^2 ≤ r.drift^2 := r.drift_bound hs
  have hm := r.mass_pos
  change g y * (x - 2*r.be*(y*h+v) - z*w)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh hg,
    mul_le_mul_of_nonneg_left he hg,g_le y,
    mul_le_mul_of_nonneg_left hy2 (show 0 ≤ g y*r.be^2*h^2 by positivity),
    mul_le_mul_of_nonneg_right (g_le y) (show 0 ≤ r.be^2*v^2 by positivity),
    mul_le_mul_of_nonneg_right (g_le y) (show 0 ≤ z^2*w^2 by positivity),
    mul_le_mul_of_nonneg_right hw (sq_nonneg w),
    (show 0 ≤ r.be^2*r.massCoeff*w^2 by positivity)]

end Params

namespace Smooth
variable {U : Field} {F : ℝ × ℝ → ℝ} (a : Smooth U F) (r : Params) (o T s : ℝ)

lemma residual_eq (hs : 0 < s) (y : ℝ) :
    s * (a.motion r o T s).residual r s y =
      s * rad s ^ 2 / r.phi s * (F (point o T s y) - r.fn (U.u (point o T s y))) -
      2 * r.be * (y * U.H r o T s y + U.V r o T s y) -
      r.be * (r.mu s + r.al + 1 - 1/s) * U.W r o T s y := by
  have hφ := r.phi_pos hs
  have hu : r.f s (U.W r o T s y) = rad s ^ 2 / r.phi s * r.fn (U.u (point o T s y)) := by
    unfold Params.f Field.W rad
    rw [mul_div_cancel₀ _ hφ.ne']
  dsimp only [Motion.residual,motion,slice,acc]
  rw [hu]
  unfold Params.massCoeff Params.mu
  field_simp
  <;> ring

lemma residual_control (hs : 1 ≤ s)
    (herr : ∀ y ∈ Y, |F (point o T s y) - r.fn (U.u (point o T s y))| ≤ 1) :
    s^2 * (a.motion r o T s).T r s ≤ r.radiusCost * (1+(a.slice r o T s).Q r) := by
  let z := a.slice r o T s
  have hb : s^2 * (a.motion r o T s).T r s ≤
      4 * r.mean (fun _ => 1) + 32*r.be^2 * z.Q r + 4*r.drift^2 * z.W r := by
    apply (((a.motion r o T s).repT r s).scale _).le
      ((((r.rep_mean (continuous_const (y := (1:ℝ)))).scale 4).add
        ((z.repQ r).scale _)).add ((z.repW r).scale _))
    intro y hy
    have ht := r.residual_estimate (h := z.h y) (v := z.v y) (w := z.w y) hs hy (herr y hy)
    change g y * (s * rad s ^ 2 / r.phi s *
      (F (point o T s y) - r.fn (U.u (point o T s y))) - 2*r.be *
      (y*U.H r o T s y + U.V r o T s y) - r.be * (r.mu s + r.al + 1 - 1/s) *
      U.W r o T s y)^2 ≤ _ at ht
    rw [← a.residual_eq r o T s (by linarith)] at ht
    dsimp only [Slice.q]
    linarith only [mul_le_mul_of_nonneg_left ht (g_pos hy).le]
  let C := 32 * r.be ^ 2 + 4 * r.drift ^ 2 * (2/r.massCoeff)
  have hC : 0 ≤ C := by
    unfold C
    have := r.mass_pos
    positivity
  have he : s^2 * (a.motion r o T s).T r s ≤ 8 + C * z.Q r := by
    unfold C
    linarith only [hb, r.mass, mul_le_mul_of_nonneg_left (z.weight r)
      (show 0 ≤ 4*r.drift^2 by positivity)]
  rw [show r.radiusCost = 8 + C by unfold Params.radiusCost C; ring]
  change _ ≤ (8+C)*(1+z.Q r)
  linarith only [he, hC, z.Qpos r]

end Smooth
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

lemma Params.diff_mean (r : Params) {f d : ℝ → ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : ∀ t, Continuous (f t)) (hd : ∀ t, Continuous (d t))
    (hc : ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt (Function.uncurry d) p)
    (he : ∀ t, 0 < t → ∀ y, HasDerivAt (fun x => f x y) (d t y) t) :
    HasDerivAt (fun t => r.mean (f t)) (r.mean (d s)) s := by
  have eq (F : ℝ → ℝ) : r.mean F = ∫ y in (-1:ℝ)..1, F y * r.rho y := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo]
    rfl
  simp only [eq]
  have hpos (t : ℝ) (ht : t ∈ Icc (s/2) (s+1)) : 0 < t := by linarith only [hs,ht.1]
  apply fixed_deriv (F := fun x y => f x y * r.rho y) (G := fun x y => d x y * r.rho y)
    (by linarith : s/2 < s) (by linarith : s < s+1)
  · exact fun t _ => (hf t).mul r.rho_cont
  · exact fun t _ => (hd t).mul r.rho_cont
  · intro p hp
    exact ((hc p (hpos _ hp.1)).mul
      (r.rho_cont.comp continuous_snd).continuousAt).continuousWithinAt
  · exact fun t ht y => (he t (hpos t ht) y).mul_const _

namespace Smooth
variable {U : Field} {F : ℝ × ℝ → ℝ} (a : Smooth U F) (r : Params) (o T : ℝ)

def flow : Flow := ⟨U.Q r o T,fun s => (a.slice r o T s).P r s,
  U.N r o T, fun s => (a.slice r o T s).I r⟩

lemma q_deriv {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fun t => (a.slice r o T t).q r y)
      ((a.motion r o T s).qdot r y) s := by
  have hh := (((a.h_s r o T s y hs).pow 2).const_mul (g y)).add
    ((a.v_s r o T s y hs).pow 2)
  have hv := ((a.w_s r o T s y hs).pow 2).const_mul r.massCoeff
  convert (hh.add hv).div_const 2 using 1 <;> try rfl
  simp only [Motion.qdot,motion,slice,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

structure Joint (a : Smooth U F) (r : Params) (o T : ℝ) (p : ℝ × ℝ) : Prop where
  w : ContinuousAt (fun q : ℝ × ℝ => U.W r o T q.1 q.2) p
  h : ContinuousAt (fun q : ℝ × ℝ => U.H r o T q.1 q.2) p
  v : ContinuousAt (fun q : ℝ × ℝ => U.V r o T q.1 q.2) p
  vy : ContinuousAt (fun q : ℝ × ℝ => a.vy r o T q.1 q.2) p
  acc : ContinuousAt (fun q : ℝ × ℝ => a.acc r o T q.1 q.2) p

lemma joint (p : ℝ × ℝ) (hp : 0 < p.1) : a.Joint r o T p := by
  have hc : Continuous (fun q : ℝ × ℝ => point o T q.1 q.2) := by unfold point rad; fun_prop
  have hr : Continuous (fun q : ℝ × ℝ => rad q.1) := by unfold rad; fun_prop
  have hφ : ContinuousAt (fun q : ℝ × ℝ => r.phi q.1) p :=
    (r.phi_deriv hp).continuousAt.comp continuousAt_fst
  have hμ : ContinuousAt (fun q : ℝ × ℝ => r.mu q.1) p :=
    (r.mu_deriv hp).continuousAt.comp continuousAt_fst
  have hu := (a.cu.comp hc).continuousAt (x := p)
  have hx := (a.cx.comp hc).continuousAt (x := p)
  have ht := (a.ct.comp hc).continuousAt (x := p)
  have hxx := (a.cxx.comp hc).continuousAt (x := p)
  have hxt := (a.cxt.comp hc).continuousAt (x := p)
  have hf := (a.cf.comp hc).continuousAt (x := p)
  have hn := (r.phi_pos hp).ne'
  have hw := hu.div hφ hn
  have hh := (hr.continuousAt.mul hx).div hφ hn
  have hk := (hr.continuousAt.mul ht).div hφ hn
  have hv := (hk.sub (continuousAt_snd.mul hh)).sub (hμ.mul hw)
  have hhy := ((hr.continuousAt.pow 2).mul hxx).div hφ hn
  have hky := ((hr.continuousAt.pow 2).mul hxt).div hφ hn
  have hvy : ContinuousAt (fun q : ℝ × ℝ => a.vy r o T q.1 q.2) p :=
    (hky.sub (continuousAt_snd.mul hhy)).sub ((continuousAt_const.add hμ).mul hh)
  refine ⟨hw,hh,hv,hvy,?_⟩
  have h₂ : ContinuousAt (fun q : ℝ × ℝ => (1:ℝ) + r.mu q.1) p := continuousAt_const.add hμ
  have hb : ContinuousAt (fun q : ℝ × ℝ => r.be / q.1^2) p :=
    continuousAt_const.div (continuousAt_fst.pow 2) (pow_ne_zero _ hp.ne')
  have h₁ : ContinuousAt (fun q : ℝ × ℝ => 2 * (1+r.mu q.1) * q.2 * U.H r o T q.1 q.2) p :=
    ((continuousAt_const.mul h₂).mul continuousAt_snd).mul hh
  have h₃ : ContinuousAt (fun q : ℝ × ℝ => 2 * q.2 * a.vy r o T q.1 q.2) p :=
    (continuousAt_const.mul continuousAt_snd).mul hvy
  have h₄ : ContinuousAt (fun q : ℝ × ℝ => (2 * r.mu q.1 + 1) * U.V r o T q.1 q.2) p :=
    ((continuousAt_const.mul hμ).add continuousAt_const).mul hv
  have h₅ := ((hμ.mul h₂).sub hb).mul hw
  have h₆ := ((hr.continuousAt.pow 2).div hφ hn).mul hf
  exact ((((((g_cont.continuousAt.comp continuousAt_snd).mul hhy).sub h₁).sub h₃).sub
    h₄).sub h₅).add h₆

lemma Q_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (U.Q r o T) (r.mean ((a.motion r o T s).qdot r)) s := by
  refine r.diff_mean (f := fun t => (a.slice r o T t).q r)
    (d := fun t => (a.motion r o T t).qdot r) hs
    (fun t => (a.slice r o T t).cq r) (fun t => (a.motion r o T t).qcont r)
    ?_ (fun t ht y => a.q_deriv r o T ht y)
  intro p hp
  have h := a.joint r o T p hp
  exact ((((g_cont.continuousAt.comp continuousAt_snd).mul h.h).mul h.vy).add
    (h.v.mul h.acc)).add ((continuousAt_const.mul h.w).mul h.v)

lemma I_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (a.flow r o T).I ((a.motion r o T s).i r) s := by
  refine r.diff_mean (f := fun t y => U.W r o T t y * U.V r o T t y)
    (d := fun t => (a.motion r o T t).jdot) hs
    (fun t => (a.slice r o T t).cw.mul (a.slice r o T t).cv)
    (fun t => (a.motion r o T t).jcont) ?_ ?_
  · intro p hp
    have h := a.joint r o T p hp
    exact (h.v.pow 2).add (h.w.mul h.acc)
  · intro t ht y
    convert (a.w_s r o T t y ht).mul (a.v_s r o T t y ht) using 1 <;> try rfl
    simp only [Motion.jdot,slice,motion,sq]

lemma P_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (a.flow r o T).P (Motion.v (a.slice r o T s) r s) s := by
  refine r.diff_mean (f := fun t y => r.P t (U.W r o T t y))
    (d := fun t => Motion.pdot (a.slice r o T t) r t) hs
    (fun t => (r.P_cont t).comp (a.slice r o T t).cw)
    (fun t => Motion.pcont _ _ _) ?_
    (fun t ht y => r.P_deriv ht (a.w_s r o T t y ht))
  intro p hp
  have h := a.joint r o T p hp
  have hφ : ContinuousAt (fun q : ℝ × ℝ => r.phi q.1) p :=
    (r.phi_deriv hp).continuousAt.comp continuousAt_fst
  have hμ : ContinuousAt (fun q : ℝ × ℝ => r.mu q.1) p :=
    (r.mu_deriv hp).continuousAt.comp continuousAt_fst
  have hc : ContinuousAt (fun q : ℝ × ℝ => r.coeff q.1) p :=
    (r.coeff_deriv hp).continuousAt.comp continuousAt_fst
  have hx := hφ.mul h.w
  have hr : Continuous (fun q : ℝ × ℝ => rad q.1) := by unfold rad; fun_prop
  have hf := ((hr.continuousAt.pow 2).div hφ (r.phi_pos hp).ne').mul
    (r.fn_cont.continuousAt.comp hx)
  exact (hf.mul h.v).sub
    (((continuousAt_const.add (continuousAt_const.mul hμ)).mul
      (hc.mul (r.F_cont.continuousAt.comp hx))).sub
      (hμ.mul (hc.mul (r.G_cont.continuousAt.comp hx))))

end Smooth
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

def base (o T : ℝ) := Ioo (o-T) (o+T)
def foot (o T : ℝ) := Icc (o-T) (o+T)
def cone (o T : ℝ) := {z : ℝ × ℝ | 0 ≤ z.2 ∧ |z.1-o| + z.2 ≤ T}
def beginTime (T : ℝ) := - Real.log T
def data (D : CauchyData) (x : ℝ) := D.position x ^ 2 + D.spatialDerivative x ^ 2 + D.velocity x ^ 2
def dataSq (D : CauchyData) (o T : ℝ) := ∫ x in base o T, data D x

lemma data_nonneg (D : CauchyData) (x) : 0 ≤ data D x := by unfold data; positivity
lemma data_mono {D : CauchyData} {o U T : ℝ} (h : U ≤ T)
    (hi : IntegrableOn (data D) (base o T)) : dataSq D o U ≤ dataSq D o T := by
  refine setIntegral_mono_set hi (Eventually.of_forall (data_nonneg D)) ?_
  exact Eventually.of_forall (fun _ hx => Ioo_subset_Ioo (by linarith : o-T ≤ o-U)
    (by linarith : o+U ≤ o+T) hx)

lemma cone_closed (o T : ℝ) : IsClosed (cone o T) :=
  (isClosed_le continuous_const continuous_snd).inter (isClosed_le
    (((continuous_fst.sub continuous_const).abs).add continuous_snd) continuous_const)

lemma cone_bounds {o T : ℝ} {z : ℝ × ℝ} (h : z ∈ cone o T) :
    0 ≤ z.2 ∧ z.2 ≤ T ∧ o-T ≤ z.1-z.2 ∧ z.1+z.2 ≤ o+T := by
  refine ⟨h.1,?_,?_,?_⟩ <;>
    linarith only [h.2,abs_nonneg (z.1-o),le_abs_self (z.1-o),neg_le_abs (z.1-o)]

lemma cone_compact (o T : ℝ) : IsCompact (cone o T) := by
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (foot o T ×ˢ Icc 0 T)).of_isClosed_subset
    (cone_closed _ _)
  intro z h
  obtain ⟨ha,hb,hc,hd⟩ := cone_bounds h
  exact ⟨⟨by linarith,by linarith⟩,ha,hb⟩

lemma cone_inside {o T : ℝ} {t : ℝ → ℝ} (hl : LipschitzWith 1 t) (ht : T < t o) :
    cone o T ⊆ influenceDomain t := by
  intro z hz
  have h := hl.dist_le_mul z.1 o
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at h
  exact ⟨hz.1,by linarith only [hz.2,h,ht,neg_le_abs (t z.1-t o)]⟩

lemma subcone {o T x t : ℝ} (h : (x,t) ∈ cone o T) {τ y : ℝ} (hτ : τ ∈ Icc 0 t)
    (hy : y ∈ Icc (x-(t-τ)) (x+(t-τ))) : (y,τ) ∈ cone o T := by
  refine ⟨hτ.1,?_⟩
  have hh : |x-o|+t ≤ T := h.2
  apply le_trans (add_le_add_left (abs_sub_le y x o) τ)
  have he : |y-x| ≤ t-τ := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  linarith

lemma rad_start {T : ℝ} (hT : 0 < T) : rad (beginTime T) = T := by
  simp [rad,beginTime,Real.exp_log hT]

lemma rad_le {T s : ℝ} (hT : 0 < T) (hs : beginTime T ≤ s) : rad s ≤ T :=
  (Real.exp_le_exp.mpr (neg_le_neg hs)).trans_eq (rad_start hT)

lemma start_rad (s : ℝ) : beginTime (rad s) = s := by simp [beginTime,rad]

lemma point_mem {o T s y : ℝ} (hT : 0 < T) (hs : beginTime T ≤ s) (hy : y ∈ Y) :
    point o T s y ∈ cone o T := by
  have hr := rad_pos s
  have h₁ : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
  refine ⟨sub_nonneg.mpr (rad_le hT hs),?_⟩
  simp only [point,add_sub_cancel_left,abs_mul,abs_of_pos hr]
  linarith only [mul_le_mul_of_nonneg_right h₁ hr.le]

lemma time_window {T U : ℝ} (hT : 0 < T) (hU : T/2 ≤ U) (hu : U ≤ T) :
    beginTime T ≤ beginTime U ∧ beginTime U + 1 ≤ 2 - Real.log T := by
  have hp : 0 < U := by linarith
  have hl := Real.log_le_log hp hu
  have hv := Real.log_le_log (show 0 < T/2 by positivity) hU
  rw [Real.log_div hT.ne' (by norm_num : (2:ℝ) ≠ 0)] at hv
  unfold beginTime
  constructor <;> linarith only [hl,hv,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma affine_integral {a b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    b * (∫ y in Y, f (a+y*b)) = ∫ x in base a b, f x := by
  have h := intervalIntegral.mul_integral_comp_mul_add (f := f) (a := -1) (b := 1) b a
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo,
    show b*(-1)+a = a-b by ring,show b*1+a=a+b by ring,
    intervalIntegral.integral_of_le (by linarith : a-b ≤ a+b),integral_Ioc_eq_integral_Ioo] at h
  simpa only [Y,base,mul_comm b,add_comm _ a] using h

lemma affine_integrable {a b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (base a b)) : IntegrableOn (fun y => f (a+y*b)) Y := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : a-b ≤ a+b)).mpr hf
  have h' := (h.comp_add_left a).comp_mul_right (c := b)
  rw [show (a-b-a)/b = -1 by field_simp; ring,
    show (a+b-a)/b = 1 by field_simp; ring] at h'
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp h'

end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

namespace Params
def initCoeff (r : Params) := 4 + 4 * (r.al+r.be)^2 + r.massCoeff
lemma init_pos (r : Params) : 0 < r.initCoeff := by
  have := r.mass_pos
  unfold initCoeff
  positivity
end Params

lemma initial_sq {r : Params} {s y u h v : ℝ} (hs : 1 ≤ s) (hy : y ∈ Y) :
    (g y * (rad s*h/r.phi s)^2 +
      (rad s*v/r.phi s - y*(rad s*h/r.phi s) - r.mu s*(u/r.phi s))^2 +
       r.massCoeff * (u/r.phi s)^2) / 2 * r.rho y ≤
    r.initCoeff * (u^2 + h^2 + v^2) := by
  have hr : rad s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := r.phi_one hs
  have hs' : 0 < s := by linarith
  have hh (x : ℝ) : (rad s*x/r.phi s)^2 ≤ x^2 := by
    rw [div_pow,mul_pow]
    exact (div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (one_le_pow₀ hp)).trans
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (rad_pos _).le hr))
  have hu : (u/r.phi s)^2 ≤ u^2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ hp)
  have hm : r.mu s ≤ r.al+r.be := add_le_add le_rfl (div_le_self r.bp.le hs)
  have hμ : (r.mu s*(u/r.phi s))^2 ≤ (r.al+r.be)^2*u^2 := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (r.mu_pos hs').le hm 2) hu (sq_nonneg _)
      (sq_nonneg _)
  have hx := mul_le_of_le_one_left (sq_nonneg (rad s*h/r.phi s)) (g_le y)
  have hxy : (y*(rad s*h/r.phi s))^2 ≤ h^2 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _)
      (show y^2 ≤ 1 by have ht := g_pos hy; unfold g at ht; linarith)).trans (hh h)
  have htri (x y z : ℝ) : (x-y-z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (y-z)]
  have hg := g_pos hy
  have hmass := r.mass_pos
  apply (mul_le_of_le_one_right (by positivity) (r.rho_le hy)).trans
  unfold Params.initCoeff
  have hw := mul_nonneg (sq_nonneg (r.al+r.be))
    (add_nonneg (sq_nonneg h) (sq_nonneg v))
  linarith only [hx,hh h,hh v,hxy,hμ,htri (rad s*v/r.phi s)
    (y*(rad s*h/r.phi s)) (r.mu s*(u/r.phi s)),mul_le_mul_of_nonneg_left hu hmass.le,
    mul_nonneg hmass.le (add_nonneg (sq_nonneg h) (sq_nonneg v)),hw,
    mul_nonneg hmass.le (sq_nonneg u),mul_nonneg (sq_nonneg (r.al+r.be)) (sq_nonneg u),
    sq_nonneg u,sq_nonneg h,sq_nonneg v]

namespace Nice
variable {D : CauchyData} {F : ℝ × ℝ → ℝ} (h : Nice D F)
include h in
lemma data_cont : Continuous (data D) :=
  ((h.pos_cont.pow 2).add (h.der_cont.pow 2)).add (h.vel_cont.pow 2)

include h in
lemma initial (r : Params) (o : ℝ) {T : ℝ} (hT : 0 < T) (hs : 1 ≤ beginTime T) :
    T * (linearField D F).Q r o T (beginTime T) ≤ r.initCoeff * dataSq D o T := by
  let s := beginTime T
  have hq : Continuous ((linearField D F).Qdensity r o T s) :=
    ((h.smooth.slice r o T s).cq r).mul r.rho_cont
  have hc : Continuous (fun y => r.initCoeff * data D (o+y*T)) :=
    continuous_const.mul (h.data_cont.comp (by fun_prop))
  have ht : (linearField D F).Q r o T s ≤ ∫ y in Y, r.initCoeff * data D (o+y*T) := by
    apply setIntegral_mono_on (hq.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    intro y hy
    have he : point o T s y = (o+y*T,0) := by simp [point,s,rad_start hT]
    obtain ⟨hu,hx,hv⟩ := initial_field D F (o+y*T)
    unfold Field.Qdensity Field.V Field.H Field.K Field.W data
    rw [he,hx,hv,hu,← show rad s = T from rad_start hT]
    exact initial_sq hs hy
  have hh := mul_le_mul_of_nonneg_left ht hT.le
  rw [integral_const_mul,mul_left_comm,affine_integral hT] at hh
  exact hh
end Nice

namespace Smooth
variable {U : Field} {F : ℝ × ℝ → ℝ} (a : Smooth U F)

lemma decay (r : Params) (o : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (a.flow r o T).P atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := (cone_compact o T).exists_bound_of_continuousOn (r.F_cont.comp a.cu).continuousOn
  have hb : Tendsto (fun s => rad s ^ 2 * M * 2) atTop (𝓝 0) := by
    simpa [rad] using ((Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).mul_const M).mul_const 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (a.slice r o T s).Ppos r s hs
  · filter_upwards [eventually_ge_atTop (beginTime T), eventually_ge_atTop (1:ℝ)] with s hs ht
    have hp : 0 < s := by linarith
    have hn : 0 ≤ M := le_trans (norm_nonneg _)
      (hM (o,0) (show (o,(0:ℝ)) ∈ cone o T by simp [cone,hT.le]))
    let z := a.slice r o T s
    apply le_trans (b := rad s^2*M*r.mean (fun _ => 1))
    · apply (z.repP r s).le ((r.rep_mean continuous_const).scale _)
      intro y hy
      rw [mul_one,mul_comm (rad s^2*M)]
      apply mul_le_mul_of_nonneg_left _ (g_pos hy).le
      have hp' := r.phi_pos hp
      have hu : r.phi s * z.w y = U.u (point o T s y) := mul_div_cancel₀ _ hp'.ne'
      rw [Params.P,hu]
      have hf : r.F (U.u (point o T s y)) ≤ M := by
        have h := hM _ (point_mem (o := o) hT hs hy)
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)
      exact mul_le_mul (div_le_self (sq_nonneg _) (one_le_pow₀ (r.phi_one ht))) hf
        (r.F_nonneg _) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left r.mass (mul_nonneg (sq_nonneg _) hn)

end Smooth
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

def ApproxSol (r : Params) (o T : ℝ) (D : CauchyData) (F : ℝ × ℝ → ℝ) :=
  ∀ z ∈ cone o T, |F z - r.fn (linearSol D F z)| ≤ 1

namespace Nice
variable {r : Params} {D : CauchyData} {F : ℝ × ℝ → ℝ} (h : Nice D F)
    {L o T B : ℝ} {u : Tuning r L}

lemma regular (hL : r.Large r.radiusCost L) (hT : 0 < T)
    (hs : u.rates.cutoff ≤ beginTime T) (hD : r.initCoeff * dataSq D o T ≤ T * B)
    (he : ApproxSol r o T D F) :
    u.Regular (beginTime T) B (h.smooth.flow r o T) := by
  have ha := h.smooth
  refine ⟨hs,le_of_mul_le_mul_left ((h.initial r o hT (u.rates.cut.trans hs)).trans hD) hT,
    ha.decay r o hT,?_⟩
  intro s ht
  have hs' := (u.rates.cut.trans hs).trans ht
  have hp : 0 < s := by linarith
  have hr := ha.residual_control r o T s hs' (fun _ hy => he _ (point_mem hT ht hy))
  exact ⟨_,_,_,_,(ha.motion r o T s).law r hs' hL hr,
    (ha.Q_deriv r o T hp).sub (ha.P_deriv r o T hp),ha.I_deriv r o T hp,ha.P_deriv r o T hp⟩
end Nice

def SmoothEstimate (r : Params) (T B : ℝ) (c : Schedule) : Prop :=
  c.start = 2 - Real.log T ∧ ∀ (o U : ℝ), T/2 ≤ U → U ≤ T →
    ∀ (D : CauchyData) (F : ℝ × ℝ → ℝ), Nice D F → dataSq D o U ≤ B →
      ApproxSol r o U D F → Fits r.p c ((linearField D F).Q r o U) ((linearField D F).N r o U)

theorem smooth_estimate (r : Params) :
    ∃ Tstar : ℝ, 0 < Tstar ∧ Tstar < 1 ∧ ∀ T, 0 < T → T ≤ Tstar →
      1 ≤ beginTime T ∧ ∀ B : ℝ, 0 ≤ B → ∃ c, SmoothEstimate r T B c := by
  obtain ⟨L,hL⟩ := r.large_exists r.radius_nonneg
  obtain ⟨u⟩ := Tuning.exists_tuning r hL.one
  refine ⟨rad u.rates.cutoff,rad_pos _,Real.exp_lt_one_iff.mpr (by linarith [u.rates.cut]),?_⟩
  intro T hT ht
  have hstart : u.rates.cutoff ≤ beginTime T := by
    have hv := neg_le_neg (Real.log_le_log hT ht)
    change beginTime (rad u.rates.cutoff) ≤ beginTime T at hv
    rwa [start_rad] at hv
  refine ⟨u.rates.cut.trans hstart,?_⟩
  intro B hb
  let M := r.initCoeff * B / (T/2)
  obtain ⟨c,hc,hs⟩ := u.schedule M (2-Real.log T)
  refine ⟨c,hc,?_⟩
  intro o U hlo hhi D F h hD he
  obtain ⟨ha,hb'⟩ := time_window hT hlo hhi
  have hi : r.initCoeff * dataSq D o U ≤ U*M := by
    have hp := r.init_pos
    have hm : 0 ≤ M := by unfold M; positivity
    exact (mul_le_mul_of_nonneg_left hD hp.le).trans
      (by rw [show r.initCoeff * B = T/2 * M by unfold M; field_simp]
          exact mul_le_mul_of_nonneg_right hlo hm)
  exact hs _ _ hb' (h.regular hL (by linarith) (hstart.trans ha) hi he)

end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004
open scoped ENNReal ContDiff

def tol (n : ℕ) := (1/2:ℝ)^n
lemma tol_pos (n) : 0 < tol n := by unfold tol; positivity
lemma tol_one (n) : tol n ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
lemma tol_lim : Tendsto tol atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
lemma tol_sum : Summable tol :=
  summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

lemma local_mem {f : ℝ → ℝ} (h : UniformlyLocalL2 f) (o : ℝ) {T : ℝ} (ht : T ≤ 1) :
    MemLp f 2 (volume.restrict (base o T)) := by
  obtain ⟨hf,B,hB,hb⟩ := h
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  have hi : IntegrableOn (fun x => f x ^ 2) (Icc (o-1) (o+1)) := by
    exact ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).mpr
        ((hb o).trans_lt hB)⟩
  exact hi.mono_set (Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (by linarith) (by linarith)))

lemma square_norm {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,sq]

structure L2Approx (o T : ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) : Prop where
  meas : Measurable f
  mem : MemLp f 2 (volume.restrict (base o T))
  smooth : ∀ n, ContDiff ℝ ∞ (g n)
  err : ∀ n, ∫ x in base o T, (f x - g n x)^2 ≤ tol n ^ 2

lemma smooth_data {f : ℝ → ℝ} (h : UniformlyLocalL2 f) (o : ℝ) {T : ℝ} (ht : T ≤ 1) :
    ∃ g, L2Approx o T f g := by
  let μ : Measure ℝ := volume.restrict (base o T)
  have hf : MemLp f 2 μ := local_mem h o ht
  letI : IsFiniteMeasure μ := ⟨by simp [μ,base,Real.volume_Ioo]⟩
  choose g hs hc he using (fun n => MemLp.exist_eLpNorm_sub_le (by norm_num) (by norm_num)
    hf (tol_pos n))
  refine ⟨g,h.1,hf,hc,?_⟩
  intro n
  have hag : MemLp (g n) 2 μ :=
    (memLp_two_iff_integrable_sq (hc n).continuous.aestronglyMeasurable).mpr
      (((hc n).continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  change (∫ x, (f - g n) x ^ 2 ∂μ) ≤ _
  rw [square_norm (hf.sub hag)]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (he n)).trans_eq
      (ENNReal.toReal_ofReal (tol_pos n).le)) _

lemma sum_dom {μ : Measure ℝ} {e : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (e n))
    (hn : ∀ n x, 0 ≤ e n x) (hi : ∀ n, Integrable (e n) μ)
    {C : ℝ} (hb : ∀ n, (∫ x, e n x ∂μ) ≤ C * tol n) :
    ∃ M : ℝ → ℝ, Integrable M μ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => e n x) atTop (𝓝 0) ∧ ∀ n, e n x ≤ M x := by
  let H := fun x => ∑' n, ENNReal.ofReal (e n x)
  have hm' : Measurable H := Measurable.ennreal_tsum (fun n => (hm n).ennreal_ofReal)
  have hp (n : ℕ) : 0 ≤ ∫ x, e n x ∂μ := integral_nonneg (hn n)
  have hs : Summable fun n => ∫ x, e n x ∂μ :=
    Summable.of_nonneg_of_le hp hb (tol_sum.mul_left C)
  have he : (∫⁻ x, H x ∂μ) ≠ ⊤ := by
    unfold H
    rw [lintegral_tsum (fun n => (hm n).ennreal_ofReal.aemeasurable)]
    have heq (n) : (∫⁻ x, ENNReal.ofReal (e n x) ∂μ) =
        ENNReal.ofReal (∫ x, e n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))).symm
    simp only [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨_,integrable_toReal_of_lintegral_ne_top hm'.aemeasurable he,?_⟩
  filter_upwards [ae_lt_top hm' he] with x hx
  constructor
  · have h₁ := ENNReal.tendsto_atTop_zero_of_tsum_ne_top
      (f := fun n => ENNReal.ofReal (e n x)) hx.ne
    simpa only [Function.comp_apply,Function.comp_def,ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (hn _ _)] using
      ((ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp h₁)
  · intro n
    exact (ENNReal.toReal_ofReal (hn n x)).ge.trans
      (ENNReal.toReal_mono hx.ne (ENNReal.le_tsum (f := fun i => ENNReal.ofReal (e i x)) n))

structure Dominated (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) : Prop where
  pointwise : ∀ᵐ y ∂volume.restrict Y, Tendsto (fun n => g n y) atTop (𝓝 (f y))
  bound : ∃ M : ℝ → ℝ, IntegrableOn M Y ∧ ∀ᵐ y ∂volume.restrict Y, ∀ n, (g n y)^2 ≤ M y

namespace L2Approx
variable {o T a b : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} (h : L2Approx o T f g)

include h in
lemma error_int (n) : IntegrableOn (fun x => (f x - g n x)^2) (base o T) := by
  have hg : MemLp (g n) 2 (volume.restrict (base o T)) :=
    (memLp_two_iff_integrable_sq (h.smooth n).continuous.aestronglyMeasurable).mpr
      (((h.smooth n).continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  exact (h.mem.sub hg).integrable_sq

include h in
lemma shift (hb : 0 < b) (ha : base a b ⊆ base o T) :
    Dominated (fun y => f (a+y*b)) (fun n y => g n (a+y*b)) := by
  let e := fun n y => (f (a+y*b) - g n (a+y*b))^2
  have he (n) : Measurable (e n) := by
    have hm := h.meas
    have hm' := (h.smooth n).continuous.measurable
    unfold e
    fun_prop
  have hi (n) : IntegrableOn (e n) Y := affine_integrable hb ((h.error_int n).mono_set ha)
  have hh (n) : (∫ y in Y, e n y) ≤ (1/b)*tol n := by
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc, mul_one_div_cancel hb.ne',one_mul]
    have h' := setIntegral_mono_set (s := base a b) (h.error_int n)
      (Eventually.of_forall (fun x => sq_nonneg _)) (Eventually.of_forall fun x hx => ha hx)
    rw [← affine_integral hb] at h'
    have ht := h'.trans (h.err n)
    exact ht.trans (by nlinarith [tol_pos n,tol_one n])
  obtain ⟨M,hM,hx⟩ := sum_dom he (fun n x => sq_nonneg _) hi hh
  constructor
  · filter_upwards [hx] with y hy
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := hy.1.sqrt
    simpa only [e,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs,abs_sub_comm] using ht
  · have hf : IntegrableOn (fun y => f (a+y*b)^2) Y :=
      affine_integrable hb (IntegrableOn.mono_set h.mem.integrable_sq ha)
    refine ⟨fun y => 2*(f (a+y*b)^2 + M y), by simpa only [IntegrableOn,Pi.add_apply] using (hf.add hM).const_mul (2:ℝ), ?_⟩
    filter_upwards [hx] with y hy
    intro n
    have ht := hy.2 n
    unfold e at ht
    linarith only [ht,sq_nonneg (2*f (a+y*b)-g n (a+y*b))]

end L2Approx
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004
open scoped ContDiff

lemma open_integral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]

lemma open_constant {a b : ℝ} (hab : a ≤ b) (d : ℝ) :
    (∫ _ in Ioo a b, d) = (b-a)*d := by
  rw [← open_integral hab (fun _ => d),intervalIntegral.integral_const,smul_eq_mul]

lemma finite_base (o T : ℝ) : IsFiniteMeasure (volume.restrict (base o T)) :=
  ⟨by simp [base,Real.volume_Ioo]⟩

lemma data_integrable {D : CauchyData} (h : IsEnergyData D) (o : ℝ) {T : ℝ} (ht : T ≤ 1) :
    IntegrableOn (data D) (base o T) :=
  (((local_mem h.1 o ht).integrable_sq).add (local_mem h.2.1 o ht).integrable_sq).add
    (local_mem h.2.2.1 o ht).integrable_sq

lemma dataSq_eq {D : CauchyData} {o T : ℝ} :
    dataSq D o T = dataNorm D o T ^ 2 :=
  (Real.sq_sqrt (show 0 ≤ dataSq D o T from integral_nonneg (data_nonneg D))).symm

namespace L2Approx
variable {o T : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} (h : L2Approx o T f g)

include h in
lemma L1 : IntegrableOn f (base o T) := by
  letI := finite_base o T
  exact h.mem.integrable (by norm_num)

include h in
lemma uniform_integral (ht : T ≤ 1) (n : ℕ) {x y : ℝ}
    (hx : o-T ≤ x) (hy : y ≤ o+T) (hxy : x ≤ y) :
    |(∫ z in x..y, g n z) - ∫ z in x..y, f z| ≤ 2 * tol n := by
  have hsub : Ioo x y ⊆ base o T := Ioo_subset_Ioo hx hy
  have hi := (h.smooth n).continuous.intervalIntegrable (μ := volume) x y
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).mpr (h.L1.mono_set hsub)
  rw [abs_sub_comm,← intervalIntegral.integral_sub hj hi, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hxy).trans
  let k := tol n
  have hk := tol_pos n
  have hb : (∫ z in Ioo x y, (f z-g n z)^2) ≤ k^2 :=
    (setIntegral_mono_set (s := Ioo x y) (h.error_int n)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun z hz => hsub hz)).trans
      (h.err n)
  have h₁ : IntegrableOn (fun z => ‖f z-g n z‖) (Ioo x y) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).mp (hj.sub hi).norm
  have h₂ := (h.error_int n).mono_set hsub
  have h₃ : IntegrableOn (fun _ : ℝ => k^2) (Ioo x y) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hh : (∫ z in Ioo x y, 2*k*‖f z-g n z‖) ≤
      ∫ z in Ioo x y, k^2+(f z-g n z)^2 := by
    apply setIntegral_mono_on (h₁.const_mul _) (h₃.add h₂) measurableSet_Ioo
    intro z _
    simp only [Pi.add_apply,Real.norm_eq_abs]
    linarith only [sq_nonneg (k-|f z-g n z|),sq_abs (f z-g n z)]
  rw [integral_const_mul, integral_add h₃ h₂, open_constant hxy] at hh
  rw [open_integral hxy]
  apply le_of_mul_le_mul_left _ (show 0 < 2*k by unfold k; positivity)
  change _ ≤ 2*k*(2*k)
  linarith only [hh,hb,mul_le_mul_of_nonneg_right
    (show y-x ≤ 2 by linarith) (sq_nonneg k),sq_nonneg k]
end L2Approx

def rebuild (D : CauchyData) (l : ℝ) (d v : ℝ → ℝ) : CauchyData :=
  ⟨fun x => D.position l + ∫ z in l..x, d z,d,v⟩

structure DataApprox (D : CauchyData) (o T : ℝ) (A : ℕ → CauchyData) : Prop where
  pos : ∀ n x, x ∈ foot o T → |(A n).position x - D.position x| ≤ 2*tol n
  der : L2Approx o T D.spatialDerivative (fun n => (A n).spatialDerivative)
  vel : L2Approx o T D.velocity (fun n => (A n).velocity)
  smooth : ∀ n x, HasDerivAt (A n).position ((A n).spatialDerivative x) x

lemma data_approx {D : CauchyData} (h : IsEnergyData D) (o : ℝ) {T : ℝ} (ht : T ≤ 1) :
    ∃ A, DataApprox D o T A := by
  obtain ⟨d,hd⟩ := smooth_data h.2.1 o ht
  obtain ⟨v,hv⟩ := smooth_data h.2.2.1 o ht
  refine ⟨fun n => rebuild D (o-T) (d n) (v n), ?_,hd,hv,?_⟩
  · intro n x hx
    have he := hd.uniform_integral ht n le_rfl hx.2 hx.1
    rw [← h.2.2.2] at he
    dsimp only [rebuild]
    rwa [show D.position (o-T)+(∫ z in o-T..x, d n z)-D.position x =
      (∫ z in o-T..x, d n z)-(D.position x-D.position (o-T)) by ring]
  · intro n x
    have hc := (hd.smooth n).continuous
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (o-T) x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

namespace DataApprox
variable {D : CauchyData} {o T : ℝ} {A : ℕ → CauchyData} (h : DataApprox D o T A)
include h

lemma nice (n : ℕ) {F : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 F) : Nonempty (Nice (A n) F) := by
  have hg : ContDiff ℝ ∞ (A n).spatialDerivative := h.der.smooth n
  have hv : ContDiff ℝ ∞ (A n).velocity := h.vel.smooth n
  refine ⟨⟨deriv (A n).spatialDerivative,deriv (A n).velocity,
    (fun p => fderiv ℝ F p (1,0)),hg.continuous_deriv (by simp),hv.continuous_deriv (by simp),
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const,hf.continuous,
    h.smooth n, fun x => (hg.differentiable (by simp) x).hasDerivAt,
    fun x => (hv.differentiable (by simp) x).hasDerivAt,?_⟩⟩
  intro x t
  exact (hf.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

lemma norm_bound (hD : IsEnergyData D) (hT : 0 < T) (ht : T ≤ 1) (n : ℕ) :
    dataSq (A n) o T ≤ 2*dataSq D o T + 20 := by
  let d := fun x => (D.spatialDerivative x - (A n).spatialDerivative x)^2
  let v := fun x => (D.velocity x - (A n).velocity x)^2
  have hd : IntegrableOn d (base o T) := h.der.error_int n
  have hv : IntegrableOn v (base o T) := h.vel.error_int n
  have hi := data_integrable hD o ht
  have hj : IntegrableOn (fun _ => (4:ℝ)) (base o T) := integrableOn_const (by simp [base,Real.volume_Ioo])
  obtain ⟨hn⟩ := h.nice n (contDiff_const (c := (0:ℝ)))
  have hc : IntegrableOn (data (A n)) (base o T) :=
    hn.data_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hb : dataSq (A n) o T ≤ ∫ x in base o T, 2*(data D x + 4 + d x + v x) := by
    apply setIntegral_mono_on hc ((((hi.add hj).add hd).add hv).const_mul _) measurableSet_Ioo
    intro x hx
    have he := (h.pos n x (Ioo_subset_Icc_self hx)).trans
      (show 2 * tol n ≤ 2 by linarith [tol_one n])
    have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at he'
    have hu (a b : ℝ) : a^2 ≤ 2*(b^2+(b-a)^2) := by linarith only [sq_nonneg (2*b-a)]
    dsimp only [Pi.add_apply,data,d,v]
    linarith only [he',hu ((A n).position x) (D.position x),
      hu ((A n).spatialDerivative x) (D.spatialDerivative x),hu ((A n).velocity x) (D.velocity x)]
  have h₀ : IntegrableOn (fun x => data D x + 4) (base o T) := hi.add hj
  have h₁ : IntegrableOn (fun x => data D x + 4 + d x) (base o T) := h₀.add hd
  rw [integral_const_mul,integral_add h₁ hv,integral_add h₀ hd,
    integral_add hi hj,show (∫ _ in base o T, (4:ℝ)) = (o+T-(o-T))*4 from
      open_constant (by linarith) _] at hb
  have hed : (∫ x in base o T, d x) ≤ 1 := (h.der.err n).trans
    (pow_le_one₀ (tol_pos n).le (tol_one n))
  have hev : (∫ x in base o T, v x) ≤ 1 := (h.vel.err n).trans
    (pow_le_one₀ (tol_pos n).le (tol_one n))
  unfold dataSq at *
  linarith only [hb,hed,hev,ht]
end DataApprox
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

structure Extension (r : Params) (o T : ℝ) (D : CauchyData) (u F : ℝ × ℝ → ℝ) : Prop where
  cont : Continuous F
  sol : ContinuousOn u (cone o T)
  eq : ∀ z ∈ cone o T, F z = r.fn (u z)
  value : ∀ z ∈ cone o T, linearSol D F z = u z
  xeq : ∀ z ∈ cone o T, (linearField D F).x z = (actual r D u).x z
  teq : ∀ z ∈ cone o T, (linearField D F).t z = (actual r D u).t z

theorem extend {D : CauchyData} {u : ℝ × ℝ → ℝ} {T : ℝ → ℝ} {r : Params} (o : ℝ) {b : ℝ}
    (h : Solves r.p r.a D T u) (hb : b < T o) :
    ∃ F, Extension r o b D u F := by
  have hi := cone_inside h.1 hb
  have hu := h.2.2.1.mono hi
  let f : C(cone o b, ℝ) := ⟨(cone o b).restrict (r.fn ∘ u),
    continuousOn_iff_continuous_restrict.mp (r.fn_cont.comp_continuousOn hu)⟩
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq (cone_closed o b) f
  have he (z) (hz : z ∈ cone o b) : F z = r.fn (u z) :=
    DFunLike.congr_fun hF ⟨z,hz⟩
  have hl (z) (hz : z ∈ cone o b) (k : ℝ) (hk : k = -1 ∨ k = 1) :
      lineInt F k z = lineInt (r.fn ∘ u) k z := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.1] at ht
    apply he
    apply subcone hz ht
    rcases hk with rfl | rfl <;> constructor <;> linarith only [ht.2]
  have hc (z) (hz : z ∈ cone o b) : coneInt F z = coneInt (r.fn ∘ u) z := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.1] at ht
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith only [ht.2] : z.1-(z.2-t) ≤ z.1+(z.2-t))] at hy
    exact he _ (subcone hz ht hy)
  refine ⟨F,F.continuous,hu,he,?_,?_,?_⟩
  · intro z hz
    unfold linearSol
    rw [hc z hz]
    exact (actual_eq h z (hi hz)).1.symm
  · intro z hz
    change characteristic D F (-1) z + characteristic D F 1 z = _
    unfold characteristic
    rw [hl z hz _ (.inl rfl),hl z hz _ (.inr rfl)]
    exact (actual_eq h z (hi hz)).2.1.symm
  · intro z hz
    change characteristic D F 1 z - characteristic D F (-1) z = _
    unfold characteristic
    rw [hl z hz _ (.inl rfl),hl z hz _ (.inr rfl)]
    exact (actual_eq h z (hi hz)).2.2.symm

structure ForceApprox (F : ℝ × ℝ → ℝ) (G : ℕ → ℝ × ℝ → ℝ) : Prop where
  cont : Continuous F
  smooth : ∀ n, ContDiff ℝ 1 (G n)
  err : ∀ n z, |G n z - F z| ≤ tol n

theorem approx_force {F : ℝ × ℝ → ℝ} (h : Continuous F) : ∃ G, ForceApprox F G := by
  choose G hc he _ using (fun n => h.exists_contDiff_approx (1:ℕ∞)
    (ε := fun _ => tol n) continuous_const (fun _ => tol_pos n))
  refine ⟨G,h,fun n => by simpa using hc n, fun n z => ?_⟩
  exact (Real.dist_eq _ _).symm.le.trans (he n z).le

lemma difference_interval {a b c : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hab : a ≤ b) (h : ∀ y ∈ Icc a b, |f y - g y| ≤ c) :
    |(∫ y in a..b, f y) - ∫ y in a..b, g y| ≤ c * (b-a) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [uIoc_of_le hab] at hy
  rw [Real.norm_eq_abs]
  exact h _ (Ioc_subset_Icc_self hy)

lemma inner_cont {F : ℝ × ℝ → ℝ} (h : Continuous F) (x t : ℝ) :
    Continuous (fun τ => ∫ y in x-(t-τ)..x+(t-τ), F (y,τ)) :=
  moving_cont (F := fun τ y => F (y,τ)) (h.comp continuous_swap) (by fun_prop) (by fun_prop)

namespace ForceApprox
variable {F : ℝ × ℝ → ℝ} {G : ℕ → ℝ × ℝ → ℝ} (h : ForceApprox F G)
include h

lemma line (n : ℕ) (b : ℝ) {z : ℝ × ℝ} (hz : 0 ≤ z.2) (ht : z.2 ≤ 1) :
    |lineInt (G n) b z - lineInt F b z| ≤ tol n := by
  have hg : Continuous (fun τ => G n (z.1 + b*(z.2-τ),τ)) :=
    (h.smooth n).continuous.comp (by fun_prop)
  have hf : Continuous (fun τ => F (z.1 + b*(z.2-τ),τ)) := h.cont.comp (by fun_prop)
  exact (difference_interval hg hf hz (fun _ _ => h.err n _)).trans
    (mul_le_of_le_one_right (tol_pos _).le (by linarith))

lemma cone_bound (n : ℕ) {z : ℝ × ℝ} (hz : 0 ≤ z.2) (ht : z.2 ≤ 1) :
    |coneInt (G n) z - coneInt F z| ≤ 2*tol n := by
  have hi (t : ℝ) (hτ : t ∈ Icc 0 z.2) :
      |(∫ y in z.1-(z.2-t)..z.1+(z.2-t), G n (y,t)) -
        ∫ y in z.1-(z.2-t)..z.1+(z.2-t), F (y,t)| ≤ 2*tol n := by
    have hh : z.1-(z.2-t) ≤ z.1+(z.2-t) := by linarith [hτ.2]
    have hg : Continuous (fun y => G n (y,t)) :=
      (h.smooth n).continuous.comp (continuous_id.prodMk continuous_const)
    apply (difference_interval hg
      (h.cont.comp (continuous_id.prodMk continuous_const)) hh (fun _ _ => h.err n _)).trans
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [hτ.1]) (tol_pos _).le
  exact (difference_interval (inner_cont (h.smooth n).continuous _ _)
    (inner_cont h.cont _ _) hz hi).trans
    (mul_le_of_le_one_right (by have := tol_pos n; positivity) (by linarith))

end ForceApprox
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

structure Approx (r : Params) (o T : ℝ) (D : CauchyData) (u F : ℝ × ℝ → ℝ)
    (A : ℕ → CauchyData) (G : ℕ → ℝ × ℝ → ℝ) : Prop where
  ext : Extension r o T D u F
  dat : DataApprox D o T A
  force : ForceApprox F G
  pos : 0 < T
  small : T ≤ 1

namespace Approx
variable {r : Params} {o T : ℝ} {D : CauchyData} {u F : ℝ × ℝ → ℝ}
    {A : ℕ → CauchyData} {G : ℕ → ℝ × ℝ → ℝ} (h : Approx r o T D u F A G)
include h

lemma nice (n : ℕ) : Nonempty (Nice (A n) (G n)) := h.dat.nice n (h.force.smooth n)

lemma uniform (n) {z : ℝ × ℝ} (hz : z ∈ cone o T) :
    |linearSol (A n) (G n) z - u z| ≤ 4 * tol n := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := cone_bounds hz
  have hx : z.1-z.2 ≤ z.1+z.2 := by linarith
  have ha := abs_le.mp (h.dat.pos n _ ⟨h₂,hx.trans h₃⟩)
  have hb := abs_le.mp (h.dat.pos n _ ⟨h₂.trans hx,h₃⟩)
  have hc := abs_le.mp (h.dat.vel.uniform_integral h.small n h₂ h₃ hx)
  have hd := abs_le.mp (h.force.cone_bound (z := z) n h₀ (h₁.trans h.small))
  rw [← h.ext.value z hz]
  unfold linearSol
  exact abs_le.mpr ⟨by linarith only [ha.1,hb.1,hc.1,hd.1],by
    linarith only [ha.2,hb.2,hc.2,hd.2]⟩

lemma limit {z : ℝ × ℝ} (hz : z ∈ cone o T) :
    Tendsto (fun n => linearSol (A n) (G n) z) atTop (𝓝 (u z)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun n => 4 * tol n) atTop (𝓝 0) := by simpa using tol_lim.const_mul 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using h.uniform n hz)

lemma bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ cone o T, |u z| ≤ M ∧
    ∀ n, |linearSol (A n) (G n) z| ≤ M := by
  obtain ⟨B,hB⟩ := (cone_compact o T).exists_bound_of_continuousOn h.ext.sol
  refine ⟨|B|+4, by positivity,?_⟩
  intro z hz
  have hu : |u z| ≤ |B| := by
    rw [← Real.norm_eq_abs]
    exact (hB z hz).trans (le_abs_self _)
  refine ⟨by linarith,?_⟩
  intro n
  linarith only [h.uniform n hz,abs_sub_abs_le_abs_sub (linearSol (A n) (G n) z) (u z),
    hu,tol_one n]

lemma eventually_sol : ∀ᶠ n in atTop, ApproxSol r o T (A n) (G n) := by
  obtain ⟨M,hm,hM⟩ := h.bounded
  have hc : UniformContinuousOn r.fn (Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous r.fn_cont.continuousOn
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp hc (1/2) (by norm_num)
  filter_upwards [tol_lim.eventually (gt_mem_nhds (show (0:ℝ) < δ/4 by positivity)),
    tol_lim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn hn'
  intro z hz
  have hu := (hM z hz)
  have hd : dist (u z) (linearSol (A n) (G n) z) < δ := by
    rw [Real.dist_eq,abs_sub_comm]
    linarith only [h.uniform n hz,hn]
  have hx := he (u z) (abs_le.mp hu.1) (linearSol (A n) (G n) z) (abs_le.mp (hu.2 n)) hd
  rw [Real.dist_eq,← h.ext.eq z hz] at hx
  exact (abs_sub_le _ (F z) _).trans (by linarith only [hx,h.force.err n z,hn'])

lemma line_limit (b : ℝ) {z : ℝ × ℝ} (hz : z ∈ cone o T) :
    Tendsto (fun n => lineInt (G n) b z) atTop (𝓝 (lineInt F b z)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tol_lim
  · exact fun n => norm_nonneg _
  · intro n
    simp only [Real.norm_eq_abs]
    exact h.force.line n b hz.1 ((cone_bounds hz).2.1.trans h.small)

lemma line_bound (b : ℝ) : ∃ M : ℝ, ∀ z ∈ cone o T, ∀ n, |lineInt (G n) b z| ≤ M := by
  obtain ⟨B,hB⟩ := (cone_compact o T).exists_bound_of_continuousOn
    (line_cont h.ext.cont b).continuousOn
  refine ⟨B+1,?_⟩
  intro z hz n
  have hi := hB z hz
  rw [Real.norm_eq_abs] at hi
  have he := h.force.line (z := z) n b hz.1 ((cone_bounds hz).2.1.trans h.small)
  linarith only [hi,he,abs_sub_abs_le_abs_sub (lineInt (G n) b z) (lineInt F b z),tol_one n]
end Approx
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

lemma pass_integral {f M : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict Y))
    (hl : ∀ᵐ y ∂volume.restrict Y, Tendsto (fun n => g n y) atTop (𝓝 (f y)))
    (hi : IntegrableOn M Y) (hb : ∀ᵐ y ∂volume.restrict Y, ∀ n, ‖g n y‖ ≤ M y) :
    IntegrableOn f Y ∧ Tendsto (fun n => ∫ y in Y, g n y) atTop (𝓝 (∫ y in Y, f y)) := by
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,
    tendsto_integral_of_dominated_convergence M hm hi (fun n => hb.mono fun _ h => h n) hl⟩
  filter_upwards [hl,hb] with y h' hb'
  exact le_of_tendsto h'.norm (Eventually.of_forall hb')

lemma aey : ∀ᵐ y ∂volume.restrict Y, y ∈ Y := ae_restrict_mem measurableSet_Ioo
lemma intY (a : ℝ) : IntegrableOn (fun _ => a) Y :=
  integrableOn_const (by simp [Y,Real.volume_Ioo])

namespace Dominated
variable {f f' : ℝ → ℝ} {g g' : ℕ → ℝ → ℝ}

lemma of_bound {M : ℝ} (hb : ∀ x ∈ Y, ∀ n, |g n x| ≤ M)
    (hl : ∀ x ∈ Y, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : Dominated f g := by
  refine ⟨aey.mono hl,_,intY (M^2),?_⟩
  filter_upwards [aey] with x hx
  intro n
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x hx n) 2

lemma add (h : Dominated f g) (h' : Dominated f' g') :
    Dominated (fun x => f x + f' x) (fun n x => g n x + g' n x) := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨N,hN,hc⟩ := h'.bound
  refine ⟨?_,_,(hM.add hN).const_mul (2:ℝ),?_⟩
  · filter_upwards [h.pointwise,h'.pointwise] with x hx hy
    exact hx.add hy
  · filter_upwards [hb,hc] with x hx hy
    intro n
    simp only [Pi.add_apply]
    linarith only [hx n,hy n,sq_nonneg (g n x - g' n x)]

lemma scale (h : Dominated f g) (c : ℝ) :
    Dominated (fun y => c*f y) (fun n y => c*g n y) := by
  obtain ⟨M,hM,hb⟩ := h.bound
  refine ⟨h.pointwise.mono (fun y hy => hy.const_mul c),_,hM.const_mul (c^2),?_⟩
  filter_upwards [hb] with y hy
  intro n
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hy n) (sq_nonneg _)

lemma div (h : Dominated f g) (c : ℝ) :
    Dominated (fun y => f y/c) (fun n y => g n y/c) := by
  simpa only [inv_mul_eq_div] using h.scale c⁻¹

lemma sub (h : Dominated f g) (h' : Dominated f' g') :
    Dominated (fun x => f x - f' x) (fun n x => g n x - g' n x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

lemma scale_y (h : Dominated f g) :
    Dominated (fun y => y * f y) (fun n y => y * g n y) := by
  obtain ⟨M,hM,hb⟩ := h.bound
  refine ⟨h.pointwise.mono (fun y hy => hy.const_mul y),M,hM,?_⟩
  filter_upwards [hb,aey] with y hy hiy
  intro n
  have ht := g_pos hiy
  unfold HamzaZaag.g at ht
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans (hy n)

lemma congr (h : Dominated f g) (hf : ∀ y ∈ Y, f y = f' y)
    (hg : ∀ n y, y ∈ Y → g n y = g' n y) : Dominated f' g' := by
  obtain ⟨M,hM,hb⟩ := h.bound
  refine ⟨?_,M,hM,?_⟩
  · filter_upwards [h.pointwise,aey] with y hy hiy
    rw [← hf y hiy]
    exact hy.congr' (Eventually.of_forall fun n => hg n y hiy)
  · filter_upwards [hb,aey] with y hy hiy
    intro n
    rw [← hg n y hiy]
    exact hy n

end Dominated
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

namespace Field
variable {r : Params} {A : ℕ → Field} {U : Field} {o T s : ℝ}

lemma pass_Q (hc : ∀ n, Continuous ((A n).Qdensity r o T s))
    (hw : Dominated (U.W r o T s) (fun n => (A n).W r o T s))
    (hh : Dominated (U.H r o T s) (fun n => (A n).H r o T s))
    (hv : Dominated (U.V r o T s) (fun n => (A n).V r o T s)) :
    IntegrableOn (U.Qdensity r o T s) Y ∧
    Tendsto (fun n => (A n).Q r o T s) atTop (𝓝 (U.Q r o T s)) := by
  obtain ⟨M,hM,hm⟩ := hw.bound
  obtain ⟨N,hN,hn⟩ := hh.bound
  obtain ⟨R,hR,hr⟩ := hv.bound
  have hi : IntegrableOn (fun y => (N y + R y + r.massCoeff*M y)/2) Y :=
    ((hN.add hR).add (hM.const_mul r.massCoeff)).div_const _
  refine pass_integral (fun n => (hc n).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [hw.pointwise,hh.pointwise,hv.pointwise] with y hw' hh' hv'
    exact (((((hh'.pow 2).const_mul (g y)).add (hv'.pow 2)).add
      ((hw'.pow 2).const_mul r.massCoeff)).div_const 2).mul_const (r.rho y)
  · filter_upwards [aey,hm,hn,hr] with y hy hw' hh' hv'
    intro n
    have := g_pos hy
    have := r.mass_pos
    have := r.rho_pos hy
    unfold Qdensity
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (mul_le_of_le_one_right (by positivity) (r.rho_le hy)).trans
    exact div_le_div_of_nonneg_right (add_le_add (add_le_add
      ((mul_le_of_le_one_left (sq_nonneg _) (g_le _)).trans (hh' n)) (hv' n))
      (mul_le_mul_of_nonneg_left (hw' n) r.mass_pos.le)) (by norm_num)

lemma pass_N (r : Params) (hc : ∀ n, Continuous ((A n).Ndensity r o T s))
    (hw : Dominated (U.W r o T s) (fun n => (A n).W r o T s))
    {M : ℝ} (hb : ∀ y ∈ Y, ∀ n, |(A n).W r o T s y| ≤ M) :
    IntegrableOn (U.Ndensity r o T s) Y ∧
    Tendsto (fun n => (A n).N r o T s) atTop (𝓝 (U.N r o T s)) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    (r.N_cont s).continuousOn
  refine pass_integral (fun n => (hc n).aestronglyMeasurable) ?_ (intY B) ?_
  · filter_upwards [hw.pointwise] with y hy
    exact (((r.N_cont s).tendsto _).comp hy).mul_const (r.rho y)
  · filter_upwards [aey] with y hy
    intro n
    unfold Ndensity
    rw [norm_mul,Real.norm_eq_abs (r.rho y),abs_of_pos (r.rho_pos hy)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (r.rho_le hy)).trans
      (hB _ (abs_le.mp (hb y hy n)))

end Field

namespace Approx
variable {r : Params} {o T s : ℝ} {D : CauchyData} {u F : ℝ × ℝ → ℝ}
    {A : ℕ → CauchyData} {G : ℕ → ℝ × ℝ → ℝ} (h : Approx r o T D u F A G)
include h

lemma char_dom (hs : beginTime T ≤ s) {b : ℝ} (hb : b = -1 ∨ b = 1) :
    Dominated (fun y => characteristic D F b (point o T s y))
      (fun n y => characteristic (A n) (G n) b (point o T s y)) := by
  let a := o + b * (T - rad s)
  have hsub : base a (rad s) ⊆ base o T := by
    have h' := rad_le h.pos hs
    apply Ioo_subset_Ioo <;> unfold a <;> rcases hb with rfl | rfl <;> linarith
  have hd := h.dat.der.shift (rad_pos s) hsub
  have hv := h.dat.vel.shift (rad_pos s) hsub
  obtain ⟨M,hm⟩ := h.line_bound b
  have hl : Dominated (fun y => lineInt F b (point o T s y))
      (fun n y => lineInt (G n) b (point o T s y)) :=
    Dominated.of_bound (M := M) (fun _ hy => hm _ (point_mem h.pos hs hy))
      (fun _ hy => h.line_limit _ (point_mem h.pos hs hy))
  apply ((((hd.add (hv.scale b)).add (hl.scale b)).div 2)).congr
  · intro y _
    dsimp only [characteristic,point]
    rw [show o+y*rad s+b*(T-rad s) = a+y*rad s by unfold a; ring]
  · intro n y _
    dsimp only [characteristic,point]
    rw [show o+y*rad s+b*(T-rad s) = a+y*rad s by unfold a; ring]

lemma pass (hs : beginTime T ≤ s) (ht : 1 ≤ s) :
    let Z := actual r D u
    let B := fun n => linearField (A n) (G n)
    (IntegrableOn (Z.Qdensity r o T s) Y ∧
      Tendsto (fun n => (B n).Q r o T s) atTop (𝓝 (Z.Q r o T s))) ∧
    (IntegrableOn (Z.Ndensity r o T s) Y ∧
      Tendsto (fun n => (B n).N r o T s) atTop (𝓝 (Z.N r o T s))) := by
  let Z := actual r D u
  let B := fun n => linearField (A n) (G n)
  have hmem (y) (hy : y ∈ Y) : point o T s y ∈ cone o T := point_mem h.pos hs hy
  obtain ⟨M,hM,hm⟩ := h.bounded
  have hu : Dominated (fun y => u (point o T s y))
      (fun n y => linearSol (A n) (G n) (point o T s y)) :=
    Dominated.of_bound (M := M) (fun y hy => (hm _ (hmem y hy)).2)
      (fun y hy => h.limit (hmem y hy))
  have hl := h.char_dom hs (Or.inl (rfl : (-1:ℝ) = -1))
  have hr := h.char_dom hs (Or.inr (rfl : (1:ℝ) = 1))
  have hx : Dominated (fun y => Z.x (point o T s y))
      (fun n y => (B n).x (point o T s y)) :=
    (hl.add hr).congr (fun y hy => h.ext.xeq _ (hmem y hy)) (fun _ _ _ => rfl)
  have ht' : Dominated (fun y => Z.t (point o T s y))
      (fun n y => (B n).t (point o T s y)) :=
    (hr.sub hl).congr (fun y hy => h.ext.teq _ (hmem y hy)) (fun _ _ _ => rfl)
  have hw : Dominated (Z.W r o T s) (fun n => (B n).W r o T s) := hu.div (r.phi s)
  have hh : Dominated (Z.H r o T s) (fun n => (B n).H r o T s) :=
    (hx.scale (rad s)).div (r.phi s)
  have hv : Dominated (Z.V r o T s) (fun n => (B n).V r o T s) :=
    ((((ht'.scale (rad s)).div (r.phi s)).sub hh.scale_y).sub (hw.scale (r.mu s)))
  have hc (n) : Continuous ((B n).Qdensity r o T s) :=
    (((h.nice n).some.smooth.slice r o T s).cq r).mul r.rho_cont
  have hn (n) : Continuous ((B n).Ndensity r o T s) :=
    ((r.N_cont s).comp ((h.nice n).some.smooth.slice r o T s).cw).mul r.rho_cont
  refine ⟨Field.pass_Q hc hw hh hv,Field.pass_N r hn hw (M := M) ?_⟩
  intro y hy n
  have hp := r.phi_pos (show 0 < s by linarith)
  unfold Field.W
  rw [abs_div,abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) (r.phi_one ht)).trans ((hm _ (hmem y hy)).2 n)

end Approx
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

structure Certified (r : Params) (c : Schedule) (Z : Field) (o T : ℝ) : Prop where
  fits : Fits r.p c (Z.Q r o T) (Z.N r o T)
  int : ∀ s, c.start ≤ s → IntegrableOn (Z.Qdensity r o T s) Y ∧
      IntegrableOn (Z.Ndensity r o T s) Y

theorem strict_cone {r : Params} {c : Schedule} {D : CauchyData} {u : ℝ × ℝ → ℝ}
    {T : ℝ → ℝ} {o b U N : ℝ} (hD : IsEnergyData D) (h : Solves r.p r.a D T u)
    (ht : T o = b) (hn : dataNorm D o b = N) (hb : 0 < b) (hb' : b ≤ 1)
    (hs : 1 ≤ beginTime b) (he : SmoothEstimate r b (2*N^2+20) c)
    (hlo : b/2 ≤ U) (hhi : U < b) : Certified r c (actual r D u) o U := by
  have hU : 0 < U := by linarith
  have hU' := hhi.le.trans hb'
  obtain ⟨F,hF⟩ := extend o h (show U < T o by rwa [ht])
  obtain ⟨G,hG⟩ := approx_force hF.cont
  obtain ⟨A,hA⟩ := data_approx hD o hU'
  have ha : Approx r o U D u F A G := ⟨hF,hA,hG,hU,hU'⟩
  have hd := data_mono hhi.le (data_integrable hD o hb')
  rw [dataSq_eq (D := D) (o := o) (T := b),hn] at hd
  let V := fun n => linearField (A n) (G n)
  have hv : ∀ᶠ n in atTop, Fits r.p c ((V n).Q r o U) ((V n).N r o U) := by
    filter_upwards [ha.eventually_sol] with n hn'
    apply he.2 o U hlo hhi.le (A n) (G n) (ha.nice n).some _ hn'
    linarith only [hd,hA.norm_bound hD hU hU' n]
  have hw := time_window hb hlo hhi.le
  have ht' (s) (hts : c.start ≤ s) : beginTime U ≤ s := by
    rw [he.1] at hts
    linarith only [hw.2,hts]
  have hp (s) (hts : c.start ≤ s) := ha.pass (ht' s hts)
    (hs.trans (hw.1.trans (ht' _ hts)))
  refine ⟨?_,fun s ht'' => ⟨(hp s ht'').1.1,(hp s ht'').2.1⟩⟩
  exact Fits.limit (σ := fun _ x => x) hv (fun _ _ => tendsto_const_nhds)
    (fun _ h' => Eventually.of_forall fun _ => h') (fun x hx => (hp x hx).1.2)
    (fun x hx => (hp x hx).2.2)
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open scoped ENNReal

def dilate (k : ℝ) (f : ℝ → ℝ) := (Ioo (-k) k).indicator (fun y => f (y/k))

lemma dilated_mem {k y : ℝ} (hk : 0 < k) (hy : y ∈ Ioo (-k) k) : y/k ∈ Y :=
  ⟨(lt_div_iff₀ hk).mpr (by linarith only [hy.1]),(div_lt_iff₀ hk).mpr (by linarith only [hy.2])⟩

lemma dilate_integral {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1) {f : ℝ → ℝ} (hf : IntegrableOn f Y) :
    IntegrableOn (dilate k f) Y ∧ (∫ y in Y, dilate k f y) = k * ∫ y in Y, f y := by
  have hi : Ioo (-k) k ⊆ Y := Ioo_subset_Ioo (neg_le_neg hk') hk'
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr hf
  have hkk : -k ≤ k := by linarith
  unfold dilate
  constructor
  · rw [integrableOn_indicator_iff measurableSet_Ioo,inter_eq_left.mpr hi]
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hkk).mp
    simpa only [div_eq_mul_inv, inv_inv,one_mul,neg_one_mul] using
      h.comp_mul_right (c := k⁻¹)
  · rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hi,
      ← open_integral hkk,intervalIntegral.integral_comp_div f hk.ne',
      neg_div,div_self hk.ne',open_integral (by norm_num : (-1:ℝ) ≤ 1),smul_eq_mul]

lemma fatou_dominated {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {M C : ℝ}
    (hi : ∀ n, IntegrableOn (F n) Y)
    (hb : ∀ n, (∫ y in Y, F n y) ≤ M)
    (hc : ∀ n, ∀ y ∈ Y, 0 ≤ F n y ∧ F n y ≤ C * f y)
    (ht : ∀ y ∈ Y, Tendsto (fun n => F n y) atTop (𝓝 (f y))) :
    IntegrableOn f Y ∧ Tendsto (fun n => ∫ y in Y, F n y) atTop (𝓝 (∫ y in Y, f y)) := by
  have hl := aey.mono ht
  have hm := fun n => (hi n).aestronglyMeasurable
  have he (n) : (∫⁻ y in Y, ‖F n y‖ₑ) ≤ ENNReal.ofReal M := by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hi n).norm
      (Eventually.of_forall (fun y => norm_nonneg _))
    simp only [ofReal_norm_eq_enorm] at h1
    have h2 : (∫ y in Y, ‖F n y‖) = ∫ y in Y, F n y := by
      apply integral_congr_ae
      filter_upwards [aey] with y hy
      exact Real.norm_of_nonneg (hc n y hy).1
    rw [← h1,h2]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hf : IntegrableOn f Y := by
    apply integrable_of_tendsto hl hm
    suffices liminf (fun n => ∫⁻ y in Y, ‖F n y‖ₑ) atTop ≤ ENNReal.ofReal M from
      (this.trans_lt ENNReal.ofReal_lt_top).ne
    rw [liminf_eq]
    apply sSup_le
    intro b hb'
    obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, b ≤ ∫⁻ y in Y, ‖F n y‖ₑ from hb').exists
    exact hn.trans (he n)
  refine ⟨hf,tendsto_integral_of_dominated_convergence _ hm (hf.const_mul C) ?_ hl⟩
  intro n
  filter_upwards [aey] with y hy
  rw [Real.norm_of_nonneg (hc n y hy).1]
  exact (hc n y hy).2

lemma dilated_limit {k : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {M C : ℝ}
    (hk : Tendsto k atTop (𝓝 1)) (hf : ∀ y ∈ Y, 0 ≤ C*f y)
    (ht : ∀ y ∈ Y, Tendsto (fun n => G n (y/k n)) atTop (𝓝 (f y)))
    (hh : ∀ᶠ n in atTop, 0 < k n ∧ k n ≤ 1 ∧ IntegrableOn (G n) Y ∧
      (∫ y in Y, G n y) ≤ M ∧ ∀ y ∈ Ioo (-(k n)) (k n), 0 ≤ G n (y/k n) ∧ G n (y/k n) ≤ C*f y) :
    IntegrableOn f Y ∧ Tendsto (fun n => ∫ y in Y, G n y) atTop (𝓝 (∫ y in Y, f y)) := by
  obtain ⟨m,hm⟩ := hh.exists_forall_of_atTop
  let F := fun n => dilate (k (n+m)) (G (n+m))
  have hu (n : ℕ) := hm (n+m) (Nat.le_add_left m n)
  have hi (n) := dilate_integral (hu n).1 (hu n).2.1 (hu n).2.2.1
  have hb (n) : (∫ y in Y, F n y) ≤ max 0 M := by
    unfold F
    rw [(hi n).2]
    have hm' := le_max_left (0:ℝ) M
    exact (mul_le_mul_of_nonneg_left ((hu n).2.2.2.1.trans (le_max_right _ _))
      (hu n).1.le).trans (mul_le_of_le_one_left hm' (hu n).2.1)
  have hc (n) (y) (hy : y ∈ Y) : 0 ≤ F n y ∧ F n y ≤ C*f y := by
    unfold F dilate
    by_cases h : y ∈ Ioo (-(k (n+m))) (k (n+m))
    · rw [indicator_of_mem h]
      exact (hu n).2.2.2.2 y h
    · rw [indicator_of_notMem h]
      exact ⟨le_rfl,hf y hy⟩
  have ht' (y) (hy : y ∈ Y) : Tendsto (fun n => F n y) atTop (𝓝 (f y)) := by
    apply ((ht y hy).comp (tendsto_add_atTop_nat m)).congr'
    have hy' : |y| < 1 := abs_lt.mpr hy
    filter_upwards [(hk.comp (tendsto_add_atTop_nat m)).eventually (lt_mem_nhds hy')]
      with n hn
    have hh' : y ∈ Ioo (-(k (n+m))) (k (n+m)) := abs_lt.mp hn
    exact (indicator_of_mem hh' (fun z => G (n+m) (z/k (n+m)))).symm
  obtain ⟨hi',hl⟩ := fatou_dominated (fun n => (hi n).1) hb hc ht'
  refine ⟨hi', (tendsto_add_atTop_iff_nat m).mp ?_⟩
  have hg := hl.div (hk.comp (tendsto_add_atTop_nat m)) (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at hg
  apply hg.congr'
  filter_upwards with n
  change (∫ y in Y, dilate (k (n+m)) (G (n+m)) y) / k (n+m) = _
  rw [(hi n).2,mul_div_cancel_left₀ _ (hu n).1.ne']

end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Params
variable (r : Params)
lemma phi_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : r.phi s ≤ r.phi t := by
  rw [phi_eq,phi_eq]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst r.ap.le))
    (Real.rpow_le_rpow hs.le hst r.bp.le) (Real.rpow_pos_of_pos hs _).le (Real.exp_pos _).le

lemma coeff_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : r.coeff t ≤ r.coeff s := by
  have h := Real.exp_le_exp.mpr (neg_le_neg hst)
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Real.exp_pos _).le h 2)
    (sq_pos_of_pos (r.phi_pos hs)) (pow_le_pow_left₀ (r.phi_pos hs).le (r.phi_mono hs hst) 2)

def comparison := 4 + 3 * (r.al+r.be)^2 / r.massCoeff
lemma comparison_pos : 0 < r.comparison := by
  have := r.mass_pos
  unfold comparison
  positivity
end Params

namespace Field
variable (U : Field) (r : Params) (o T s : ℝ)
lemma Q_nonneg {y : ℝ} (hy : y ∈ Y) : 0 ≤ U.Qdensity r o T s y := by
  have := g_pos hy
  have := r.rho_pos hy
  have := r.mass_pos
  unfold Qdensity
  positivity
lemma N_nonneg (hs : 0 < s) {y : ℝ} (hy : y ∈ Y) : 0 ≤ U.Ndensity r o T s y :=
  mul_nonneg (r.N_nonneg hs _) (r.rho_pos hy).le

lemma N_repr (hs : 0 < s) (y : ℝ) :
    U.Ndensity r o T s y = r.coeff s * r.G (U.u (point o T s y)) * r.rho y := by
  unfold Ndensity Params.N W
  rw [mul_div_cancel₀ _ (r.phi_pos hs).ne']
end Field

structure Rescale (T T' s t k : ℝ) : Prop where
  pos : 0 < k
  le : k ≤ 1
  time : 1 ≤ s
  later : s ≤ t
  radEq : rad t = k * rad s
  fix : T' - rad t = T - rad s

namespace Rescale
variable {T T' s t k : ℝ} (h : Rescale T T' s t k)

include h
lemma point_eq (o y : ℝ) : point o T' t (y/k) = point o T s y := by
  simp only [point,h.fix]
  rw [h.radEq,← mul_assoc,div_mul_cancel₀ _ h.pos.ne']

lemma weight_le (r : Params) {y : ℝ} (hy : y ∈ Ioo (-k) k) :
    g (y/k) ≤ g y ∧ r.rho (y/k) ≤ r.rho y := by
  have hg : g (y/k) ≤ g y := by
    unfold g
    rw [div_pow]
    exact sub_le_sub_left (le_div_self (sq_nonneg _) (sq_pos_of_pos h.pos)
      (pow_le_one₀ h.pos.le h.le)) _
  exact ⟨hg,Real.rpow_le_rpow (g_pos (dilated_mem h.pos hy)).le hg r.ap.le⟩

lemma N_le (U : Field) (r : Params) (o : ℝ) {y : ℝ} (hy : y ∈ Ioo (-k) k) :
    U.Ndensity r o T' t (y/k) ≤ 1 * U.Ndensity r o T s y := by
  have hs : 0 < s := by linarith [h.time]
  rw [Field.N_repr _ _ _ _ _ (hs.trans_le h.later),Field.N_repr _ _ _ _ _ hs,
    h.point_eq,one_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (r.coeff_anti hs h.later) (r.G_nonneg _))
    (h.weight_le r hy).2 (r.rho_pos (dilated_mem h.pos hy)).le
    (mul_nonneg (r.coeff_pos hs).le (r.G_nonneg _))

lemma drift (r : Params) : |k * r.mu s - r.mu t| ≤ r.al + r.be := by
  have hs : 0 < s := by linarith [h.time]
  have ht := h.time.trans h.later
  have h1 := mul_le_of_le_one_left (r.mu_pos hs).le h.le
  have h2 := mul_nonneg h.pos.le (r.mu_pos hs).le
  have h3 := r.mu_pos (hs.trans_le h.later)
  have h4 : r.mu t ≤ r.al + r.be := add_le_add le_rfl (div_le_self r.bp.le ht)
  have h5 : r.mu s ≤ r.al + r.be := add_le_add le_rfl (div_le_self r.bp.le h.time)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma mix {y : ℝ} (hy : y ∈ Ioo (-k) k) : ((k-1)*y)^2 ≤ g y := by
  have hk : |y| ≤ k := (abs_lt.mpr hy).le
  have h₁ : y^2 ≤ k^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hk 2
  have h₂ := pow_le_one₀ h.pos.le h.le (n := 2)
  rw [mul_pow]
  unfold g
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₂) (sq_nonneg (k-1)),
    h₁,mul_le_mul_of_nonneg_left h.le h.pos.le]

lemma V_sq (U : Field) (r : Params) (o : ℝ) {y : ℝ} (hy : y ∈ Ioo (-k) k) :
    U.V r o T' t (y/k)^2 ≤
      3 * (U.V r o T s y ^ 2 + g y * U.H r o T s y ^ 2 +
        (r.al+r.be)^2 * U.W r o T s y ^ 2) := by
  let c := r.phi s / r.phi t
  have hs : 0 < s := by linarith [h.time]
  have hp := r.phi_pos hs
  have hp' := r.phi_pos (hs.trans_le h.later)
  have hk := h.pos
  have hc : 0 < c := div_pos hp hp'
  have hl : c ≤ 1 := (div_le_one hp').mpr (r.phi_mono hs h.later)
  have he : U.V r o T' t (y/k) =
      c * (k * U.V r o T s y + ((k-1)*y)*U.H r o T s y +
        (k*r.mu s-r.mu t)*U.W r o T s y) := by
    unfold Field.V Field.K Field.H Field.W c
    rw [h.point_eq, h.radEq]
    field_simp
    <;> ring
  rw [he,mul_pow]
  apply (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc.le hl)).trans
  have hh (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  apply (hh _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_pow k, mul_pow ((k-1)*y), mul_pow (k*r.mu s-r.mu t)]
  have hd : (k*r.mu s-r.mu t)^2 ≤ (r.al+r.be)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.drift r) 2
  exact add_le_add (add_le_add
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h.pos.le h.le))
    (mul_le_mul_of_nonneg_right (h.mix hy) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right hd (sq_nonneg _))

lemma Q_le (U : Field) (r : Params) (o : ℝ) {y : ℝ} (hy : y ∈ Ioo (-k) k) :
    U.Qdensity r o T' t (y/k) ≤ r.comparison * U.Qdensity r o T s y := by
  have hs : 0 < s := by linarith [h.time]
  have hp := r.phi_pos hs
  have hp' := r.phi_pos (hs.trans_le h.later)
  have hw : U.W r o T' t (y/k)^2 ≤ U.W r o T s y ^2 := by
    unfold Field.W
    rw [h.point_eq,div_pow,div_pow]
    exact div_le_div₀ (sq_nonneg _) le_rfl (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le (r.phi_mono hs h.later) 2)
  have hh : U.H r o T' t (y/k)^2 ≤ U.H r o T s y ^2 := by
    unfold Field.H
    rw [h.point_eq,div_pow,div_pow,mul_pow,mul_pow]
    have hrad : rad t ≤ rad s := Real.exp_le_exp.mpr (neg_le_neg h.later)
    exact div_le_div₀
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos t).le hrad 2) (sq_nonneg _))
      (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le (r.phi_mono hs h.later) 2)
  have hg := (g_pos (dilated_mem h.pos hy)).le
  have hg' := hg.trans (h.weight_le r hy).1
  have hmh := mul_le_mul (h.weight_le r hy).1 hh (sq_nonneg _) hg'
  have hM := r.mass_pos
  have hx : 4 ≤ r.comparison := le_add_of_nonneg_right (by positivity)
  have he : r.comparison * r.massCoeff = 4*r.massCoeff+3*(r.al+r.be)^2 := by
    unfold Params.comparison
    field_simp
    <;> ring
  unfold Field.Qdensity
  rw [← mul_assoc r.comparison]
  apply mul_le_mul _ (h.weight_le r hy).2 (r.rho_pos (dilated_mem h.pos hy)).le
    (by have := r.comparison_pos; positivity)
  linarith only [hmh, h.V_sq U r o hy,mul_le_mul_of_nonneg_left hw hM.le,
    mul_le_mul_of_nonneg_right hx (mul_nonneg hg' (sq_nonneg (U.H r o T s y))),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (U.V r o T s y)),
    congrArg (fun x => x * U.W r o T s y ^ 2) he,
    sq_nonneg (U.V r o T s y),mul_nonneg hM.le (sq_nonneg (U.W r o T s y))]

end Rescale
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

namespace Field
variable {T s : ℝ} {b t k : ℕ → ℝ}

lemma density_limit (U : Field) (r : Params) (o y : ℝ) (hs : 0 < s)
    (hk : Tendsto k atTop (𝓝 1)) (ht : Tendsto t atTop (𝓝 s))
    (he : ∀ᶠ n in atTop, Rescale T (b n) s (t n) (k n)) :
    Tendsto (fun n => U.Qdensity r o (b n) (t n) (y/k n)) atTop (𝓝 (U.Qdensity r o T s y)) ∧
    Tendsto (fun n => U.Ndensity r o (b n) (t n) (y/k n)) atTop (𝓝 (U.Ndensity r o T s y)) := by
  have hy : Tendsto (fun n => y/k n) atTop (𝓝 y) := by
    have hh := (tendsto_const_nhds (x := y)).div hk (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at hh
    exact hh
  have hpoint (f : ℝ × ℝ → ℝ) : Tendsto
      (fun n => f (point o (b n) (t n) (y/k n))) atTop (𝓝 (f (point o T s y))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with i hi
    rw [hi.point_eq]
  have hφ : Tendsto (fun n => r.phi (t n)) atTop (𝓝 (r.phi s)) :=
    (r.phi_deriv hs).continuousAt.tendsto.comp ht
  have hrad : Tendsto (fun n => rad (t n)) atTop (𝓝 (rad s)) :=
    (rad_deriv s).continuousAt.tendsto.comp ht
  have hμ : Tendsto (fun n => r.mu (t n)) atTop (𝓝 (r.mu s)) :=
    (r.mu_deriv hs).continuousAt.tendsto.comp ht
  have hw := (hpoint U.u).div hφ (r.phi_pos hs).ne'
  have hh := (hrad.mul (hpoint U.x)).div hφ (r.phi_pos hs).ne'
  have hv := (((hrad.mul (hpoint U.t)).div hφ (r.phi_pos hs).ne').sub
    (hy.mul hh)).sub (hμ.mul hw)
  have hρ := (r.rho_cont.tendsto y).comp hy
  constructor
  · exact ((((((g_cont.tendsto y).comp hy).mul (hh.pow 2)).add (hv.pow 2)).add
      ((hw.pow 2).const_mul r.massCoeff)).div_const 2).mul hρ
  · rw [U.N_repr r o T s hs]
    have hc := (r.coeff_deriv hs).continuousAt.tendsto.comp ht
    apply ((hc.mul_const (r.G (U.u (point o T s y)))).mul hρ).congr'
    filter_upwards [he] with n hn
    rw [Field.N_repr _ _ _ _ _ (hs.trans_le hn.later),hn.point_eq]
    rfl

end Field

namespace Certified
variable {r : Params} {c : Schedule} {U : Field} {o T s : ℝ} {b t k : ℕ → ℝ}

lemma transfer (hh : ∀ n, Certified r c U o (b n)) (hs : c.start ≤ s) (hs' : 1 ≤ s)
    (hk : Tendsto k atTop (𝓝 1)) (ht : Tendsto t atTop (𝓝 s))
    (he : ∀ᶠ n in atTop, Rescale T (b n) s (t n) (k n)) :
    (IntegrableOn (U.Qdensity r o T s) Y ∧
      Tendsto (fun n => U.Q r o (b n) (t n)) atTop (𝓝 (U.Q r o T s))) ∧
    (IntegrableOn (U.Ndensity r o T s) Y ∧
      Tendsto (fun n => U.N r o (b n) (t n)) atTop (𝓝 (U.N r o T s))) := by
  have hs0 : 0 < s := by linarith
  have hl (y : ℝ) := U.density_limit r o y hs0 hk ht he
  constructor
  · refine dilated_limit (G := fun n => U.Qdensity r o (b n) (t n))
      (C := r.comparison) (M := c.bound) hk
      (fun y hy => mul_nonneg r.comparison_pos.le (U.Q_nonneg r o T s hy))
      (fun y _ => (hl y).1) ?_
    filter_upwards [he] with n hn
    have hn' := hs.trans hn.later
    exact ⟨hn.pos,hn.le,((hh n).int _ hn').1,((hh n).fits.size _ hn').1,fun _ hy =>
      ⟨U.Q_nonneg _ _ _ _ (dilated_mem hn.pos hy),hn.Q_le U r o hy⟩⟩
  · refine dilated_limit (G := fun n => U.Ndensity r o (b n) (t n))
      (C := 1) (M := c.bound) hk
      (fun y hy => mul_nonneg zero_le_one (U.N_nonneg r o T s hs0 hy))
      (fun y _ => (hl y).2) ?_
    filter_upwards [he] with n hn
    have hn' := hs.trans hn.later
    exact ⟨hn.pos,hn.le,((hh n).int _ hn').2,((hh n).fits.size _ hn').2,fun _ hy =>
      ⟨U.N_nonneg _ _ _ _ (hs0.trans_le hn.later) (dilated_mem hn.pos hy),
        hn.N_le U r o hy⟩⟩

def smaller (T : ℝ) (n : ℕ) := T - T/2*tol n
def leftRad (T : ℝ) (n : ℕ) (s : ℝ) := rad s - T/2*tol n
def nextTime (T : ℝ) (n : ℕ) (s : ℝ) := beginTime (leftRad T n s)
def ratio (T : ℝ) (n : ℕ) (s : ℝ) := leftRad T n s / rad s

lemma smaller_range (hT : 0 < T) (n : ℕ) : T/2 ≤ smaller T n ∧ smaller T n < T := by
  unfold smaller
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (tol_one n) hT.le]
  · exact sub_lt_self _ (mul_pos (by positivity) (tol_pos n))

lemma left_lim (T s : ℝ) : Tendsto (fun n => leftRad T n s) atTop (𝓝 (rad s)) := by
  simpa [leftRad] using (tol_lim.const_mul (T/2)).const_sub (rad s)

lemma time_lim (T s : ℝ) : Tendsto (fun n => nextTime T n s) atTop (𝓝 s) := by
  have hh := ((left_lim T s).log (rad_pos s).ne').neg
  rw [show -Real.log (rad s) = s from start_rad s] at hh
  exact hh

lemma ratio_lim (T s : ℝ) : Tendsto (fun n => ratio T n s) atTop (𝓝 1) := by
  have hh := (left_lim T s).div_const (rad s)
  rw [div_self (rad_pos s).ne'] at hh
  exact hh

lemma rescale (hT : 0 < T) (hs : 1 ≤ s) :
    ∀ᶠ n in atTop, Rescale T (smaller T n) s (nextTime T n s) (ratio T n s) := by
  filter_upwards [(left_lim T s).eventually (lt_mem_nhds (rad_pos s))] with n hn
  have hr : leftRad T n s ≤ rad s :=
    sub_le_self _ (mul_nonneg (by positivity) (tol_pos n).le)
  have he : rad (nextTime T n s) = leftRad T n s := rad_start hn
  refine ⟨div_pos hn (rad_pos s),(div_le_one (rad_pos _)).mpr hr,hs,?_,?_,?_⟩
  · exact (show s = -Real.log (rad s) from (start_rad s).symm).le.trans
      (neg_le_neg (Real.log_le_log hn hr))
  · rw [he,ratio,div_mul_cancel₀ _ (rad_pos _).ne']
  · rw [he,smaller,leftRad]
    ring

theorem enlarge (hT : 0 < T) (hc : 1 ≤ c.start)
    (h : ∀ b, T/2 ≤ b → b < T → Certified r c U o b) :
    Certified r c U o T := by
  have hh (n : ℕ) := h _ (smaller_range hT n).1 (smaller_range hT n).2
  have ht (x) (hx : c.start ≤ x) := transfer hh hx (hc.trans hx) (ratio_lim T x)
    (time_lim T x) (rescale hT (hc.trans hx))
  refine ⟨?_, fun s hs => ⟨(ht s hs).1.1,(ht s hs).2.1⟩⟩
  refine Fits.limit (U := fun n => U.Q r o (smaller T n)) (V := fun n => U.N r o (smaller T n))
    (σ := nextTime T) (Eventually.of_forall (fun n => (hh n).fits))
    (fun x _ => time_lim T x) ?_ (fun x hx => (ht x hx).1.2) (fun x hx => (ht x hx).2.2)
  exact fun x hx => (rescale hT (hc.trans hx)).mono fun _ hn => hx.trans hn.later

end Certified
end HamzaZaag
end

noncomputable section

open Filter Set MeasureTheory Topology

namespace HamzaZaag

open OMA.S_arxiv_2611_16004

lemma point_inside {T : ℝ → ℝ} {o b s y : ℝ} (ht : LipschitzWith 1 T)
    (he : T o = b) (hb : 0 < b) (hs : beginTime b ≤ s) (hy : y ∈ Y) :
    point o b s y ∈ influenceDomain T := by
  have hv := ht.dist_le_mul (o+y*rad s) o
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,add_sub_cancel_left,abs_mul,
    abs_of_pos (rad_pos s),he] at hv
  have hl := mul_lt_mul_of_pos_right (abs_lt.mpr hy : |y| < 1) (rad_pos s)
  refine ⟨sub_nonneg.mpr (rad_le hb hs),?_⟩
  change b - rad s < T (o+y*rad s)
  linarith only [hv,hl,neg_le_abs (T (o+y*rad s)-b)]

def totalCoeff (r : Params) := 2 + 2/r.massCoeff
lemma totalCoeff_pos (r : Params) : 0 < totalCoeff r := by
  have := r.mass_pos
  unfold totalCoeff
  positivity

lemma total_bound {r : Params} {D : CauchyData} {T : ℝ → ℝ} {u : Solution} {o b s : ℝ}
    (h : Solves r.p r.a D T u) (he : T o = b) (hb : 0 < b) (hs : beginTime b ≤ s)
    (hi : IntegrableOn ((actual r D u).Qdensity r o b s) Y) :
    let Q₁ := fun y => quadraticDensity r.p 1 1 (similarityState r.p r.a D u o b s y) y
    IntegrableOn Q₁ Y ∧ (∫ y in Y, Q₁ y) ≤ totalCoeff r * (actual r D u).Q r o b s := by
  let Z := actual r D u
  let M := fun y => Z.W r o b s y ^ 2 * r.rho y
  have hw : ContinuousOn (Z.W r o b s) Y := by
    have hp : Continuous (point o b s) := by unfold point; fun_prop
    have hm : MapsTo (point o b s) Y (influenceDomain T) :=
      fun y hy => point_inside h.1 he hb hs hy
    exact (h.2.2.1.comp hp.continuousOn hm).div_const _
  have hc : ContinuousOn M Y := (hw.pow 2).mul r.rho_cont.continuousOn
  have hM (y : ℝ) (hy : y ∈ Y) :
      0 ≤ M y ∧ M y ≤ (2/r.massCoeff) * Z.Qdensity r o b s y := by
    have hg := g_pos hy
    have hρ := r.rho_pos hy
    refine ⟨mul_nonneg (sq_nonneg _) hρ.le,?_⟩
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ r.mass_pos).mpr
    unfold M Field.Qdensity
    linarith only [mul_nonneg (mul_nonneg hg.le (sq_nonneg (Z.H r o b s y))) hρ.le,
      mul_nonneg (sq_nonneg (Z.V r o b s y)) hρ.le]
  have hmi : IntegrableOn M Y := by
    apply (hi.const_mul (2/r.massCoeff)).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [aey] with y hy
    rw [Real.norm_of_nonneg (hM y hy).1]
    exact (hM y hy).2
  let q := fun y => quadraticDensity r.p 1 1 (similarityState r.p r.a D u o b s y) y
  have hq (y) : q y = 2*Z.Qdensity r o b s y + (1-r.massCoeff) * M y := by
    unfold q
    rw [Field.actual_state]
    dsimp only [quadraticDensity,M,Z,Field.Qdensity,similarityWeight,Params.rho,Params.al,g]
    ring
  have hqi : IntegrableOn q Y := by
    rw [funext hq]
    exact (hi.const_mul _).add (hmi.const_mul _)
  refine ⟨hqi,?_⟩
  change (∫ y in Y, q y) ≤ totalCoeff r * ∫ y in Y, Z.Qdensity r o b s y
  rw [← integral_const_mul]
  apply setIntegral_mono_on hqi (hi.const_mul _) measurableSet_Ioo
  intro y hy
  rw [hq]
  unfold totalCoeff
  linarith only [(hM y hy).2,mul_nonneg r.mass_pos.le (hM y hy).1]

theorem energy_of_certified {r : Params} {D : CauchyData} {T : ℝ → ℝ} {u : Solution}
    {o b : ℝ} {c : Schedule} (h : Solves r.p r.a D T u) (he : T o = b)
    (hb : 0 < b) (hs : 1 ≤ beginTime b) (hc : c.start = 2 - Real.log b)
    (hz : Certified r c (actual r D u) o b) :
    HasEnergyBounds r.p r.a D u o b ((totalCoeff r+1)*c.bound) := by
  obtain ⟨E,hE,lq,ln⟩ := hz.fits.limits r.hp
  constructor
  · intro s ht
    have h₀ : beginTime b ≤ s := by unfold beginTime; linarith
    have h₁ : 0 < s := by linarith
    have h₂ : c.start ≤ s := by rwa [hc]
    obtain ⟨hi,hj⟩ := hz.int s h₂
    obtain ⟨hq,hl⟩ := total_bound h he hb h₀ hi
    obtain ⟨hq',hn'⟩ := hz.fits.size s h₂
    dsimp only
    simp only [Field.actual_N r o b s _ D u h₁]
    refine ⟨hq.add hj,?_⟩
    rw [integral_add hq hj]
    exact (add_le_add (hl.trans (mul_le_mul_of_nonneg_left hq' (totalCoeff_pos r).le))
      hn').trans_eq (by ring)
  · refine ⟨E,hE,lq.congr' ?_,ln.congr' ?_⟩
    · filter_upwards with s
      exact setIntegral_congr_fun measurableSet_Ioo
        (fun y _ => (Field.actual_Q r o b s y D u).symm)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s ht
      exact setIntegral_congr_fun measurableSet_Ioo
        (fun y _ => (Field.actual_N r o b s y D u ht).symm)

theorem bound_all (r : Params) :
    ∃ Tstar : ℝ, 0 < Tstar ∧ Tstar < 1 ∧
      ∀ T₀ : ℝ, 0 < T₀ → T₀ ≤ Tstar → ∀ N : ℝ, 0 ≤ N →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : CauchyData) (T : ℝ → ℝ)
            (u : Solution) (x₀ : ℝ),
          IsEnergyData D → Solves r.p r.a D T u →
          T x₀ = T₀ → dataNorm D x₀ T₀ = N →
          HasEnergyBounds r.p r.a D u x₀ T₀ K := by
  obtain ⟨Tstar,hpos,hsmall,hall⟩ := smooth_estimate r
  refine ⟨Tstar,hpos,hsmall,?_⟩
  intro b hb hle N _
  obtain ⟨hs,hsm⟩ := hall b hb hle
  obtain ⟨c,hc⟩ := hsm (2*N^2+20) (by positivity)
  refine ⟨(totalCoeff r+1)*c.bound,mul_nonneg
    (add_nonneg (totalCoeff_pos r).le zero_le_one) c.pos,?_⟩
  intro D T u o hD h he hn
  have hstart : 1 ≤ c.start := by rw [hc.1]; unfold beginTime at hs; linarith only [hs]
  have hh : Certified r c (actual r D u) o b := Certified.enlarge (r := r) (c := c) (U := actual r D u) (o := o) hb hstart
    (fun _ hlo hhi => strict_cone (r := r) (c := c) hD h he hn hb (hle.trans hsmall.le) hs hc hlo hhi)
  exact energy_of_certified (r := r) (c := c) h he hb hs hc.1 hh

end HamzaZaag

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_16004.main := by
  intro p a hp ha
  obtain ⟨Tstar,hpos,hsmall,hall⟩ := HamzaZaag.bound_all ⟨p,a,hp,ha⟩
  refine ⟨Tstar,hpos,hsmall,?_⟩
  intro b hb hle N hN
  obtain ⟨K,hK,h⟩ := hall b hb hle N hN
  exact ⟨K,hK,fun D T u o hd hu _ he hn => h D T u o hd hu.1 he hn⟩
end
