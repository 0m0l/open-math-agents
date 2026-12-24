import OMAStatements.S_mo_452120

noncomputable section
open MeasureTheory OMA.S_mo_452120
open scoped ENNReal RealInnerProductSpace
namespace Swirl

def amp (z : ℝ) := z ^ (-(7/8) : ℝ)
def H (w : ℝ) := 1 + 49/16*w
def J (w : ℝ) := -(7/8) - 15/8*(49/16)*w
def K (w : ℝ) := 7/8*(15/8) + 15/8*(23/8)*(49/16)*w

def profile (d s : ℝ) := (1-s) * (amp (d+s) * H (d/(d+s)))
def first (d s : ℝ) := (1-s) * (amp (d+s)/(d+s) * J (d/(d+s))) -
  amp (d+s) * H (d/(d+s))
def second (d s : ℝ) := (1-s) * (amp (d+s)/(d+s)^2 * K (d/(d+s))) -
  2 * (amp (d+s)/(d+s) * J (d/(d+s)))
def rate (d s : ℝ) := (1-s) * (amp (d+s)/(d+s) * (-J (d/(d+s)) - 49/16))
def residual (d s : ℝ) := rate d s - (10 * first d s + 4*s*second d s)

lemma amp_diff {z : ℝ} (hz : 0 < z) :
    HasDerivAt amp (-(7/8)*amp z/z) z := by
  have h := (hasDerivAt_id' z).rpow_const (p := (-(7/8) : ℝ)) (Or.inl hz.ne')
  unfold amp
  convert h using 1
  rw [Real.rpow_sub hz, Real.rpow_one]
  ring

lemma prof_diff {d s : ℝ} (hz : 0 < d+s) :
    HasDerivAt (profile d) (first d s) s := by
  have h := (hasDerivAt_id' s).const_add d
  have b := (amp_diff hz).comp s h
  have c := (((hasDerivAt_const s d).div h hz.ne').const_mul (49/16)).const_add 1
  convert ((hasDerivAt_id' s).const_sub 1).mul (b.mul c) using 1
  all_goals try rfl
  simp only [first, H, J, Function.comp_apply, Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

lemma first_diff {d s : ℝ} (hz : 0 < d+s) :
    HasDerivAt (first d) (second d s) s := by
  have h := (hasDerivAt_id' s).const_add d
  have b := (amp_diff hz).comp s h
  have v := (hasDerivAt_const s d).div h hz.ne'
  have c := (v.const_mul (49/16)).const_add 1
  have j := (v.const_mul (15/8*(49/16))).const_sub (-(7/8))
  convert (((hasDerivAt_id' s).const_sub 1).mul ((b.div h hz.ne').mul j)).sub
    (b.mul c) using 1
  all_goals try rfl
  simp only [second, J, K, Function.comp_apply, Pi.mul_apply, Pi.div_apply]
  field_simp
  ring

lemma time_diff {e t s : ℝ} (hz : 0 < e-t+s) :
    HasDerivAt (fun u => profile (e-u) s) (rate (e-t) s) t := by
  have v := (hasDerivAt_id' t).const_sub e
  have h := v.add_const s
  have b := (amp_diff hz).comp t h
  have c := ((v.div h hz.ne').const_mul (49/16)).const_add 1
  convert (b.mul c).const_mul (1-s) using 1
  all_goals try rfl
  simp only [rate, J, Function.comp_apply, Pi.div_apply]
  field_simp
  ring

end Swirl
end

noncomputable section
open MeasureTheory OMA.S_mo_452120
open scoped ENNReal RealInnerProductSpace
namespace Swirl

def R (i : Fin 3) : Space →L[ℝ] ℝ :=
  ![-EuclideanSpace.proj 1, EuclideanSpace.proj 0, 0] i

def rot (x : Space) : Space := WithLp.toLp 2 fun i => R i x

def vel (d : ℝ) (x : Space) : Space := profile d (‖x‖^2) • rot x
def force (d : ℝ) (x : Space) : Space :=
  residual d (‖x‖^2) • rot x + profile d (‖x‖^2)^2 • rot (rot x)

lemma rot_norm (x : Space) : ‖rot x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, rot, R, EuclideanSpace.proj]
  nlinarith [sq_nonneg (x 2)]

def unitVec (j : Fin 3) : Space := EuclideanSpace.single j 1

def Dir (j : Fin 3) (x : Space) (f : Space → ℝ) (a : ℝ) :=
  ∃ L : Space →L[ℝ] ℝ, HasFDerivAt f L x ∧ L (unitVec j) = a

variable {j : Fin 3} {x : Space} {f g : Space → ℝ} {a b : ℝ}

lemma Dir.val (h : Dir j x f a) : spatialDeriv j f x = a := by
  obtain ⟨L,hL,rfl⟩ := h
  rw [spatialDeriv, hL.fderiv]
  rfl

lemma Dir.mul (h : Dir j x f a) (k : Dir j x g b) :
    Dir j x (fun y => f y * g y) (a * g x + f x * b) := by
  obtain ⟨L,hL,rfl⟩ := h
  obtain ⟨M,hM,rfl⟩ := k
  exact ⟨_, hL.mul hM, by simp [mul_comm, add_comm]⟩

lemma Dir.add (h : Dir j x f a) (k : Dir j x g b) :
    Dir j x (fun y => f y + g y) (a+b) := by
  obtain ⟨L,hL,rfl⟩ := h
  obtain ⟨M,hM,rfl⟩ := k
  exact ⟨_, hL.add hM, rfl⟩

lemma dirConst (a : ℝ) : Dir j x (fun _ => a) 0 :=
  ⟨_, hasFDerivAt_const _ _, rfl⟩

lemma dirLin (L : Space →L[ℝ] ℝ) : Dir j x L (L (unitVec j)) :=
  ⟨_, L.hasFDerivAt, rfl⟩

lemma dirRad {h : ℝ → ℝ} (ha : HasDerivAt h a (‖x‖^2)) :
    Dir j x (fun y => h (‖y‖^2)) (a * (2*x j)) := by
  refine ⟨_, ha.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt, ?_⟩
  simp [unitVec, EuclideanSpace.inner_single_right]

lemma vel_D {d : ℝ} (hd : 0 < d) (i j : Fin 3) (x : Space) :
    spatialDeriv j (fun y => vel d y i) x =
      first d (‖x‖^2) * (2*x j) * R i x + profile d (‖x‖^2) * R i (unitVec j) :=
  ((dirRad (prof_diff (by positivity : 0 < d + ‖x‖^2))).mul (dirLin (R i))).val

lemma vel_DD {d : ℝ} (hd : 0 < d) (i j : Fin 3) (x : Space) :
    spatialDeriv j (spatialDeriv j (fun y => vel d y i)) x =
      (4*x j^2*second d (‖x‖^2) + 2*first d (‖x‖^2))*R i x +
        4*first d (‖x‖^2)*x j*R i (unitVec j) := by
  have hz : 0 < d + ‖x‖^2 := by positivity
  have co : Dir j x (fun y => y j) 1 := by
    refine ⟨_, (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt, ?_⟩
    change unitVec j j = 1
    simp [unitVec]
  rw [show spatialDeriv j (fun y => vel d y i) = _ from funext (vel_D hd i j)]
  rw [((((dirRad (first_diff hz)).mul ((dirConst 2).mul co)).mul (dirLin (R i))).add
    ((dirRad (prof_diff hz)).mul (dirConst (R i (unitVec j))))).val]
  ring

lemma rot_sum (x : Space) (i : Fin 3) :
    ∑ j, x j * R i (unitVec j) = R i x := by
  fin_cases i <;> simp [R, unitVec,
    EuclideanSpace.proj]

lemma lap {d : ℝ} (hd : 0 < d) (i : Fin 3) (x : Space) :
    (∑ j, spatialDeriv j (spatialDeriv j (fun y => vel d y i)) x) =
    (10*first d (‖x‖^2)+4*‖x‖^2*second d (‖x‖^2))*R i x := by
  simp_rw [vel_DD hd, mul_assoc (4*first d (‖x‖^2)) (x _)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
    ← Finset.mul_sum, ← Finset.mul_sum, rot_sum]
  simp
  ring

lemma tangent (x : Space) : ∑ j, R j x * x j = 0 := by
  simp [Fin.sum_univ_succ, R, EuclideanSpace.proj]
  ring

lemma transport {d : ℝ} (hd : 0 < d) (i : Fin 3) (x : Space) :
    (∑ j, vel d x j * spatialDeriv j (fun y => vel d y i) x) =
      profile d (‖x‖^2)^2 * R i (rot x) := by
  rw [← rot_sum (rot x) i]
  have hh := congrArg (fun y => 2 * profile d (‖x‖^2) * first d (‖x‖^2) * R i x * y)
    (tangent x)
  simp only [mul_zero] at hh
  rw [← zero_add (profile _ _ ^ 2 * _), ← hh, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [vel_D hd]
  change profile d _ * R j x * _ = _ + _ * (R j x * _)
  ring

end Swirl
end

noncomputable section
open MeasureTheory OMA.S_mo_452120
open scoped ENNReal RealInnerProductSpace
namespace Swirl

lemma div_zero {d : ℝ} (hd : 0 < d) (x : Space) :
    (∑ j, spatialDeriv j (fun y => vel d y j) x) = 0 := by
  simp_rw [vel_D hd]
  simp [Fin.sum_univ_succ, R, unitVec]
  ring

lemma smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {d : E → ℝ} {v : E → Space}
    (hd : ContDiffOn ℝ ⊤ d A) (hv : ContDiffOn ℝ ⊤ v A) (hp : ∀ x ∈ A, 0 < d x) :
    ContDiffOn ℝ ⊤ (fun x => vel (d x) (v x)) A ∧
    ContDiffOn ℝ ⊤ (fun x => force (d x) (v x)) A := by
  have hr : ContDiffOn ℝ ⊤ (fun x => rot (v x)) A :=
    contDiffOn_euclidean.mpr fun i => (R i).contDiff.comp_contDiffOn hv
  have hr' : ContDiffOn ℝ ⊤ (fun x => rot (rot (v x))) A :=
    contDiffOn_euclidean.mpr fun i => (R i).contDiff.comp_contDiffOn hr
  have hs := hv.norm_sq ℝ
  have hz := hd.add hs
  have hn : ∀ x ∈ A, d x + ‖v x‖^2 ≠ 0 :=
    fun x hx => (add_pos_of_pos_of_nonneg (hp x hx) (sq_nonneg _)).ne'
  have ha : ContDiffOn ℝ ⊤ (fun x => amp (d x + ‖v x‖^2)) A :=
    hz.rpow_const_of_ne hn
  have hw := hd.div hz hn
  have ha' := ha.div hz hn
  have ha'' := ha.div (hz.pow 2) (fun x hx => pow_ne_zero _ (hn x hx))
  have h1 : ContDiffOn ℝ ⊤ (fun x => H (d x / (d x + ‖v x‖^2))) A := by
    unfold H
    fun_prop
  have h2 : ContDiffOn ℝ ⊤ (fun x => J (d x / (d x + ‖v x‖^2))) A := by
    unfold J
    fun_prop
  have h3 : ContDiffOn ℝ ⊤ (fun x => K (d x / (d x + ‖v x‖^2))) A := by
    unfold K
    fun_prop
  have h4 : ContDiffOn ℝ ⊤ (fun x => profile (d x) (‖v x‖^2)) A := by
    unfold profile
    fun_prop
  have h5 : ContDiffOn ℝ ⊤ (fun x => residual (d x) (‖v x‖^2)) A := by
    have hn2 : ∀ x ∈ A, (d x + ‖v x‖^2)^2 ≠ 0 := fun x hx => pow_ne_zero _ (hn x hx)
    unfold residual rate first second
    fun_prop
  exact ⟨h4.smul hr, (h5.smul hr).add ((h4.pow 2).smul hr')⟩

lemma slices {d : ℝ} (hd : 0 < d) : Continuous (vel d) ∧ Continuous (force d) := by
  obtain ⟨h,k⟩ := smooth (A := Set.univ) (d := fun _ : Space => d)
    contDiffOn_const contDiffOn_id (fun _ _ => hd)
  exact ⟨continuousOn_univ.mp h.continuousOn, continuousOn_univ.mp k.continuousOn⟩

lemma solves {e : ℝ} (he : 1 < e) :
    IsSolution 1 (fun z => vel (e-z.1) z.2) (fun z => force (e-z.1) z.2) (fun _ => 0) := by
  have h := smooth (A := Set.Icc (0:ℝ) 1 ×ˢ closure domain)
    (d := fun z => e-z.1) (v := Prod.snd)
    (contDiffOn_const.sub contDiff_fst.contDiffOn) contDiff_snd.contDiffOn
    (fun z hz => sub_pos.mpr (lt_of_le_of_lt hz.1.2 he))
  refine ⟨⟨h.1,h.2,contDiffOn_const⟩, ?_, ?_⟩
  · intro t _ x hx
    rw [domain, frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    simp [vel, profile, hx]
  intro t ht x _
  have hd := sub_pos.mpr (ht.2.trans he)
  refine ⟨div_zero hd x, ?_⟩
  intro i
  have dt : deriv (fun s => vel (e-s) x i) t = rate (e-t) (‖x‖^2)*R i x :=
    ((time_diff (by positivity : 0 < e-t+‖x‖^2)).mul_const (R i x)).deriv
  have dp : spatialDeriv i (fun _ => (0:ℝ)) x = 0 := (dirConst _).val
  rw [dt, transport hd, lap hd, dp]
  change _ = _ + (residual _ _ * R i x + profile _ _ ^ 2 * R i (rot x))
  unfold residual
  ring

end Swirl
end

noncomputable section
open MeasureTheory OMA.S_mo_452120
namespace Swirl

def err (w : ℝ) := -11*J w - 49/16 - 4*(1-w)*K w
def remTerm (w : ℝ) := 10*H w + 8*(1-w)*J w

lemma split_res {d s : ℝ} (hz : 0 < d+s) :
    residual d s = amp (d+s) *
      ((1-s)*err (d/(d+s))/(d+s) + remTerm (d/(d+s))) := by
  unfold residual rate first second err remTerm
  field_simp
  ring

lemma err_bound {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    |err w| ≤ 100*w ∧ |remTerm w| ≤ 110 := by
  unfold err remTerm J K H
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg w]

lemma prof_bound {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ profile d s ∧ profile d s ≤ 5 * amp (d+s) := by
  have ha : 0 ≤ amp (d+s) := by unfold amp; positivity
  have hw := (div_le_one (by positivity : 0 < d+s)).mpr (by linarith : d ≤ d+s)
  have hh : 0 ≤ H (d/(d+s)) := by unfold H; positivity
  unfold profile
  constructor
  · exact mul_nonneg (by linarith) (mul_nonneg ha hh)
  calc
    _ ≤ 1 * (amp (d+s) * 5) := by
      gcongr
      · linarith
      · unfold H; linarith
    _ = _ := by ring

lemma res_bound {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    |residual d s| ≤ amp (d+s) * (100 * (d/(d+s)) / (d+s) + 110) := by
  have hz : 0 < d+s := by positivity
  have hw := (div_le_one hz).mpr (by linarith : d ≤ d+s)
  obtain ⟨h,k⟩ := err_bound (by positivity) hw
  have ha : 0 ≤ amp (d+s) := by unfold amp; positivity
  rw [split_res hz, abs_mul, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ k)) ha
  rw [abs_div, abs_mul, abs_of_pos hz]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans h) hz.le

def core (d r : ℝ) := d * (d + r^2) ^ (-(19/8) : ℝ)
def tailTerm (r : ℝ) := r ^ (-(5/2) : ℝ)

lemma crit {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    amp (d+r^2) * (d/(d+r^2)) / (d+r^2) * r ≤ core d r := by
  have hz : 0 < d+r^2 := by positivity
  have h : r ≤ (d+r^2) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt hr.le hz.le]
    linarith
  unfold amp core
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ (d+r^2) ^ (-(7/8) : ℝ) * (d/(d+r^2)) / (d+r^2))).trans_eq ?_
  rw [show (-(19/8) : ℝ) = -(7/8) + 1/2 - 2 by norm_num,
    Real.rpow_sub hz, Real.rpow_add hz, Real.rpow_two]
  field_simp

lemma tail {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hr' : r ≤ 1) :
    amp (d+r^2) * r ≤ tailTerm r ∧ amp (d+r^2)^2 * r ≤ tailTerm r := by
  have ha : amp (d+r^2) ≤ r ^ (-(7/4) : ℝ) := by
    unfold amp
    rw [show (-(7/4):ℝ) = (↑(2:ℕ):ℝ)* (-(7/8)) by norm_num, Real.rpow_natCast_mul hr.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hp : 0 ≤ amp (d+r^2) := by unfold amp; positivity
  unfold tailTerm
  constructor
  · exact ((mul_le_of_le_one_right hp hr').trans ha).trans
      (Real.rpow_le_rpow_of_exponent_ge hr hr' (by norm_num))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp ha 2) hr.le).trans_eq ?_
  rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add_one hr.ne']
  norm_num

lemma force_bound {d : ℝ} (hd : 0 < d) {x : Space} (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ 1) :
    ‖force d x‖ ≤ 100 * core d ‖x‖ + 135 * tailTerm ‖x‖ := by
  have hs : ‖x‖^2 ≤ 1 := by nlinarith
  obtain ⟨hp,hp'⟩ := prof_bound hd (sq_nonneg _) hs
  have hl := res_bound hd (sq_nonneg _) hs
  have hr := rot_norm x
  obtain ⟨ht,ht'⟩ := tail hd hx hx'
  unfold force
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (profile d (‖x‖^2)))]
  refine (add_le_add (mul_le_mul hl hr (norm_nonneg _) ((abs_nonneg _).trans hl))
    (mul_le_mul (pow_le_pow_left₀ hp hp' 2) ((rot_norm _).trans hr)
      (norm_nonneg _) (sq_nonneg _))).trans ?_
  linear_combination 100 * crit hd hx + 110 * ht + 25 * ht'

def expo : ℝ := 12/11

lemma force_power {d : ℝ} (hd : 0 < d) {x : Space} (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ 1) :
    ‖force d x‖ ^ expo ≤ (235:ℝ) ^ expo *
    (core d ‖x‖ ^ expo + tailTerm ‖x‖ ^ expo) := by
  have hc : 0 ≤ core d ‖x‖ := by unfold core; positivity
  have ht : 0 ≤ tailTerm ‖x‖ := by unfold tailTerm; positivity
  have he : 0 ≤ expo := by unfold expo; positivity
  have h := force_bound hd hx hx'
  rcases le_total (core d ‖x‖) (tailTerm ‖x‖) with hle|hle
  · have hu : ‖force d x‖ ≤ 235 * tailTerm ‖x‖ := by linarith
    refine (Real.rpow_le_rpow (norm_nonneg _) hu he).trans ?_
    rw [Real.mul_rpow (by norm_num) ht]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · have hu : ‖force d x‖ ≤ 235 * core d ‖x‖ := by linarith
    refine (Real.rpow_le_rpow (norm_nonneg _) hu he).trans ?_
    rw [Real.mul_rpow (by norm_num) hc]
    gcongr
    exact le_add_of_nonneg_right (by positivity)

end Swirl
end

noncomputable section
open MeasureTheory OMA.S_mo_452120 Filter
open scoped ENNReal
namespace Swirl

lemma dim : Module.finrank ℝ Space = 3 := by simp [Space]

def kernel (x : Space) : ℝ := (1 + ‖x‖^2) ^ (-(57/22):ℝ)

lemma kernel_int : Integrable kernel := by
  have h : (Module.finrank ℝ Space : ℝ) < 57/11 := by rw [dim]; norm_num
  unfold kernel
  simpa only [show -(57/11:ℝ)/2 = -(57/22) by norm_num] using
    (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)

lemma scale {a : ℝ} (ha : 0 < a) (x : Space) :
    core (a^2) ‖x‖ ^ expo = (a^3)⁻¹ * kernel (a⁻¹ • x) := by
  have hz : 0 < a^2 + ‖x‖^2 := by positivity
  unfold core expo kernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < a⁻¹)]
  rw [Real.mul_rpow (sq_nonneg a) (by positivity : 0 ≤ (a^2 + ‖x‖^2) ^ (-(19/8):ℝ)), ← Real.rpow_mul hz.le,
      show (-(19/8):ℝ)*(12/11) = -(57/22) by norm_num,
      show a^2 + ‖x‖^2 = a^2*(1+(a⁻¹*‖x‖)^2) by field_simp,
      Real.mul_rpow (sq_nonneg a) (by positivity), ← mul_assoc,
      ← Real.rpow_add (by positivity : 0 < a^2)]
  rw [← Real.rpow_natCast_mul ha.le,
      show (↑(2:ℕ):ℝ)*(12/11 + -(57/22)) = -(↑(3:ℕ):ℝ) by norm_num,
      Real.rpow_neg ha.le, Real.rpow_natCast]

lemma core_int {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : Space => core d ‖x‖ ^ expo) ∧
    (∫ x : Space, core d ‖x‖ ^ expo) = ∫ x, kernel x := by
  obtain ⟨a,ha,rfl⟩ : ∃ a : ℝ, 0 < a ∧ d = a^2 :=
    ⟨_, Real.sqrt_pos.2 hd, (Real.sq_sqrt hd.le).symm⟩
  simp_rw [scale ha]
  constructor
  · exact (kernel_int.comp_smul (inv_ne_zero ha.ne')).const_mul _
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume kernel a⁻¹
    (hR := by positivity), dim, smul_eq_mul, inv_pow, inv_inv]
  field_simp

lemma tail_int : IntegrableOn (fun x : Space => tailTerm ‖x‖ ^ expo) domain := by
  unfold domain
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 30/11)
    (by rw [dim]; decide) (by rw [dim]; norm_num)
  · filter_upwards with x
    unfold tailTerm expo
    rw [← Real.rpow_mul (norm_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity),
      one_mul, show (-(5/2):ℝ)*(12/11) = -(30/11) by norm_num]
  · apply Measurable.aestronglyMeasurable
    unfold tailTerm
    fun_prop

lemma power_int {g : Space → Space} (hg : Continuous g) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x => ‖g x‖ ^ p) domain := by
  have h : Continuous (fun x => ‖g x‖ ^ p) :=
    hg.norm.rpow_const (fun _ => Or.inr hp.le)
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
    Metric.ball_subset_closedBall

lemma spatial_eq {g : Space → Space} (hg : Continuous g) {p : ℝ} (hp : 0 < p) :
    spatialNorm p g = ENNReal.ofReal ((∫ x in domain, ‖g x‖ ^ p) ^ p⁻¹) := by
  have hn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hm : MemLp g (ENNReal.ofReal p) (volume.restrict domain) := by
    rw [← integrable_norm_rpow_iff hg.aestronglyMeasurable hn ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    exact power_int hg hp
  rw [spatialNorm, hm.eLpNorm_eq_integral_rpow_norm hn ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]

def forceMass := (235:ℝ)^expo * ((∫ x, kernel x) + ∫ x : Space in domain, tailTerm ‖x‖ ^ expo)

lemma force_mass {d : ℝ} (hd : 0 < d) :
    (∫ x in domain, ‖force d x‖ ^ expo) ≤ forceMass := by
  have hi := power_int (slices hd).2 (by unfold expo; positivity : 0 < expo)
  obtain ⟨hc,hce⟩ := core_int hd
  have hg : IntegrableOn (fun x : Space =>
      (235:ℝ) ^ expo * (core d ‖x‖ ^ expo + tailTerm ‖x‖ ^ expo)) domain :=
    (hc.integrableOn.add tail_int).const_mul _
  refine (integral_mono_ae hi hg ?_).trans ?_
  · filter_upwards [self_mem_ae_restrict (show MeasurableSet domain from measurableSet_ball),
      (volume.restrict domain).ae_ne (0:Space)] with x hx hn
    exact force_power hd (norm_pos_iff.mpr hn) (le_of_lt (by simpa [domain] using hx))
  · unfold forceMass
    rw [integral_const_mul, integral_add hc.integrableOn tail_int, ← hce]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    exact integral_mono_measure (Measure.restrict_le_self)
      (Eventually.of_forall (fun x => by unfold core; positivity)) hc

lemma force_norm {d : ℝ} (hd : 0 < d) :
    spatialNorm expo (force d) ≤ ENNReal.ofReal (forceMass ^ expo⁻¹) := by
  have he : 0 < expo := by unfold expo; norm_num
  rw [spatial_eq (slices hd).2 he]
  exact ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow
    (integral_nonneg fun _ => by positivity) (force_mass hd) (by positivity)

lemma fourth {d : ℝ} (hd : 0 < d) :
    spatialNorm 4 (vel d) = ENNReal.ofReal ((∫ x in domain, ‖vel d x‖ ^ 4) ^ (4:ℝ)⁻¹) := by
  rw [spatial_eq (slices hd).1 (by norm_num : (0:ℝ) < 4)]
  simp

lemma fourth_int {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun x => ‖vel d x‖ ^ 4) domain := by
  simpa using power_int (slices hd).1 (by norm_num : (0:ℝ) < 4)

def initMass := volume.real domain * 5^4

lemma initial {d : ℝ} (hd : 1 < d) :
    spatialNorm 4 (vel d) ≤ ENNReal.ofReal (initMass ^ (4:ℝ)⁻¹) := by
  have hd' : 0 < d := by linarith
  rw [fourth hd']
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (by norm_num)
  have hf : volume domain < ⊤ := measure_ball_lt_top
  have hi : IntegrableOn (fun _ : Space => (5:ℝ)^4) domain :=
    integrableOn_const hf.ne
  unfold initMass
  rw [← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on (fourth_int hd') hi measurableSet_ball
  intro x hx
  have hr : ‖x‖ < 1 := by simpa [domain] using hx
  obtain ⟨hp,hu⟩ := prof_bound hd' (sq_nonneg ‖x‖) (by nlinarith [norm_nonneg x])
  have ha : amp (d+‖x‖^2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [vel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
  exact (mul_le_of_le_one_right hp ((rot_norm _).trans hr.le)).trans (by linarith)

end Swirl
end

noncomputable section
open MeasureTheory OMA.S_mo_452120 Metric Filter
open scoped ENNReal
namespace Swirl

def center (a : ℝ) : Space := EuclideanSpace.single 0 (2*a)
def lower : ℝ := (1/2 * (10:ℝ)^(-(7/8):ℝ))^4
def gain := volume.real domain * lower

lemma gain_pos : 0 < gain := by
  have hv : 0 < volume.real domain := ENNReal.toReal_pos
    (measure_ball_pos volume (0:Space) (by norm_num : (0:ℝ) < 1)).ne' measure_ball_lt_top.ne
  unfold gain lower
  positivity

lemma geometry {a : ℝ} (ha : 0 < a) {x : Space} (hx : x ∈ ball (center a) a) :
    a ≤ ‖rot x‖ ∧ ‖x‖ ≤ 3*a := by
  rw [mem_ball, dist_eq_norm] at hx
  have h : |x 0 - 2*a| ≤ ‖x - center a‖ := by
    simpa [center, Real.norm_eq_abs] using (PiLp.norm_apply_le (x-center a) 0)
  have h0 : a ≤ x 0 := by linarith [(abs_le.mp h).1]
  have h1 : |x 0| ≤ ‖rot x‖ := by
    simpa [rot, R, Real.norm_eq_abs] using (PiLp.norm_apply_le (rot x) 1)
  have h2 : ‖center a‖ = 2*a := by
    simp [center, Real.norm_eq_abs, abs_of_pos ha]
  exact ⟨h0.trans ((le_abs_self _).trans h1), by linarith [norm_le_norm_sub_add x (center a)]⟩

lemma lower_scale {a : ℝ} (ha : 0 < a) :
    (1/2 * (10*a^2) ^ (-(7/8):ℝ) * a)^4 = lower * (a^3)⁻¹ := by
  unfold lower
  rw [Real.mul_rpow (by norm_num) (sq_nonneg a), ← Real.rpow_natCast_mul ha.le,
    ← mul_assoc, mul_assoc (1/2 * _ : ℝ), ← Real.rpow_add_one ha.ne', mul_pow,
    ← Real.rpow_mul_natCast ha.le]
  rw [show ((↑(2:ℕ):ℝ)* -(7/8)+1)*↑(4:ℕ) = -(↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_neg ha.le, Real.rpow_natCast]

lemma lower_ball {a d : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8) (hd : 0 < d) (hd' : d ≤ a^2)
    {x : Space} (hx : x ∈ ball (center a) a) :
    lower * (a^3)⁻¹ ≤ ‖vel d x‖ ^ 4 := by
  obtain ⟨hr,hx'⟩ := geometry ha hx
  have hs : ‖x‖^2 ≤ 1/2 := by nlinarith [norm_nonneg x]
  have hz : 0 < d+‖x‖^2 := by positivity
  have h : (10*a^2)^(-(7/8):ℝ) ≤ amp (d+‖x‖^2) :=
    Real.rpow_le_rpow_of_nonpos hz (by nlinarith [norm_nonneg x]) (by norm_num)
  have hh : 1 ≤ H (d/(d+‖x‖^2)) := le_add_of_nonneg_right (by positivity)
  have hp : 0 ≤ profile d (‖x‖^2) := (prof_bound hd (sq_nonneg _) (by linarith)).1
  rw [← lower_scale ha, vel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
  apply pow_le_pow_left₀ (by positivity)
  refine mul_le_mul ?_ hr ha.le hp
  unfold profile
  have hb : 0 ≤ amp (d+‖x‖^2) := by unfold amp; positivity
  exact mul_le_mul (by linarith) (h.trans (le_mul_of_one_le_right hb hh))
    (by positivity) (by linarith)

lemma ball_gain {a d : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8) (hd : 0 < d) (hd' : d ≤ a^2)
    (hsub : ball (center a) a ⊆ domain) :
    gain ≤ ∫ x in ball (center a) a, ‖vel d x‖ ^ 4 := by
  have hm : volume.real (ball (center a) a) = a^3 * volume.real domain := by
    rw [Measure.real_def, Measure.addHaar_ball volume _ ha.le, dim, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have h : (∫ _ : Space in ball (center a) a, lower * (a^3)⁻¹) = gain := by
    rw [setIntegral_const, smul_eq_mul, hm, gain]
    field_simp
  rw [← h]
  exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    ((fourth_int hd).mono_set hsub) measurableSet_ball (fun _ hx => lower_ball ha ha' hd hd' hx)

lemma grow (n : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
      n * gain ≤ ∫ x : Space in ball 0 r, ‖vel d x‖ ^ 4 := by
  induction n generalizing r with
  | zero =>
    refine ⟨1, one_pos, fun d _ _ => ?_⟩
    rw [Nat.cast_zero, zero_mul]
    exact integral_nonneg (fun _ => by positivity)
  | succ n ih =>
    let a := r/4
    have ha : 0 < a := by unfold a; positivity
    have ha' : a ≤ 1/8 := by unfold a; linarith
    obtain ⟨δ,hδ,h⟩ := ih a ha (by linarith)
    refine ⟨min δ (a^2), lt_min hδ (by positivity), fun d hd hd' => ?_⟩
    have h1 : ball (0:Space) a ⊆ ball 0 r := ball_subset_ball (by unfold a; linarith)
    have h2 : ball (center a) a ⊆ ball 0 r := by
      intro x hx
      rw [mem_ball, dist_zero_right]
      have k := (geometry ha hx).2
      unfold a at k
      linarith
    have h3 : ball (0:Space) r ⊆ domain := ball_subset_ball (by linarith)
    have h4 : Disjoint (ball (0:Space) a) (ball (center a) a) := by
      refine Set.disjoint_left.mpr (fun x hx hy => ?_)
      rw [mem_ball, dist_zero_right] at hx
      exact hx.not_ge ((geometry ha hy).1.trans (rot_norm x))
    have hi := (fourth_int hd).mono_set h3
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (add_le_add (h d hd (le_min_iff.mp hd').1)
      (ball_gain ha ha' hd (le_min_iff.mp hd').2 (h2.trans h3))).trans ?_
    rw [← setIntegral_union h4 measurableSet_ball (hi.mono_set h1) (hi.mono_set h2)]
    exact setIntegral_mono_set hi (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun _ hx => Set.union_subset h1 h2 hx)

lemma large (B : ℝ) (hb : 0 < B) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ENNReal.ofReal B < spatialNorm 4 (vel d) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B^(4:ℝ) / gain)
  obtain ⟨δ,hδ,h⟩ := grow n (1/2) (by norm_num) le_rfl
  let d := min δ (1/2)
  have hd : 0 < d := lt_min hδ (by norm_num)
  refine ⟨d,hd, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have hsub : ball (0:Space) (1/2) ⊆ domain := ball_subset_ball (by norm_num)
  have hl : B^(4:ℝ) < ∫ x in domain, ‖vel d x‖^4 :=
    ((div_lt_iff₀ gain_pos).mp hn).trans_le ((h d hd (min_le_left _ _)).trans
      (setIntegral_mono_set (fourth_int hd) (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ hx => hsub hx)))
  have hk := Real.rpow_lt_rpow (by positivity) hl (by norm_num : (0:ℝ) < (4:ℝ)⁻¹)
  rw [Real.rpow_rpow_inv hb.le (by norm_num : (4:ℝ) ≠ 0)] at hk
  rw [fourth hd, ENNReal.ofReal_lt_ofReal_iff (hb.trans hk)]
  exact hk

end Swirl
end

open Swirl MeasureTheory OMA.S_mo_452120

theorem OMA.solution : type_of% @OMA.S_mo_452120.main := by
  let A := initMass ^ (4:ℝ)⁻¹
  let F := forceMass ^ expo⁻¹
  refine ⟨1, expo, |A| + |F| + 1, one_pos, by norm_num [expo], by norm_num [expo],
    by positivity, ?_⟩
  intro B hb
  obtain ⟨d,hd,hd',hbig⟩ := large B hb
  let e := 1 + d/2
  have he : 1 < e := by unfold e; linarith
  refine ⟨fun z => vel (e-z.1) z.2, fun z => force (e-z.1) z.2, fun _ => 0,
    solves he, ?_, ?_⟩
  · simp only [show 3*expo/(3-2*expo) = 4 by norm_num [expo], sub_zero]
    refine le_trans (b := ENNReal.ofReal (|A| + |F|)) ?_
      (ENNReal.ofReal_le_ofReal (by linarith))
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine add_le_add ((initial he).trans (ENNReal.ofReal_le_ofReal (le_abs_self A))) ?_
    refine iSup_le (fun t => ?_)
    exact (force_norm (sub_pos.mpr (t.property.2.trans he))).trans
      (ENNReal.ofReal_le_ofReal (le_abs_self F))
  · refine ⟨1-d/2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [show 3*expo/(3-2*expo) = 4 by norm_num [expo],
      show e-(1-d/2) = d by unfold e; ring]
    exact hbig
