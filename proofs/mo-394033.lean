import OMAStatements.S_mo_394033

/-!
# The logarithmic saddle
Source: https://mathoverflow.net/questions/394033
Credit: @asieke
-/

namespace Saddle

open OMA.S_mo_394033 Set MeasureTheory Real Filter Topology

noncomputable section
variable {x y : ℝ}

def t (x y : ℝ) := x^2 + y^2
def l (x y : ℝ) := log (t x y)
def c (x y : ℝ) := x^2 / t x y
def m (x y : ℝ) := x*y / t x y

def u (z : Plane) := z.1*z.2*l z.1 z.2
def p (x y : ℝ) := y * (l x y + 2 * c x y)
def D (x y : ℝ) := √(1 + (p x y)^2 + (p y x)^2)
def P (x y : ℝ) := m x y * (6 - 4 * c x y)
def Q (x y : ℝ) := l x y + 2 - 4 * (m x y)^2
def A (x y : ℝ) := (P x y * (1 + (p y x)^2) - p x y * p y x * Q x y) / (D x y)^3

theorem ts (x y : ℝ) : t y x = t x y := add_comm _ _
theorem tn (x y : ℝ) : 0 ≤ t x y := by unfold t; positivity
theorem tz (h : t x y = 0) : x = 0 ∧ y = 0 := by
  unfold t at h
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

theorem cb (x y : ℝ) : 0 ≤ c x y ∧ c x y ≤ 1 := by
  have ht := tn x y
  refine ⟨div_nonneg (sq_nonneg _) ht, ?_⟩
  rcases ht.eq_or_lt with e | h
  · simp [c, ← e]
  · exact (div_le_one h).mpr (by unfold t; nlinarith)

theorem mb (x y : ℝ) : |m x y| ≤ 1 := by
  rcases (tn x y).eq_or_lt with e | h
  · simp [m, ← e]
  rw [m, abs_div, abs_of_pos h, div_le_one h, abs_le]
  unfold t
  constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]

theorem Pb (x y : ℝ) : |P x y| ≤ 6 := by
  obtain ⟨h₀, h₁⟩ := cb x y
  rw [P, abs_mul]
  exact (mul_le_mul (mb x y) (abs_le.mpr (show -(6:ℝ) ≤ 6-4*c x y ∧ 6-4*c x y ≤ 6 by
    constructor <;> linarith)) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem Qb (x y : ℝ) : |Q x y| ≤ |l x y| + 6 := by
  have h := mb x y
  have hm : (m x y)^2 ≤ 1 := by nlinarith [sq_abs (m x y), abs_nonneg (m x y)]
  unfold Q
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self (l x y), neg_le_abs (l x y)]

theorem Db (x y : ℝ) : 1 ≤ D x y ∧ |p x y| ≤ D x y ∧ |p y x| ≤ D x y := by
  unfold D
  refine ⟨?_, ?_, ?_⟩ <;> rw [Real.le_sqrt (by positivity) (by positivity)] <;>
    nlinarith [sq_abs (p x y), sq_abs (p y x)]

theorem Dsq (x y : ℝ) : D x y ^ 2 = 1 + p x y ^ 2 + p y x ^ 2 :=
  Real.sq_sqrt (by positivity)

def w (x y : ℝ) := √(√(t x y))

theorem wn (x y : ℝ) : 0 ≤ w x y := Real.sqrt_nonneg _
theorem ws (x y : ℝ) : w x y ^ 2 = √(t x y) := Real.sq_sqrt (by positivity)

theorem wu (h : t x y ≤ 1) : w x y ≤ 1 := by
  unfold w
  exact Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr h)

theorem logSmall (h : t x y ≤ 1) : w x y * |l x y| ≤ 4 := by
  rcases (tn x y).eq_or_lt with hz | hp
  · simp [l, ← hz]
  have hw : 0 < w x y := by unfold w; positivity
  have hlog : Real.log (w x y) = l x y / 4 := by
    unfold w l
    rw [Real.log_sqrt (by positivity), Real.log_sqrt hp.le]
    ring
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hw)
  rw [Real.log_inv, hlog] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hw.le
  rw [mul_sub, mul_inv_cancel₀ hw.ne'] at h₂
  rw [abs_of_nonpos (show l x y ≤ 0 from Real.log_nonpos hp.le h)]
  nlinarith

theorem pSmall (h : t x y ≤ 1) : |p x y| ≤ 6 * w x y := by
  have hy : |y| ≤ w x y ^ 2 := by
    rw [ws, Real.le_sqrt (abs_nonneg _) (tn _ _), sq_abs]
    unfold t
    nlinarith
  have hw := wn x y
  have hc : |2*c x y| ≤ 2 := by
    obtain ⟨h₀,h₁⟩ := cb x y
    rw [abs_le]; constructor <;> linarith
  rw [p, abs_mul]
  calc
    _ ≤ w x y ^ 2 * (|l x y| + 2) := mul_le_mul hy
      ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
    _ = w x y * (w x y * |l x y| + 2 * w x y) := by ring
    _ ≤ w x y * 6 := mul_le_mul_of_nonneg_left (by linarith [logSmall h, wu h]) hw
    _ = _ := mul_comm _ _

theorem pLarge (h : 1 ≤ t x y) : y^2 * l x y ^ 2 ≤ p x y ^ 2 := by
  have hl : 0 ≤ l x y := Real.log_nonneg h
  have hc := (cb x y).1
  rw [p, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  gcongr; linarith

theorem logLarge (h : 1 ≤ t x y) : |l x y| ≤ D x y := by
  have h₁ := pLarge h
  have h₂ := pLarge (x := y) (y := x) (by rwa [ts])
  rw [show l y x = l x y by unfold l; rw [ts]] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h (sq_nonneg (l x y))
  rw [one_mul, t] at h₃
  nlinarith [sq_abs (l x y), Dsq x y, (Db x y).1]

theorem pqEst (x y : ℝ) : |p x y| * |Q x y| ≤ 60 * D x y ^ 2 := by
  have hd := (Db x y).1
  rcases le_total (t x y) 1 with ht | ht
  · calc
      _ ≤ (6 * w x y) * (|l x y| + 6) :=
        mul_le_mul (pSmall ht) (Qb x y) (abs_nonneg _) (mul_nonneg (by norm_num) (wn _ _))
      _ ≤ 60 := by nlinarith [logSmall ht, wu ht]
      _ ≤ _ := by nlinarith
  · calc
      _ ≤ D x y * (7 * D x y) :=
        mul_le_mul (Db x y).2.1 (by linarith [Qb x y, logLarge ht])
          (abs_nonneg _) (by linarith)
      _ ≤ _ := by nlinarith

theorem bound (x y : ℝ) : |A x y| ≤ 70 := by
  obtain ⟨hd, hp, hq⟩ := Db x y
  have hd' : 0 < D x y := by linarith
  rw [A, abs_div, abs_of_pos (pow_pos hd' _), div_le_iff₀ (pow_pos hd' _)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (show 0 < 1 + (p y x)^2 by positivity), abs_mul, abs_mul]
  have h := mul_le_mul (Pb x y) (show 1 + p y x ^ 2 ≤ D x y ^ 2 by
    rw [Dsq]; nlinarith) (by positivity) (by norm_num)
  have h' := mul_le_mul (pqEst x y) hq (abs_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (D x y))]

theorem tl (x y : ℝ) :
    HasDerivAt (fun z => t z y) (2*x) x := by
  unfold t
  simpa using ((hasDerivAt_id' x).pow 2).add_const (y^2)

theorem pu (x y : ℝ) : HasDerivAt (fun z => u (z,y)) (p x y) x := by
  by_cases h : t x y = 0
  · obtain ⟨rfl, rfl⟩ := tz h
    simp [u, p, hasDerivAt_const]
  · have e := ((hasDerivAt_id' x).mul_const y).mul ((tl x y).log h)
    simp only [one_mul] at e
    unfold u p l c
    convert! e using 1
    field_simp

theorem qu (x y : ℝ) : HasDerivAt (fun z => u (x,z)) (p y x) y := by
  have e : (fun z => u (x,z)) = fun z => u (z,x) := by
    funext z
    simp only [u, l, t]
    rw [mul_comm x z, add_comm]
  rw [e]
  exact pu y x

theorem px (h : t x y ≠ 0) : HasDerivAt (fun z => p z y) (P x y) x := by
  have e := (((tl x y).log h).add (((hasDerivAt_id' x).pow 2).div
      (tl x y) h |>.const_mul 2)).const_mul y
  unfold p P l c m
  convert! e using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem qx (h : t x y ≠ 0) : HasDerivAt (fun z => p y z) (Q x y) x := by
  have hfun : (fun z => p y z) = fun z => z * (log (t z y) + 2 * (y^2 / t z y)) := by
    funext z
    unfold p c l
    rw [ts y z]
  rw [hfun]
  have e := (hasDerivAt_id' x).mul (((tl x y).log h).add
    (((hasDerivAt_const x (y^2)).div (tl x y) h).const_mul 2))
  unfold Q m l
  convert! e using 1
  simp only [Pi.add_apply, Pi.div_apply]
  field_simp
  unfold t
  ring

theorem normalDeriv (x y : ℝ) :
    HasDerivAt (fun z => p z y / D z y) (A x y) x := by
  by_cases h : t x y = 0
  · obtain ⟨rfl, rfl⟩ := tz h
    simp [A, P, m, p, hasDerivAt_const]
  have hD : D x y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Db x y).1)
  have hA : 1 + p x y ^ 2 + p y x ^ 2 ≠ 0 := by positivity
  have dD : HasDerivAt (fun z => D z y)
      ((2 * p x y * P x y + 2 * p y x * Q x y) / (2 * D x y)) x := by
    unfold D
    simpa using ((((px h).pow 2).const_add 1).add ((qx h).pow 2)).sqrt hA
  have e := (px h).div dD hD
  unfold A
  convert! e using 1
  field_simp
  linear_combination -P x y * Dsq x y

theorem lineCont (y : ℝ) : Continuous (fun x => A x y) := by
  by_cases hy : y = 0
  · subst y
    simp [A, P, m, p, continuous_const]
  have ht (x : ℝ) : t x y ≠ 0 := fun h => hy (tz h).2
  have ht' (x : ℝ) : t y x ≠ 0 := fun h => hy (tz h).1
  have hd (x : ℝ) : D x y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Db x y).1)
  have hD : Continuous (fun x => D x y) := by
    have hp : Continuous (fun x => p x y) :=
      continuous_iff_continuousAt.mpr fun x => (px (ht x)).continuousAt
    have hq : Continuous (fun x => p y x) :=
      continuous_iff_continuousAt.mpr fun x => (qx (ht x)).continuousAt
    unfold D
    fun_prop
  have hc : Continuous (fun x => t x y) := by unfold t; fun_prop
  have hc' : Continuous (fun x => t y x) := by unfold t; fun_prop
  unfold A P Q p m l c
  fun_prop (disch := first | exact ht | exact ht' | exact fun x => pow_ne_zero 3 (hd x))

theorem weak (y : ℝ) : WeakLine (fun x => p x y / D x y) (fun x => A x y) := by
  refine ⟨lineCont y, fun x => normalDeriv x y, ?_⟩
  intro a b φ φ' hφ h
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => normalDeriv x y)
    (fun x _ => h x) ((lineCont y).intervalIntegrable _ _) (hφ.intervalIntegrable _ _)

theorem smallCont {f : Plane → ℝ} (h : f 0 = 0)
    (hb : ∀ x y, t x y ≤ 1 → |f (x,y)| ≤ 6 * w x y) :
    ContinuousAt f 0 := by
  have ht : Continuous (fun z : Plane => t z.1 z.2) := by unfold t; fun_prop
  have hw : Continuous (fun z : Plane => 6 * w z.1 z.2) := by
    unfold w
    fun_prop
  have he : ∀ᶠ z : Plane in 𝓝 0, t z.1 z.2 < 1 :=
    (ht.tendsto 0).eventually (gt_mem_nhds (by simp [t]))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun z : Plane => 6 * w z.1 z.2)
  · filter_upwards [he] with z hz
    rw [h, Real.dist_eq, sub_zero]
    exact hb _ _ hz.le
  · have e : 6 * w (0 : Plane).1 (0 : Plane).2 = 0 := by simp [w, t]
    exact e ▸ hw.tendsto 0

theorem pair_ne {z : Plane} (hz : z ≠ 0) : t z.1 z.2 ≠ 0 :=
  fun h => hz (Prod.ext (tz h).1 (tz h).2)

theorem pc : Continuous (fun z : Plane => p z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact smallCont (by simp [p]) (fun _ _ h => pSmall h)
  · have e := pair_ne hz
    unfold p c l
    have hc : ContinuousAt (fun z : Plane => t z.1 z.2) z := by unfold t; fun_prop
    fun_prop (disch := exact e)

theorem uc : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply smallCont (by simp [u])
    intro x y h
    have hx : |x| ≤ 1 := by unfold t at h; nlinarith [sq_abs x]
    have hy : |y| ≤ w x y ^ 2 := by
      rw [ws, Real.le_sqrt (abs_nonneg _) (tn _ _), sq_abs]
      unfold t
      nlinarith
    have hw := wn x y
    simp only [u, abs_mul]
    calc
      _ ≤ (1 * w x y ^ 2) * |l x y| := mul_le_mul_of_nonneg_right
          (mul_le_mul hx hy (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ = w x y * (w x y * |l x y|) := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (logSmall h) hw]
  · have e := pair_ne hz
    unfold u l t
    unfold t at e
    fun_prop (disch := exact e)

theorem notLip (r C : ℝ) (hr : 0 < r) :
    ∃ z : Plane, 0 < ‖z‖ ∧ ‖z‖ < r ∧
      C * ‖z‖ < |p z.1 z.2 - p 0 0| := by
  have e₀ : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  have e₁ : ∀ᶠ b : ℝ in 𝓝[>] 0, b < r := (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  have e₂ := Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-|C|-1))
  obtain ⟨b, hb, hC, hlog⟩ := (e₀.and (e₁.and e₂)).exists
  change 0 < b at hb
  refine ⟨(0,b), ?_⟩
  rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos hb, max_eq_right hb.le]
  refine ⟨hb, hC, ?_⟩
  simp only [p, l, c, t, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, zero_div, mul_zero, zero_mul, add_zero, sub_zero]
  rw [abs_mul, abs_of_pos hb, Real.log_pow]
  norm_num
  have he : C < 2 * |Real.log b| := by
    linarith [le_abs_self C, abs_nonneg C, neg_le_abs (Real.log b)]
  rw [mul_comm C]
  exact mul_lt_mul_of_pos_left he hb

theorem epo : IsOpen (epigraph u) :=
  isOpen_lt (uc.comp continuous_fst) continuous_snd

theorem epc : IsConnected (epigraph u) := by
  let f := fun z : Plane × ℝ => (z.1, u z.1 + z.2)
  have hf : Continuous f := continuous_fst.prodMk ((uc.comp continuous_fst).add continuous_snd)
  have he : epigraph u = f '' ((univ : Set Plane) ×ˢ Ioi (0:ℝ)) := by
    ext z
    constructor
    · intro hz
      change u z.1 < z.2 at hz
      refine ⟨(z.1, z.2 - u z.1), ⟨mem_univ _, ?_⟩, by simp [f]⟩
      change 0 < z.2 - u z.1
      exact sub_pos.mpr hz
    · rintro ⟨⟨x,t⟩, ⟨_, ht⟩, rfl⟩
      change 0 < t at ht
      change u x < u x + t
      exact lt_add_of_pos_right _ ht
  rw [he]
  exact (isConnected_univ.prod isConnected_Ioi).image _ hf.continuousOn

theorem epf : frontier (epigraph u) = {z : Plane × ℝ | u z.1 = z.2} := by
  apply Subset.antisymm (frontier_lt_subset_eq (uc.comp continuous_fst) continuous_snd)
  rintro ⟨x,y⟩ he
  change u x = y at he
  subst y
  change (x, u x) ∈ frontier (epigraph u)
  rw [epo.frontier_eq]
  refine ⟨?_, fun h => lt_irrefl (u x) h⟩
  have ht : Tendsto (fun t : ℝ => (x,t)) (𝓝[>] (u x)) (𝓝 (x, u x)) :=
    (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto ht
  change ∀ᶠ t : ℝ in 𝓝[>] u x, u x < t
  exact self_mem_nhdsWithin

end
end Saddle

open Saddle OMA.S_mo_394033

theorem OMA.solution : type_of% @OMA.S_mo_394033.main := by
  refine ⟨u, fun z => p z.1 z.2, fun z => p z.2 z.1, fun z => A z.1 z.2,
    fun z => A z.2 z.1, epo, epc, epf, uc, pc, pc.comp continuous_swap,
    fun x y => ⟨pu x y, qu x y⟩, notLip, weak, weak, ?_⟩
  intro z
  refine ⟨bound _ _, bound _ _, ?_⟩
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le (A z.1 z.2) (A z.2 z.1), bound z.1 z.2, bound z.2 z.1]
