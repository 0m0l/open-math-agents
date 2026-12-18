import OMAStatements.S_mo_88754

/-!
# The leading Dirichlet mode creates a logarithmic singularity

Source: https://mathoverflow.net/questions/88754
Credit: @asieke. The sine-weighted series is from the last edit.

Isolate the n = 2 term of the zeta function in the growing exponential
branch of the sine. The rest is holomorphic near the resonance
4πi/(log 2 + πi). A local coordinate turns the isolated series into
the real function -log t along an interval. Its growth is incompatible
with every integer order of a meromorphic function.
-/

open Filter Topology Set OMA.S_mo_88754
open scoped Real
noncomputable section
namespace HankelFactor

variable {s : ℂ} {i n : ℕ}
def q (s : ℂ) (n : ℕ) := 1 / (n:ℂ)^s

def diff (s : ℂ) (i : ℕ) := riemannZeta ((↑(i+1 : ℕ) : ℂ)*s) - 1

lemma reGt (hs : 1 < s.re) (i : ℕ) : 1 < ((↑(i+1 : ℕ) : ℂ)*s).re := by
  simp
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

lemma tailEq (hs : 1 < s.re) (i : ℕ) :
    diff s i - q s 2 ^ (i+1) = ∑' n : ℕ, q s (n+3) ^ (i+1) := by
  let z := (↑(i+1 : ℕ) : ℂ)*s
  have hz : 1 < z.re := reGt hs i
  have g : Summable (q z) := Complex.summable_one_div_nat_cpow.mpr hz
  have a := (summable_nat_add_iff 1).mpr g
  have b := (summable_nat_add_iff 2).mpr g
  have e : riemannZeta z = ∑' n : ℕ, q z (n+1) := by
    simp [zeta_eq_tsum_one_div_nat_add_one_cpow hz,q]
  rw [a.tsum_eq_zero_add] at e
  change riemannZeta z = q z 1 + ∑' n : ℕ, q z (n+2) at e
  rw [b.tsum_eq_zero_add] at e
  have eq (n : ℕ) : q z n = q s n ^ (i+1) := by
    unfold q z
    rw [Complex.cpow_nat_mul,one_div,one_div,inv_pow]
  have eq1 : q z 1 = 1 := by simp [q]
  change riemannZeta z - 1 - _ = _
  rw [e,eq1,add_sub_cancel_left]
  simp only [eq,Nat.add_assoc]
  norm_num

def major (n : ℕ) := 1 / (↑(n+3 : ℕ) : ℝ)^3

lemma majorSum : Summable major :=
  (summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))

lemma qBound (hs : 3 < s.re) (hn : 2 ≤ n) : ‖q s n‖ ≤ 1 / (n:ℝ)^3 := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [q,norm_div,norm_one,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
    (by linarith),← Real.rpow_natCast (n:ℝ) 3]
  gcongr <;> norm_num <;> linarith

lemma tailBound (hs : 3 < s.re) (i : ℕ) :
    ‖diff s i - q s 2 ^ (i+1)‖ ≤ (∑' n, major n) * (1/27)^i := by
  rw [tailEq (lt_trans (by norm_num) hs), ← tsum_mul_right]
  have h (n : ℕ) : ‖q s (n+3) ^ (i+1)‖ ≤ major n * (1/27)^i := by
    have a : ‖q s (n+3)‖ ≤ major n := qBound hs (by omega)
    have b : major n ≤ 1/27 := by
      unfold major
      apply one_div_le_one_div_of_le (by norm_num)
      rw [show (27:ℝ) = 3^3 by norm_num]
      gcongr
      exact_mod_cast (show 3 ≤ n+3 by omega)
    rw [norm_pow,pow_succ'] 
    exact mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) (a.trans b) i)
      (by positivity) ((norm_nonneg _).trans a)
  have g := majorSum.mul_right ((1/27)^i)
  have e := (Summable.of_norm_bounded g h).norm
  exact (norm_tsum_le_tsum_norm e).trans (e.tsum_le_tsum h g)

def U (s : ℂ) := Complex.exp (-(π*s)*Complex.I)
def V (s : ℂ) := Complex.exp (π*s*Complex.I)
def region := {s : ℂ | 3 < s.re ∧ ‖U s‖ < 17 ∧ ‖V s‖ < 1}

lemma regionOpen : IsOpen region := by
  have a : Continuous U := by unfold U; fun_prop
  have b : Continuous V := by unfold V; fun_prop
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt a.norm continuous_const).inter (isOpen_lt b.norm continuous_const))

def remainder (s : ℂ) (i : ℕ) :=
  (U s ^ (i+1) * (diff s i - q s 2 ^ (i+1)) - V s ^ (i+1) * diff s i) /
    (↑(i+1 : ℕ) : ℂ)

def M := ∑' n, major n

lemma Mnn : 0 ≤ M := tsum_nonneg (fun n => by unfold major; positivity)

lemma dBound (hs : 3 < s.re) (i : ℕ) : ‖diff s i‖ ≤ (M+1) * (1/8)^i := by
  have g : ‖q s 2‖ ≤ 1/8 := by
    have a := qBound hs (le_refl 2)
    norm_num at a ⊢
    exact a
  calc
    _ ≤ ‖diff s i - q s 2 ^ (i+1)‖ + ‖q s 2 ^ (i+1)‖ := norm_le_norm_sub_add _ _
    _ ≤ M * (1/8)^i + (1/8)^i := by
      apply add_le_add
      · apply (tailBound hs i).trans
        apply mul_le_mul_of_nonneg_left _ Mnn
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      · rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) g _).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    _ = _ := by ring

lemma divBound (x : ℂ) (i : ℕ) : ‖x / (↑(i+1 : ℕ) : ℂ)‖ ≤ ‖x‖ := by
  rw [norm_div,Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (by simp)

lemma cBound (hs : s ∈ region) (i : ℕ) : ‖coeff s i‖ ≤ (M+1) * (1/8)^i :=
  (divBound (diff s i) i).trans (dBound hs.1 i)

def bound (i : ℕ) := (17*M)*(17/27)^i + (M+1)*(1/8)^i

lemma bSum : Summable bound :=
  ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 17/27)
    (by norm_num)).mul_left (17*M)).add
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
      (by norm_num)).mul_left (M+1))

lemma rBound (hs : s ∈ region) (i : ℕ) : ‖remainder s i‖ ≤ bound i := by
  unfold remainder bound
  apply (divBound _ _).trans
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  apply add_le_add
  · apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs.2.1.le _) (tailBound hs.1 i)
      (norm_nonneg _) (by positivity)).trans
    unfold M
    rw [show (17:ℝ)/27 = 17*(1/27) by ring,mul_pow,pow_succ]
    exact le_of_eq (by ring)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
      (norm_nonneg _) hs.2.2.le)).trans (dBound hs.1 i)

lemma dDiff (hs : s ∈ region) (i : ℕ) : DifferentiableAt ℂ (fun z => diff z i) s := by
  have a := reGt (lt_trans (by norm_num) hs.1) i
  have b : (↑(i+1 : ℕ) : ℂ)*s ≠ 1 := by
    intro e
    rw [e,Complex.one_re] at a
    exact lt_irrefl _ a
  exact ((differentiableAt_riemannZeta b).comp s
    ((differentiableAt_const _).mul differentiableAt_id)).sub_const _

lemma qExp (s : ℂ) : q s 2 = Complex.exp (-(Real.log 2:ℝ)*s) := by
  unfold q
  rw [one_div,Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.exp_neg]
  norm_num [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]

lemma cAnalytic (hs : s ∈ region) : AnalyticAt ℂ (fun z => ∑' i, coeff z i) s := by
  have sm := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num)).mul_left (M+1)
  apply DifferentiableOn.analyticAt _ (regionOpen.mem_nhds hs)
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun i z => coeff z i)
    sm _ regionOpen (fun i _ h => cBound h i)
  exact fun i _ h => ((dDiff h i).div_const _).differentiableWithinAt

lemma rAnalytic (hs : s ∈ region) : AnalyticAt ℂ (fun z => ∑' i, remainder z i) s := by
  apply DifferentiableOn.analyticAt _ (regionOpen.mem_nhds hs)
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun i z => remainder z i)
    bSum _ regionOpen (fun i _ h => rBound h i)
  intro i z hz
  have df := dDiff hz i
  apply DifferentiableAt.differentiableWithinAt
  simp only [remainder,qExp,U,V]
  fun_prop

lemma realApproach : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne')

lemma orderPosOfRay {F : ℂ → ℂ} (hm : MeromorphicAt F 0)
    (h : Tendsto (fun t : ℝ => F t) (𝓝[>] 0) (𝓝 0)) :
    0 < meromorphicOrderAt F 0 := by
  by_contra! he
  rcases he.eq_or_lt with e | e
  · obtain ⟨c,hc,g⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hm e
    exact hc (tendsto_nhds_unique (g.comp realApproach) h)
  · have g := (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg e)).comp realApproach
    exact not_tendsto_atTop_of_tendsto_nhds h.norm g

lemma noLog {F : ℂ → ℂ} (hm : MeromorphicAt F 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = ↑(-Real.log t)) : False := by
  have a : Tendsto (fun t : ℝ => F (t:ℂ) * (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have g : Tendsto (fun t : ℝ => -(Real.log t * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).neg
    have j := Complex.continuous_ofReal.continuousAt.tendsto.comp g
    rw [Complex.ofReal_zero] at j
    apply j.congr'
    filter_upwards [h] with t ht
    simp [ht]
  have b := orderPosOfRay (hm.mul (MeromorphicAt.id 0)) a
  rw [meromorphicOrderAt_mul hm (MeromorphicAt.id 0),meromorphicOrderAt_id] at b
  have e : 0 ≤ meromorphicOrderAt F 0 := by
    cases hc : meromorphicOrderAt F 0 with
    | top => exact le_top
    | coe k =>
      rw [hc] at b
      have j : 0 < k + 1 := by exact_mod_cast b
      exact_mod_cast (show 0 ≤ k by omega)
  obtain ⟨c,g⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm e
  have f := Complex.continuous_re.continuousAt.tendsto.comp (g.comp realApproach)
  apply not_tendsto_atTop_of_tendsto_nhds f
  apply (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr'
  filter_upwards [h] with t ht
  simp [ht]

def w : ℂ := ↑(Real.log 2) + π * Complex.I

def path (z : ℂ) : ℂ := (4*π*Complex.I - Complex.log (1-z)) / w

lemma wre : w.re = Real.log 2 := by
  simp only [w,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero]

lemma wim : w.im = π := by
  simp only [w,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]

lemma wn : w ≠ 0 := by
  intro e
  have g := congrArg Complex.im e
  rw [wim] at g
  exact Real.pi_pos.ne' g

lemma pathEq (z : ℂ) : w * path z = 4*π*Complex.I - Complex.log (1-z) := by
  rw [path,mul_div_cancel₀ _ wn]

lemma pathAnalytic : AnalyticAt ℂ path 0 := by
  have c : AnalyticAt ℂ (fun z : ℂ => Complex.log (1-z)) 0 :=
    (analyticAt_const.sub analyticAt_id).clog (by simp)
  exact (analyticAt_const.sub c).div_const

lemma base : 3 < (path 0).re ∧ (path 0).re < 4 ∧
    0 < (path 0).im ∧ Real.log 2 * (path 0).re = π * (path 0).im := by
  have a : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have b : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have c : 3 < π := Real.pi_gt_three
  have e := congrArg Complex.re (pathEq 0)
  have f := congrArg Complex.im (pathEq 0)
  simp [wre,wim,Complex.mul_re,Complex.mul_im] at e f
  have d : Real.log 2 * (path 0).re = π * (path 0).im := by linarith
  have k : ((Real.log 2)^2 + π^2) * (path 0).re = 4*π^2 := by
    linear_combination Real.log 2 * d + π * f
  have x : 3 < (path 0).re := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (Real.log 2)^2 + π^2 by positivity)
    rw [k]
    nlinarith
  have y : 0 < (path 0).im := by
    apply pos_of_mul_pos_right _ Real.pi_pos.le
    rw [← d]
    exact mul_pos a (by linarith)
  refine ⟨x,?_,y,d⟩
  apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
  nlinarith [mul_pos a y]

lemma inside : path 0 ∈ region := by
  obtain ⟨x,x',y,d⟩ := base
  refine ⟨x,?_,?_⟩
  · have h : Real.exp (4 * Real.log 2) = 16 := by
      have g := Real.exp_nat_mul (Real.log 2) 4
      rw [Real.exp_log (by norm_num)] at g
      norm_num at g
      exact g
    rw [U,Complex.norm_exp]
    apply lt_trans _ (show (16:ℝ) < 17 by norm_num)
    rw [← h,Real.exp_lt_exp]
    simp [Complex.mul_re,Complex.mul_im]
    nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  · rw [V,Complex.norm_exp,Real.exp_lt_one_iff]
    simp [Complex.mul_re,Complex.mul_im]
    exact mul_pos Real.pi_pos y

lemma lead (s : ℂ) : U s * q s 2 = Complex.exp (-(w*s)) := by
  rw [U,qExp,← Complex.exp_add]
  unfold w
  congr 1
  ring

lemma coord {t : ℝ} (ht : t < 1) : U (path t) * q (path t) 2 = ↑(1-t) := by
  have a : (1:ℂ) - ↑t ≠ 0 := by exact_mod_cast (sub_pos.mpr ht).ne'
  rw [lead,pathEq,neg_sub,sub_eq_add_neg,Complex.exp_add,Complex.exp_log a,Complex.exp_neg]
  have e : Complex.exp (4*π*Complex.I) = 1 := by
    rw [show (4:ℂ)*π*Complex.I = 2*π*Complex.I + 2*π*Complex.I by ring,
      Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]
  rw [e,inv_one,mul_one]
  push_cast
  rfl

lemma nearPath : Tendsto (fun t : ℝ => path t) (𝓝[>] 0) (𝓝[≠] path 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨pathAnalytic.continuousAt.tendsto.comp (realApproach.mono_right
    nhdsWithin_le_nhds),?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  have a := coord hu
  have b := coord (show (0:ℝ) < 1 by norm_num)
  simp only [Complex.ofReal_zero,sub_zero,Complex.ofReal_one] at b
  intro e
  change path t = path 0 at e
  rw [e,b] at a
  have c : 1 = 1-t := by exact_mod_cast a
  linarith [show 0 < t from ht]

lemma nearSector : ∀ᶠ t : ℝ in 𝓝[>] 0, sector (path t) := by
  have g : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (path t).im :=
    (Complex.continuous_im.continuousAt.tendsto.comp
      (nearPath.mono_right nhdsWithin_le_nhds)).eventually (lt_mem_nhds base.2.2.1)
  filter_upwards [nearPath.eventually (mem_nhdsWithin_of_mem_nhds
    (regionOpen.mem_nhds inside)),g,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with t h ht hp hu
  have he := congrArg Complex.re (pathEq t)
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.sub_re,Complex.log_ofReal_re] at he
  simp [wre,wim,Complex.mul_re,Complex.mul_im] at he
  refine ⟨lt_trans (by norm_num) (show 3 < (path t).re from h.1),?_⟩
  rw [abs_of_pos ht]
  linarith [Real.log_neg (sub_pos.mpr hu) (show 1-t < 1 by linarith [show 0 < t from hp])]

def term (s : ℂ) (i : ℕ) :=
  Complex.sin ((↑(i+1 : ℕ) : ℂ) * (π*s)) * coeff s i

lemma sine (s : ℂ) (k : ℕ) : Complex.sin ((k:ℂ) * (π*s)) =
      (U s ^ k - V s ^ k) * Complex.I / 2 := by
    rw [Complex.sin,U,V,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
    rw [show -((k:ℂ) * (π*s)) * Complex.I = k * (-(π*s)*Complex.I) by ring,
      mul_assoc (k:ℂ) (π*s) Complex.I]

lemma splitTerm (s : ℂ) (i : ℕ) :
    (2/Complex.I) * term s i - remainder s i =
       (U s * q s 2)^(i+1) / (↑(i+1 : ℕ) : ℂ) := by
  have g (u v x : ℂ) : (2/Complex.I) * ((u-v)*Complex.I/2*x) = (u-v)*x := by
    field_simp
  rw [term,sine,g,remainder,mul_pow]
  unfold coeff diff
  ring

def isolated (A : ℂ → ℂ) (s : ℂ) :=
  (2/Complex.I) * (A s * ∑' i, coeff s i) - ∑' i, remainder s i

lemma meromorphic {A : ℂ → ℂ} (ha : MeromorphicAt A (path 0)) :
    MeromorphicAt (isolated A ∘ path) 0 :=
  (((MeromorphicAt.const (2/Complex.I) (path 0)).fun_mul
    (ha.fun_mul (cAnalytic inside).meromorphicAt)).fun_sub
      (rAnalytic inside).meromorphicAt).comp_analyticAt pathAnalytic

lemma identify {A : ℂ → ℂ} {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (hs : path t ∈ region)
    (hf : HasSum (term (path t)) (A (path t) * ∑' i, coeff (path t) i)) :
    isolated A (path t) = ↑(-Real.log t) := by
  have hr : Summable (remainder (path t)) := Summable.of_norm_bounded bSum (rBound hs)
  have g := (hf.mul_left (2/Complex.I)).sub hr.hasSum
  have b := Complex.ofRealCLM.hasSum
    (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1-t) (abs_lt.mpr ⟨by linarith,by linarith⟩))
  rw [sub_sub_cancel] at b
  apply g.unique
  apply b.congr_fun
  intro i
  rw [splitTerm,coord hu,Complex.ofRealCLM_apply]
  push_cast
  rfl

def D (s : ℂ) := ∑' n : ℕ, ‖q s (n+3)‖

lemma dnn (s : ℂ) : 0 ≤ D s := tsum_nonneg (fun _ => norm_nonneg _)

lemma qNorm (s : ℂ) (hn : 0 < n) : ‖q s n‖ = 1 / (n:ℝ)^s.re := by
  rw [q,norm_div,norm_one,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
    (by positivity)]

lemma qLess (hs : 1 < s.re) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ‖q s b‖ < ‖q s a‖ := by
  rw [qNorm s (ha.trans hab),qNorm s ha]
  exact one_div_lt_one_div_of_lt (by positivity)
    (Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hab) (by linarith))

lemma qTwo (hs : 1 < s.re) : 0 < ‖q s 2‖ ∧ ‖q s 2‖ < 1 := by
  have e := qLess hs (show 0 < 1 by decide) (show 1 < 2 by decide)
  exact ⟨by rw [qNorm s (by decide)]; positivity,by simpa [q] using e⟩

lemma dTail (hs : 1 < s.re) (i : ℕ) :
    ‖diff s i - q s 2 ^ (i+1)‖ ≤ D s * ‖q s 3‖^i := by
  have g : Summable (q s) := Complex.summable_one_div_nat_cpow.mpr hs
  have a := ((summable_nat_add_iff 3).mpr g).norm.mul_right (‖q s 3‖^i)
  have h (n : ℕ) : ‖q s (n+3) ^ (i+1)‖ ≤ ‖q s (n+3)‖ * ‖q s 3‖^i := by
    have v : ‖q s (n+3)‖ ≤ ‖q s 3‖ := by
      rcases n with _ | k
      · exact le_rfl
      · exact (qLess hs (by decide) (by omega)).le
    rw [norm_pow,pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) v _) (norm_nonneg _)
  have b := (Summable.of_norm_bounded a h).norm
  unfold D
  rw [tailEq hs,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm b).trans (b.tsum_le_tsum h a)

lemma dUpper (hs : 1 < s.re) (i : ℕ) :
    ‖diff s i‖ ≤ (D s + 1) * ‖q s 2‖^i := by
  have a := (qTwo hs).2.le
  have b : ‖q s 3‖ ≤ ‖q s 2‖ := (qLess hs (by decide) (by decide)).le
  apply (norm_le_norm_sub_add (diff s i) (q s 2^(i+1))).trans
  rw [add_mul,one_mul,norm_pow,pow_succ]
  exact add_le_add ((dTail hs i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) b i) (dnn s)))
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg (q s 2)) i) a)

lemma coeffSum (hs : 1 < s.re) : Summable (coeff s) := by
  have g := (summable_geometric_of_lt_one (norm_nonneg _) (qTwo hs).2).mul_left (D s + 1)
  exact Summable.of_norm_bounded g (fun i => (divBound (diff s i) i).trans (dUpper hs i))

lemma small {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) (C : ℝ) :
    ∀ᶠ i : ℕ in atTop, 2*C*a^i ≤ b^(i+1) := by
  have h : 0 < b := ha.trans_lt hb
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha h.le)
    ((div_lt_one h).mpr hb)).const_mul (2*C)
  rw [mul_zero] at g
  filter_upwards [g.eventually (gt_mem_nhds h)] with i hi
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),← pow_succ'] at hi
  exact hi.le

lemma dLower (hs : 1 < s.re) :
    ∀ᶠ i : ℕ in atTop, ‖q s 2‖^(i+1) ≤ 2*‖diff s i‖ := by
  have b : ‖q s 3‖ < ‖q s 2‖ := qLess hs (by decide) (by decide)
  filter_upwards [small (norm_nonneg _) b (D s)] with i hi
  have g := norm_le_norm_sub_add (q s 2^(i+1)) (diff s i)
  rw [norm_sub_rev,norm_pow] at g
  linarith [dTail hs i]

def growth (s : ℂ) := max ‖U s‖ ‖V s‖

lemma growthEq (s : ℂ) : growth s = Real.exp (π * |s.im|) := by
  simp [growth,U,V,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rcases le_total 0 s.im with h | h
  · rw [abs_of_nonneg h,max_eq_left]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg Real.pi_pos.le h]
  · rw [abs_of_nonpos h,max_eq_right]
    · ring_nf
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h]

lemma prodEq (s : ℂ) : ‖U s‖ * ‖V s‖ = 1 := by
  rw [← norm_mul,U,V,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,norm_one]

lemma sectorIff (hs : 1 < s.re) :
    sector s ↔ growth s * ‖q s 2‖ < 1 := by
  rw [sector,and_iff_right hs,growthEq,qExp,Complex.norm_exp,← Real.exp_add,
    Real.exp_lt_one_iff]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_im,
    Complex.ofReal_re,neg_zero,zero_mul,sub_zero]
  constructor <;> intro h <;> linarith

lemma sUpper (s : ℂ) (k : ℕ) : ‖Complex.sin (k * (π*s))‖ ≤ growth s ^ k := by
  rw [sine,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_pow,mul_two]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)

lemma expLower {x y : ℂ} (h : ‖x‖ < ‖y‖) :
    ∀ᶠ i : ℕ in atTop, ‖y‖^(i+1) ≤ 2 * ‖y^(i+1)-x^(i+1)‖ := by
  filter_upwards [small (norm_nonneg _) h ‖x‖] with i hi
  have a := norm_sub_norm_le (y^(i+1)) (x^(i+1))
  rw [norm_pow,norm_pow,pow_succ' ‖x‖] at a
  linarith

lemma sLower (hs : 1 < s.re) (e : ¬ sector s) :
    ∀ᶠ i : ℕ in atTop,
      growth s ^ (i+1) ≤ 4 * ‖Complex.sin ((↑(i+1 : ℕ) : ℂ)*(π*s))‖ := by
  have b : 1 ≤ growth s * ‖q s 2‖ := le_of_not_gt (mt (sectorIff hs).mpr e)
  have h : ‖U s‖ ≠ ‖V s‖ := by
    intro j
    have a := prodEq s
    rw [growth,j,max_self] at b
    rw [j] at a
    have g : ‖V s‖ = 1 := by nlinarith [norm_nonneg (V s)]
    rw [g,one_mul] at b
    exact (qTwo hs).2.not_ge b
  have g : ∀ᶠ i : ℕ in atTop,
      growth s ^ (i+1) ≤ 2 * ‖U s^(i+1)-V s^(i+1)‖ := by
    rcases lt_or_gt_of_ne h with f | f
    · filter_upwards [expLower f] with i hi
      rw [growth,max_eq_right f.le,norm_sub_rev]
      exact hi
    · unfold growth
      rw [max_eq_left f.le]
      exact expLower f
  filter_upwards [g] with i hi
  rw [sine,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
  linarith

lemma exactSector (hs : 1 < s.re) : Summable (term s) ↔ sector s := by
  constructor
  · intro h
    by_contra e
    have a : 1 ≤ growth s * ‖q s 2‖ := le_of_not_gt (mt (sectorIff hs).mpr e)
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_norm_bounded_eventually_nat (h.norm.mul_left 8)
    filter_upwards [sLower hs e,dLower hs] with i hu hv
    have b := (one_le_pow₀ (n := i+1) a)
    rw [mul_pow] at b
    have nn : 0 ≤ growth s := (norm_nonneg _).trans (le_max_left _ _)
    have c := b.trans (mul_le_mul hu hv (by positivity) (by positivity))
    change ‖1 / (↑(i+1 : ℕ) : ℝ)‖ ≤ 8 * ‖term s i‖
    rw [Real.norm_of_nonneg (by positivity),term,norm_mul,coeff,norm_div,Complex.norm_natCast,
      ← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold diff at c
    linarith
  · intro h
    have a := (sectorIff hs).mp h
    have nn : 0 ≤ growth s := (norm_nonneg _).trans (le_max_left _ _)
    have g := (summable_geometric_of_lt_one (by positivity) a).mul_left (growth s * (D s + 1))
    apply Summable.of_norm_bounded g
    intro i
    rw [term,norm_mul]
    apply (mul_le_mul (sUpper s (i+1)) ((divBound (diff s i) i).trans (dUpper hs i))
      (norm_nonneg _) (by positivity)).trans
    rw [mul_pow,pow_succ]
    exact le_of_eq (by ring)

def resonance := (4*π*Complex.I) / w

lemma resonant : resonance = path 0 := by simp [resonance,path]

def partialSine (s : ℂ) (N : ℕ) := ∑ i ∈ Finset.range N, term s i

def harmonic (N : ℕ) := ∑ i ∈ Finset.range N, (1 / ((i:ℝ)+1))

lemma resonanceLimit :
    ∃ c : ℂ, Tendsto (fun N : ℕ =>
      (2/Complex.I)*partialSine resonance N - ↑(harmonic N)) atTop (𝓝 c) := by
  rw [resonant]
  have hs : Summable (remainder (path 0)) := Summable.of_norm_bounded bSum (rBound inside)
  refine ⟨_,hs.hasSum.tendsto_sum_nat.congr ?_⟩
  have b := coord (show (0:ℝ) < 1 by norm_num)
  simp only [Complex.ofReal_zero,sub_zero,Complex.ofReal_one] at b
  intro N
  rw [partialSine,harmonic,Finset.mul_sum,Complex.ofReal_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have a := splitTerm (path 0) i
  rw [b,one_pow] at a
  push_cast at a ⊢
  linear_combination -a

lemma divergence (c : ℂ) :
    ¬ Tendsto (partialSine resonance) atTop (𝓝 c) := by
  intro h
  obtain ⟨d,g⟩ := resonanceLimit
  have j := (h.const_mul (2/Complex.I)).sub g
  have a : Tendsto (fun n => (↑(harmonic n) : ℂ)) atTop (𝓝 ((2/Complex.I)*c - d)) := by
    apply j.congr
    intro n
    ring
  have b := Complex.continuous_re.continuousAt.tendsto.comp a
  apply not_tendsto_atTop_of_tendsto_nhds b
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop


end HankelFactor
end
open HankelFactor

theorem OMA.solution : type_of% @OMA.S_mo_88754.main := by
  refine ⟨fun _ h => ⟨coeffSum h,exactSector h⟩,?_,?_⟩
  · obtain ⟨c,hc⟩ := resonanceLimit
    exact ⟨c,hc,divergence⟩
  rintro ⟨A,hA,he⟩
  have ha : MeromorphicAt A (path 0) :=
    hA _ (show 1 < (path 0).re from lt_trans (by norm_num) base.1)
  apply noLog (meromorphic ha)
  filter_upwards [nearSector,nearPath.eventually ha.eventually_analyticAt,
    nearPath.eventually (mem_nhdsWithin_of_mem_nhds (regionOpen.mem_nhds inside)),
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h g h' ht hu
  exact identify ht hu h' (he _ h g)
