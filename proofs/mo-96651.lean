import OMAStatements.S_mo_96651

/-!
# Finite Airy packets, Catalan bounds and the two first variations

Source: https://mathoverflow.net/questions/96651
Credit: @asieke. The MO discussion suggests analytic dependence on a
complex parameter. See Ablowitz and Segur for perturbation background.

The grading is by total Duhamel depth, counting both unary source and
binary nonlinear nodes. At grade n frequencies are at most (n+1)K.
Integrating |t|ⁿ pays for the derivative in the quadratic term exactly
at this scale. A Catalan convolution then gives a geometric majorant.
A separate tag at each leaf remembers the power of ε and, for degree
one, the parity of binary ancestors of the unary insertion. This yields
the printed linear equation with the opposite sign as well.
-/

open Filter Topology Finset MeasureTheory Set
open Complex (I)
open OMA.S_mo_96651

noncomputable section
namespace AiryPackets

variable {N n j : ℕ} {K A x t : ℝ} {k : Fin N → ℝ} {a : Fin N → ℂ} {ε : ℂ}

def freq (k : ℝ) := I * (k : ℂ)
def osc (k x : ℝ) := Complex.exp (freq k * x)

lemma normFreq (k : ℝ) : ‖freq k‖ = |k| := by simp [freq]

lemma normOsc (k x : ℝ) : ‖osc k x‖ = 1 := by
  rw [osc, freq, show I * (k:ℂ) * x = (↑(k*x) : ℂ)*I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma oscDeriv (k x : ℝ) : HasDerivAt (osc k) (osc k x * freq k) x := by
  have p : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
    convert Complex.ofRealCLM.hasDerivAt (x := x) using 1 <;> rfl
  convert (p.const_mul (freq k)).cexp using 1 <;> first | rfl | simp [osc]

lemma oscZero (k : ℝ) : osc k 0 = 1 := by simp [osc]
lemma oscAdd (k l x : ℝ) : osc (k+l) x = osc k x * osc l x := by
  simp only [osc, freq, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

lemma cube (k : ℝ) : freq (k^3) = -(freq k)^3 := by
  simp only [freq, mul_pow, Complex.ofReal_pow]
  rw [show Complex.I^3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

def primitive (k : ℝ) (a : ℝ → ℂ) (t : ℝ) :=
  osc (k^3) t * ∫ s in (0:ℝ)..t, osc (k^3) (-s) * a s

lemma oscCont (k : ℝ) : Continuous (osc k) := continuous_iff_continuousAt.mpr
  fun t => (oscDeriv k t).continuousAt

lemma duhamel (k : ℝ) {a : ℝ → ℂ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (primitive k a) (a t - primitive k a t * freq k ^ 3) t := by
  have c : Continuous (fun s => osc (k^3) (-s) * a s) :=
    ((oscCont _).comp continuous_neg).mul ha
  have g := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have e : osc (k^3) t * osc (k^3) (-t) = 1 := by
    simp [osc, ← Complex.exp_add]
  convert (oscDeriv (k^3) t).mul g using 1 <;> try rfl
  unfold primitive
  rw [cube]
  rw [← mul_assoc (osc (k^3) t) (osc (k^3) (-t)), e]
  ring

abbrev Tag := ℕ × Bool
abbrev Readout := Tag → ℂ

def rise (l : Tag) : Tag := (l.1+1,false)
def joinTag (l r : Tag) : Tag := (l.1+r.1, if l.1 = 0 then !r.2 else !l.2)
def power (e : ℂ) (l : Tag) := e^l.1
def selectDeg (j : ℕ) (l : Tag) : ℂ := if j = l.1 then 1 else 0
def switched (l : Tag) : ℂ := if l.1 = 1 then (if l.2 then -1 else 1) else 0

def bounded (w : Readout) := ∀ l, ‖w l‖ ≤ 1

lemma boundedPower (he : ‖ε‖ ≤ 1) : bounded (power ε) := by
  intro l
  rw [power, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) he

lemma boundedSel (j : ℕ) : bounded (selectDeg j) := by
  intro l
  unfold selectDeg
  split <;> simp

lemma boundedSwitch : bounded switched := by
  intro l
  unfold switched
  split_ifs <;> simp

lemma zeroPower : power 0 = selectDeg 0 := by
  ext l
  by_cases h : l.1 = 0
  · simp [power, selectDeg, h]
  · simp [power, selectDeg, h, Ne.symm h]

structure Pack where
  idx : Type
  fin : Fintype idx
  k : idx → ℝ
  tag : idx → Tag
  amp : idx → ℝ → ℂ
  ct : ∀ i, Continuous (amp i)

instance (P : Pack) : Fintype P.idx := P.fin

def size (P : Pack) (t : ℝ) := ∑ i, ‖P.amp i t‖
def band (P : Pack) (B : ℝ) := ∀ i, |P.k i| ≤ B

def val (P : Pack) (w : Readout) (j : ℕ) (x t : ℝ) :=
  ∑ i, w (P.tag i) * P.amp i t * osc (P.k i) x * freq (P.k i) ^ j

def seed (k : Fin N → ℝ) (a : Fin N → ℂ) : Pack where
  idx := Fin N
  fin := inferInstance
  k := k
  tag := fun _ => (0,false)
  amp := fun i t => osc (k i ^ 3) t * a i
  ct := fun _ => (oscCont _).mul continuous_const

def unite (P Q : Pack) : Pack where
  idx := P.idx ⊕ Q.idx
  fin := inferInstance
  k := Sum.elim P.k Q.k
  tag := Sum.elim P.tag Q.tag
  amp := Sum.elim P.amp Q.amp
  ct := by rintro (i|j); exact P.ct i; exact Q.ct j

def gather {n : ℕ} (P : Fin n → Pack) : Pack where
  idx := Σ i, (P i).idx
  fin := inferInstance
  k := fun i => (P i.1).k i.2
  tag := fun i => (P i.1).tag i.2
  amp := fun i => (P i.1).amp i.2
  ct := fun i => (P i.1).ct i.2

def unary (P : Pack) : Pack where
  idx := P.idx
  fin := P.fin
  k := P.k
  tag := fun i => rise (P.tag i)
  amp := P.amp
  ct := P.ct

def binary (P Q : Pack) : Pack where
  idx := P.idx × Q.idx
  fin := inferInstance
  k := fun i => P.k i.1 + Q.k i.2
  tag := fun i => joinTag (P.tag i.1) (Q.tag i.2)
  amp := fun i t => 6 * P.amp i.1 t * Q.amp i.2 t * freq (Q.k i.2)
  ct := fun i => ((continuous_const.mul (P.ct i.1)).mul (Q.ct i.2)).mul continuous_const

def integrate (P : Pack) : Pack where
  idx := P.idx
  fin := P.fin
  k := P.k
  tag := P.tag
  amp := fun i => primitive (P.k i) (P.amp i)
  ct := fun i => continuous_iff_continuousAt.mpr fun t =>
    (duhamel _ (P.ct i) t).continuousAt

lemma sizeSeed (k : Fin N → ℝ) (a : Fin N → ℂ) (t : ℝ) :
    size (seed k a) t = ∑ i, ‖a i‖ := by
  change (∑ i : Fin N, ‖osc (k i ^ 3) t * a i‖) = _
  simp only [norm_mul,normOsc,one_mul]

lemma sizeAdd (P Q : Pack) (t : ℝ) : size (unite P Q) t = size P t + size Q t := by
  unfold size
  exact Fintype.sum_sum_type (fun i => ‖(Sum.elim P.amp Q.amp i) t‖)

lemma sizeGather (P : Fin n → Pack) (t : ℝ) :
    size (gather P) t = ∑ i, size (P i) t :=
  Fintype.sum_sigma (fun i : Σ i, (P i).idx => ‖(P i.1).amp i.2 t‖)

lemma sizePos (P : Pack) (t : ℝ) : 0 ≤ size P t := sum_nonneg fun _ _ => norm_nonneg _

lemma sizeBinary (P Q : Pack) (hQ : band Q K) (t : ℝ) :
    size (binary P Q) t ≤ 6*K * size P t * size Q t := by
  change (∑ i : P.idx × Q.idx, ‖6 * P.amp i.1 t * Q.amp i.2 t * freq (Q.k i.2)‖) ≤ _
  rw [Fintype.sum_prod_type, size, size, mul_sum _ _ (6*K), sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  simp only [norm_mul, normFreq, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (hQ j) (by positivity)).trans_eq (by ring)

lemma valBound (P : Pack) {w : Readout} (hw : bounded w) (hP : band P K)
    (j : ℕ) (x t : ℝ) : ‖val P w j x t‖ ≤ size P t * K^j := by
  unfold val size
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, normFreq, normOsc, mul_one]
  exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hw _))
    (pow_le_pow_left₀ (abs_nonneg _) (hP i) _) (by positivity) (norm_nonneg _)

lemma monomial (n : ℕ) (t : ℝ) :
    (∫ s in uIoc 0 t, |s|^n) = |t|^(n+1)/((n:ℝ)+1) := by
  have plus (y : ℝ) (hy : 0 ≤ y) :
      (∫ s in (0:ℝ)..y, |s|^n) = y^(n+1)/((n:ℝ)+1) := by
    have e : EqOn (fun s : ℝ => |s|^n) (fun s => s^n) (uIcc 0 y) := by
      rw [uIcc_of_le hy]
      exact fun s hs => by simp only [abs_of_nonneg hs.1]
    rw [intervalIntegral.integral_congr e, integral_pow]
    simp
  rcases le_total 0 t with h|h
  · rw [uIoc_of_le h, ← intervalIntegral.integral_of_le h, abs_of_nonneg h, plus t h]
  · rw [uIoc_of_ge h, ← intervalIntegral.integral_of_le h, abs_of_nonpos h,
      ← plus (-t) (neg_nonneg.mpr h)]
    simpa using (intervalIntegral.integral_comp_neg (a := 0) (b := -t)
      (fun s : ℝ => |s|^n)).symm

lemma integralSize (P : Pack) (t : ℝ) : size (integrate P) t ≤ ∫ s in uIoc 0 t, size P s := by
  have c (i : P.idx) : IntegrableOn (fun s => ‖P.amp i s‖) (uIoc 0 t) :=
    (P.ct i).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change (∑ i : P.idx, ‖primitive (P.k i) (P.amp i) t‖) ≤
    ∫ s in uIoc 0 t, ∑ i : P.idx, ‖P.amp i s‖
  rw [integral_finsetSum _ (fun i _ => c i)]
  apply sum_le_sum
  intro i _
  rw [primitive, norm_mul, normOsc, one_mul]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp only [norm_mul,normOsc,one_mul,le_refl]

lemma integrateBound (P : Pack) {B : ℝ} (n : ℕ)
    (h : ∀ t, size P t ≤ ((n:ℝ)+1) * B * |t|^n) (t : ℝ) :
    size (integrate P) t ≤ B * |t|^(n+1) := by
  apply (integralSize P t).trans
  have c : Continuous (fun s : ℝ => ((n:ℝ)+1) * B * |s|^n) := by fun_prop
  have l := integral_mono_of_nonneg (μ := volume.restrict (uIoc 0 t))
    (Eventually.of_forall (sizePos P))
    (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Eventually.of_forall h)
  rw [integral_const_mul, monomial] at l
  exact l.trans_eq (by field_simp)

lemma valSpace (P : Pack) (w : Readout) (j : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => val P w j y t) (val P w (j+1) x t) x := by
  apply HasDerivAt.fun_sum
  intro i _
  convert ((oscDeriv (P.k i) x).const_mul (w (P.tag i) * P.amp i t)).mul_const
    (freq (P.k i)^j) using 1 <;> try rfl
  ring

lemma timeSeed (k : Fin N → ℝ) (a : Fin N → ℂ) (w : Readout) (x t : ℝ) :
    HasDerivAt (val (seed k a) w 0 x) (0 - val (seed k a) w 3 x t) t := by
  unfold val
  rw [zero_sub, ← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  change HasDerivAt (fun s => w (0,false) * (osc (k i^3) s * a i) *
    osc (k i) x * freq (k i)^0) (-(w (0,false) * (osc (k i^3) t * a i) *
    osc (k i) x * freq (k i)^3)) t
  convert ((((oscDeriv (k i^3) t).mul_const (a i)).const_mul
    (w (0,false))).mul_const (osc (k i) x)).mul_const (freq (k i)^0) using 1 <;> try rfl
  rw [cube]
  ring

lemma timeStep (P : Pack) (w : Readout) (x t : ℝ) :
    HasDerivAt (val (integrate P) w 0 x)
      (val P w 0 x t - val (integrate P) w 3 x t) t := by
  change HasDerivAt (fun s => ∑ i : P.idx, w (P.tag i) *
    primitive (P.k i) (P.amp i) s * osc (P.k i) x * freq (P.k i)^0)
    ((∑ i : P.idx, w (P.tag i) * P.amp i t * osc (P.k i) x * freq (P.k i)^0) -
    ∑ i : P.idx, w (P.tag i) * primitive (P.k i) (P.amp i) t *
    osc (P.k i) x * freq (P.k i)^3) t
  rw [← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert ((((duhamel _ (P.ct i) t).const_mul (w (P.tag i))).mul_const
    (osc (P.k i) x)).mul_const (freq (P.k i)^0)) using 1 <;> try rfl
  ring

def layer (k : Fin N → ℝ) (a : Fin N → ℂ) : ℕ → Pack
  | 0 => seed k a
  | n+1 => integrate (unite (unary (layer k a n))
      (gather (fun i : Fin (n+1) => binary (layer k a i.val) (layer k a (n-i.val)))))
termination_by n => n
decreasing_by all_goals omega

def src (k : Fin N → ℝ) (a : Fin N → ℂ) (n : ℕ) :=
  unite (unary (layer k a n))
    (gather (fun i : Fin (n+1) => binary (layer k a i.val) (layer k a (n-i.val))))

lemma next (k : Fin N → ℝ) (a : Fin N → ℂ) (n : ℕ) :
    layer k a (n+1) = integrate (src k a n) := by rw [layer]; rfl

structure Bounds (k : Fin N → ℝ) (a : Fin N → ℂ) (K A : ℝ) : Prop where
  hk : 1 ≤ K
  ha : 1 ≤ A
  nodes : ∀ i, |k i| ≤ K
  cost : ∑ i, ‖a i‖ ≤ A

lemma Bounds.pk (h : Bounds k a K A) : 0 < K := zero_lt_one.trans_le h.hk
lemma Bounds.pa (h : Bounds k a K A) : 0 < A := zero_lt_one.trans_le h.ha

lemma bandwidth (h : Bounds k a K A) (n : ℕ) : band (layer k a n) (((n:ℝ)+1)*K) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [layer]; simpa only [Nat.cast_zero,zero_add,one_mul] using
        (show band (seed k a) K from h.nodes)
    | succ n =>
      rw [next]
      intro z
      change (layer k a n).idx ⊕
        (Σ i : Fin (n+1), (layer k a i.val).idx × (layer k a (n-i.val)).idx) at z
      rcases z with p|⟨i,p,q⟩
      · change |(layer k a n).k p| ≤ _
        push_cast
        linarith [ih n (by omega) p, h.pk]
      · change |(layer k a i.val).k p + (layer k a (n-i.val)).k q| ≤ _
        apply (abs_add_le _ _).trans
        have b := ih (n-i.val) (by omega) q
        rw [Nat.cast_sub (by omega : i.val ≤ n)] at b
        push_cast
        linarith only [b, ih i.val i.isLt p]

def entry (k : Fin N → ℝ) (a : Fin N → ℂ) (w : Readout) (j n : ℕ) : Wave :=
  val (layer k a n) w j

def wave (k : Fin N → ℝ) (a : Fin N → ℂ) (w : Readout) (j : ℕ) : Wave :=
  fun x t => ∑' n, entry k a w j n x t

def drive (k : Fin N → ℝ) (a : Fin N → ℂ) (w : Readout) : ℕ → Wave
  | 0 => fun _ _ => 0
  | n+1 => val (src k a n) w 0

lemma layerTime (k : Fin N → ℝ) (a : Fin N → ℂ) (w : Readout) (n : ℕ) (x t : ℝ) :
    HasDerivAt (entry k a w 0 n x) (drive k a w n x t - entry k a w 3 n x t) t := by
  unfold entry
  cases n with
  | zero => rw [layer]; exact timeSeed k a w x t
  | succ n => rw [next]; exact timeStep _ _ _ _

def cost (K A : ℝ) := 1 + 6*K*A
def coeff (K A : ℝ) (n : ℕ) := A * cost K A ^ n * catalan n
def major (K A : ℝ) (n : ℕ) (t : ℝ) := coeff K A n * |t|^n

lemma costPos (h : Bounds k a K A) : 0 < cost K A := by
  have p := h.pk
  have q := h.pa
  unfold cost
  positivity

lemma catMono (n : ℕ) : (catalan n : ℝ) ≤ catalan (n+1) := by
  suffices catalan n ≤ catalan (n+1) by exact_mod_cast this
  rw [catalan_succ]
  have e := Finset.single_le_sum
    (f := fun i : Fin (n+1) => catalan i.val * catalan (n-i.val))
    (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  simpa using e

lemma catBound (n : ℕ) : (catalan n : ℝ) ≤ 4^n := by
  have h : catalan n ≤ 4^n := by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)
  exact_mod_cast h

lemma convolution (K A : ℝ) (n : ℕ) (t : ℝ) :
    (∑ i : Fin (n+1), major K A i.val t * major K A (n-i.val) t) =
    A^2 * cost K A ^ n * catalan (n+1) * |t|^n := by
  rw [catalan_succ, Nat.cast_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  have e : (i:ℕ) + (n-(i:ℕ)) = n := Nat.add_sub_of_le (by omega)
  have w : cost K A ^ n = cost K A ^ (i:ℕ) * cost K A ^ (n-i.val) := by
    rw [← pow_add,e]
  have v : |t|^n = |t|^(i:ℕ) * |t|^(n-i.val) := by rw [← pow_add,e]
  unfold major coeff
  rw [w,v,Nat.cast_mul]
  ring

lemma nonlinearBound (h : Bounds k a K A) (t : ℝ) (n : ℕ)
    (ih : ∀ j < n+1, size (layer k a j) t ≤ major K A j t) (i : Fin (n+1)) :
    size (binary (layer k a i.val) (layer k a (n-i.val))) t ≤
      (6*((n:ℝ)+1)*K) * (major K A i.val t * major K A (n-i.val) t) := by
  have p := h.pk
  have a1 := ih i.val i.isLt
  have a2 := ih (n-i.val) (by omega)
  have v : 6 * (((↑(n-i.val):ℝ)+1)*K) ≤ 6 * ((n:ℝ)+1)*K := by
    rw [Nat.cast_sub (by omega : i.val ≤ n)]
    nlinarith [show 0 ≤ (i.val:ℝ)*K by positivity]
  apply (sizeBinary _ _ (bandwidth h _) t).trans
  rw [mul_assoc (6 * _) (size _ _)]
  exact mul_le_mul v (mul_le_mul a1 a2 (sizePos _ _) ((sizePos _ _).trans a1))
    (mul_nonneg (sizePos _ _) (sizePos _ _)) (by positivity)

lemma sourceBound (h : Bounds k a K A) (t : ℝ) (n : ℕ)
    (ih : ∀ j < n+1, size (layer k a j) t ≤ major K A j t) :
    size (src k a n) t ≤ ((n:ℝ)+1) * coeff K A (n+1) * |t|^n := by
  have p := h.pk
  have q := h.pa
  have c := costPos h
  rw [src, sizeAdd, sizeGather]
  have b := sum_le_sum (s := univ) (fun i _ => nonlinearBound h t n ih i)
  rw [← mul_sum, convolution] at b
  have u : size (unary (layer k a n)) t ≤
      ((n:ℝ)+1) * A * cost K A^n * catalan (n+1) * |t|^n := by
    apply (ih n (by omega)).trans
    unfold major coeff
    have g := catMono n
    have m : A ≤ ((n:ℝ)+1)*A := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    gcongr
  apply (add_le_add u b).trans
  unfold coeff
  rw [pow_succ]
  unfold cost
  exact le_of_eq (by ring)

lemma layerBound (h : Bounds k a K A) (n : ℕ) (t : ℝ) :
    size (layer k a n) t ≤ major K A n t := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero => rw [layer,sizeSeed]; simpa [major,coeff] using h.cost
    | succ n =>
      rw [next]
      exact integrateBound _ n (fun s => sourceBound h s n (fun i hi => ih i hi s)) t

lemma allSources (h : Bounds k a K A) (n : ℕ) (t : ℝ) :
    size (src k a n) t ≤ ((n:ℝ)+1) * coeff K A (n+1) * |t|^n :=
  sourceBound h t n (fun i _ => layerBound h i t)

def spanT (K A : ℝ) := 1 / (8 * cost K A)

lemma spanPos (h : Bounds k a K A) : 0 < spanT K A :=
  div_pos one_pos (mul_pos (by norm_num) (costPos h))

lemma growth (h : Bounds k a K A) (ht : |t| < spanT K A) (n : ℕ) :
    (4*cost K A)^n * |t|^n ≤ (1/2:ℝ)^n := by
  have c := costPos h
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [spanT, lt_div_iff₀ (by positivity)] at ht
  linarith

lemma massBound (h : Bounds k a K A) (ht : |t| < spanT K A) (n : ℕ) :
    size (layer k a n) t ≤ A * (1/2:ℝ)^n := by
  have p := h.pa
  have c := costPos h
  apply (layerBound h n t).trans
  unfold major coeff
  calc
    _ ≤ A * cost K A ^ n * 4^n * |t|^n := by gcongr; exact catBound n
    _ = A * ((4*cost K A)^n * |t|^n) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (growth h ht n) p.le

def spaceMaj (K A : ℝ) (j n : ℕ) := A * (1/2:ℝ)^n * (((n:ℝ)+1)*K)^j
def timeMaj (K A : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 4*cost K A*A * ((n:ℝ)+1) * (1/2:ℝ)^n

lemma boundEntry (h : Bounds k a K A) (ht : |t| < spanT K A)
    {w : Readout} (hw : bounded w) (j n : ℕ) (x : ℝ) :
    ‖entry k a w j n x t‖ ≤ spaceMaj K A j n := by
  have p := h.pk
  exact (valBound _ hw (bandwidth h n) j x t).trans
    (mul_le_mul_of_nonneg_right (massBound h ht n) (by positivity))

lemma valSize (P : Pack) {w : Readout} (hw : bounded w) (x t : ℝ) :
    ‖val P w 0 x t‖ ≤ size P t := by
  unfold val size
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [pow_zero, mul_one, norm_mul, norm_mul, normOsc, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw _)

lemma boundDrive (h : Bounds k a K A) (ht : |t| < spanT K A)
    {w : Readout} (hw : bounded w) (n : ℕ) (x : ℝ) :
    ‖drive k a w n x t‖ ≤ timeMaj K A n := by
  cases n with
  | zero => simp [drive, timeMaj]
  | succ n =>
    have p := h.pa
    have c := costPos h
    apply (valSize (src k a n) hw x t).trans
    apply (allSources h n t).trans
    rw [coeff, timeMaj]
    calc
      _ ≤ ((n:ℝ)+1) * (A * cost K A ^ (n+1) * 4^(n+1)) * |t|^n :=
        by gcongr; exact catBound _
      _ = 4*cost K A*A * ((n:ℝ)+1) * ((4*cost K A)^n * |t|^n) :=
        by rw [mul_pow,pow_succ,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (growth h ht n) (by positivity)

lemma polySum (j : ℕ) : Summable (fun n : ℕ => ((n:ℝ)+1)^j * (1/2:ℝ)^n) := by
  have g := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one
    j (r := (1/2:ℝ)) (by norm_num))
  apply (g.mul_left 2).congr
  intro n
  push_cast
  rw [pow_succ]
  ring

lemma spaceSum (K A : ℝ) (j : ℕ) : Summable (spaceMaj K A j) := by
  apply ((polySum j).mul_left (A*K^j)).congr
  intro n
  unfold spaceMaj
  rw [mul_pow]
  ring

lemma timeSum (K A : ℝ) : Summable (timeMaj K A) := by
  apply (summable_nat_add_iff 1).mp
  apply ((polySum 1).mul_left (4*cost K A*A)).congr
  intro n
  rw [timeMaj]
  ring

variable {w : Readout}

lemma sumEntry (h : Bounds k a K A) (ht : |t| < spanT K A) (hw : bounded w) (j : ℕ) (x : ℝ) :
    Summable (fun n => entry k a w j n x t) :=
  (spaceSum K A j).of_norm_bounded (fun n => boundEntry h ht hw j n x)

lemma sumDrive (h : Bounds k a K A) (ht : |t| < spanT K A) (hw : bounded w) (x : ℝ) :
    Summable (fun n => drive k a w n x t) :=
  (timeSum K A).of_norm_bounded (fun n => boundDrive h ht hw n x)

lemma spaceDer (h : Bounds k a K A) (ht : |t| < spanT K A) (hw : bounded w) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y => wave k a w j y t) (wave k a w (j+1) x t) x :=
  hasDerivAt_tsum (g := fun n y => entry k a w j n y t)
    (g' := fun n y => entry k a w (j+1) n y t) (spaceSum K A (j+1))
    (fun n y => valSpace (layer k a n) w j y t)
    (fun n y => boundEntry h ht hw (j+1) n y) (sumEntry h ht hw j x) x

lemma timeDer (h : Bounds k a K A) (ht : |t| < spanT K A) (hw : bounded w) (x : ℝ) :
    HasDerivAt (wave k a w 0 x)
      ((∑' n, drive k a w n x t) - wave k a w 3 x t) t := by
  have p (s : ℝ) (hs : s ∈ Ioo (-spanT K A) (spanT K A)) : |s| < spanT K A :=
    abs_lt.mpr hs
  have l := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => entry k a w 0 n x)
    (g' := fun n s => drive k a w n x s - entry k a w 3 n x s)
    ((timeSum K A).add (spaceSum K A 3)) isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => layerTime k a w n x s) (fun n s hs =>
      (norm_sub_le _ _).trans (add_le_add (boundDrive h (p s hs) hw n x)
        (boundEntry h (p s hs) hw 3 n x)))
    (abs_lt.mp ht) (sumEntry h ht hw 0 x) (abs_lt.mp ht)
  rw [Summable.tsum_sub (sumDrive h ht hw x) (sumEntry h ht hw 3 x)] at l
  exact l

lemma dxWave (h : Bounds k a K A) (ht : |t| < spanT K A) (hw : bounded w) (j : ℕ) (x : ℝ) :
    dx (wave k a w j) x t = wave k a w (j+1) x t := (spaceDer h ht hw j x).deriv

lemma classicalWave (h : Bounds k a K A) (ht : |t| < spanT K A) (hw : bounded w)
    (F : Wave) (eq : ∀ x, ∑' n, drive k a w n x t = F x t) :
    Airy (wave k a w 0) F t := by
  have d1 (x : ℝ) := dxWave h ht hw 0 x
  have d2 (x : ℝ) : dx (dx (wave k a w 0)) x t = wave k a w 2 x t := by
    rw [dx, show (fun y => dx (wave k a w 0) y t) = (fun y => wave k a w 1 y t) from funext d1]
    exact (spaceDer h ht hw 1 x).deriv
  have d3 (x : ℝ) : dx (dx (dx (wave k a w 0))) x t = wave k a w 3 x t := by
    rw [dx, show (fun y => dx (dx (wave k a w 0)) y t) = (fun y => wave k a w 2 y t)
      from funext d2]
    exact (spaceDer h ht hw 2 x).deriv
  intro x
  simp only [d3, d2, d1, ← eq]
  exact ⟨spaceDer h ht hw 0 x,spaceDer h ht hw 1 x,spaceDer h ht hw 2 x,timeDer h ht hw x⟩

lemma addVal (P Q : Pack) (w : Readout) (x t : ℝ) :
    val (unite P Q) w 0 x t = val P w 0 x t + val Q w 0 x t := by
  let Y := unite P Q
  exact Fintype.sum_sum_type (fun i : P.idx ⊕ Q.idx =>
    w (Y.tag i) * Y.amp i t * osc (Y.k i) x * freq (Y.k i)^0)

lemma gatherVal (P : Fin n → Pack) (w : Readout) (x t : ℝ) :
    val (gather P) w 0 x t = ∑ i, val (P i) w 0 x t :=
  Fintype.sum_sigma (fun i : Σ i, (P i).idx => w ((P i.1).tag i.2) *
    (P i.1).amp i.2 t * osc ((P i.1).k i.2) x * freq ((P i.1).k i.2)^0)

lemma unaryVal (P : Pack) {w z : Readout} {e : ℂ} (h : ∀ l, w (rise l) = e * z l)
    (x t : ℝ) : val (unary P) w 0 x t = e * val P z 0 x t := by
  change (∑ i : P.idx, w (rise (P.tag i)) * P.amp i t * osc (P.k i) x * freq (P.k i)^0) = _
  rw [val, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [h]
  ring

lemma productExpand {α β : Type} [Fintype α] [Fintype β]
    (c : ℂ) (U : α → ℂ) (V : β → ℂ) :
    c * (∑ i, U i) * (∑ j, V j) = ∑ i, ∑ j, c * U i * V j := by
  rw [mul_sum _ _ c, sum_mul]
  exact sum_congr rfl fun i _ => mul_sum _ _ _

lemma binaryVal (P Q : Pack) {w l r u v : Readout} {s c : ℂ}
    (h : ∀ i j, w (joinTag i j) = s*l i*r j + c*u i*v j) (x t : ℝ) :
    val (binary P Q) w 0 x t =
      6*s * val P l 0 x t * val Q r 1 x t +
      6*c * val P u 0 x t * val Q v 1 x t := by
  change (∑ i : P.idx × Q.idx, w (joinTag (P.tag i.1) (Q.tag i.2)) *
    (6 * P.amp i.1 t * Q.amp i.2 t * freq (Q.k i.2)) *
    osc (P.k i.1 + Q.k i.2) x * freq (P.k i.1 + Q.k i.2)^0) = _
  unfold val
  rw [Fintype.sum_prod_type, productExpand, productExpand, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [h,oscAdd]
  ring

lemma selProd (p q : Tag) :
    selectDeg 1 (joinTag p q) =
      (1:ℂ)*selectDeg 0 p*selectDeg 1 q + 1*selectDeg 1 p*selectDeg 0 q := by
  rcases p with ⟨(_|(_|p)),b⟩ <;> rcases q with ⟨(_|(_|q)),c⟩ <;>
    norm_num [selectDeg, joinTag]
  omega

lemma switchProd (p q : Tag) :
    switched (joinTag p q) =
      (-1:ℂ)*selectDeg 0 p*switched q + (-1)*switched p*selectDeg 0 q := by
  rcases p with ⟨p,b⟩
  rcases q with ⟨q,c⟩
  by_cases h : p+q = 1
  · have g : p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 := by omega
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases b <;> cases c <;>
      norm_num [switched,joinTag,selectDeg]
  · have e : ¬(p = 0 ∧ q = 1) := by omega
    have f : ¬(p = 1 ∧ q = 0) := by omega
    simp only [switched,joinTag,selectDeg, if_neg h]
    split_ifs <;> first | ring1 | omega

lemma cauchyProduct (h : Bounds k a K A) (ht : |t| < spanT K A)
    {p q : Readout} (hp : bounded p) (hq : bounded q) (c : ℂ) (x : ℝ) :
    HasSum (fun n : ℕ => ∑ i : Fin (n+1), c * entry k a p 0 i.val x t *
      entry k a q 1 (n-i.val) x t)
      (c * wave k a p 0 x t * wave k a q 1 x t) := by
  rw [mul_assoc]
  apply ((hasSum_sum_range_mul_of_summable_norm (sumEntry h ht hp 0 x).norm
    (sumEntry h ht hq 1 x).norm).mul_left c).congr_fun
  intro n
  rw [sum_range, mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

lemma sumSource (h : Bounds k a K A) (ht : |t| < spanT K A)
    {w z p q r v : Readout} (hw : bounded w) (hz : bounded z)
    (hp : bounded p) (hq : bounded q) (hr : bounded r) (hv : bounded v)
    {b s c : ℂ} (base : ∀ i, w (rise i) = b * z i)
    (prod : ∀ i j, w (joinTag i j) = s*p i*q j + c*r i*v j) (x : ℝ) :
    (∑' n, drive k a w n x t) =
      b * wave k a z 0 x t +
      (6*s * wave k a p 0 x t * wave k a q 1 x t +
       6*c * wave k a r 0 x t * wave k a v 1 x t) := by
  rw [(sumDrive h ht hw x).tsum_eq_zero_add, drive, zero_add]
  apply HasSum.tsum_eq
  apply (((sumEntry h ht hz 0 x).hasSum.mul_left b).add
    ((cauchyProduct h ht hp hq (6*s) x).add (cauchyProduct h ht hr hv (6*c) x))).congr_fun
  intro n
  rw [drive,src, addVal, gatherVal, unaryVal _ base, ← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => binaryVal _ _ prod x t)

lemma fullPDE (h : Bounds k a K A) (ht : |t| < spanT K A) (he : ‖ε‖ ≤ 1) :
    Airy (wave k a (power ε) 0) (forcing ε (wave k a (power ε) 0)) t := by
  have p := boundedPower he
  apply classicalWave h ht p
  intro x
  have b (l : Tag) : power ε (rise l) = ε * power ε l := by
    simp [power,rise,pow_succ,mul_comm]
  have q (i j : Tag) : power ε (joinTag i j) =
      (1:ℂ)*power ε i*power ε j + 0*power ε i*power ε j := by
    simp [power,joinTag,pow_add]
  rw [sumSource h ht p p p p p p b q, forcing, dxWave h ht p]
  ring

lemma variationPDE (h : Bounds k a K A) (ht : |t| < spanT K A)
    {w : Readout} (hw : bounded w) (s : ℂ)
    (base : ∀ i, w (rise i) = 1 * selectDeg 0 i)
    (prod : ∀ i j, w (joinTag i j) =
      s * selectDeg 0 i * w j + s * w i * selectDeg 0 j) :
    Airy (wave k a w 0) (variation s (wave k a (selectDeg 0) 0) (wave k a w 0)) t := by
  apply classicalWave h ht hw
  intro x
  have p := boundedSel 0
  rw [sumSource h ht hw p p hw hw p base prod, variation, dxWave h ht p, dxWave h ht hw]
  ring

lemma selRise (l : Tag) : selectDeg 1 (rise l) = 1 * selectDeg 0 l := by
  simp [selectDeg, rise, eq_comm]

lemma swRise (l : Tag) : switched (rise l) = 1 * selectDeg 0 l := by
  simp [switched, rise, selectDeg, eq_comm]

lemma initial (k : Fin N → ℝ) (a : Fin N → ℂ) (w : Readout) (x : ℝ) :
    wave k a w 0 x 0 = w (0,false) * datum k a x := by
  unfold wave
  rw [tsum_eq_single 0]
  · rw [entry,layer,datum,mul_sum]
    change (∑ i : Fin N, w (0,false) * (osc (k i^3) 0 * a i) * osc (k i) x *
      freq (k i)^0) = _
    apply sum_congr rfl
    intro i _
    rw [oscZero,osc,freq]
    ring
  intro n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [entry,next]
  unfold val
  apply sum_eq_zero
  intro i _
  simp [integrate,primitive]

def sliceMass (P : Pack) (t : ℝ) (j : ℕ) :=
  ∑ i, if j = (P.tag i).1 then ‖P.amp i t‖ else 0

lemma sliceSum (P : Pack) (t : ℝ) : HasSum (sliceMass P t) (size P t) := by
  unfold sliceMass size
  apply hasSum_sum
  intro i _
  exact hasSum_ite_eq _ _

lemma slicePos (P : Pack) (t : ℝ) (j : ℕ) : 0 ≤ sliceMass P t j := by
  unfold sliceMass
  apply sum_nonneg
  intro i _
  split <;> positivity

lemma sliceBound (P : Pack) (x t : ℝ) (j : ℕ) :
    ‖val P (selectDeg j) 0 x t‖ ≤ sliceMass P t j := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [pow_zero, mul_one, norm_mul, norm_mul, normOsc, mul_one]
  unfold selectDeg
  split <;> simp

lemma sliced (P : Pack) (x t : ℝ) (e : ℂ) :
    HasSum (fun j => e^j * val P (selectDeg j) 0 x t) (val P (power e) 0 x t) := by
  unfold val
  simp_rw [mul_sum]
  apply hasSum_sum
  intro i _
  let F (j : ℕ) := e^j * (selectDeg j (P.tag i) * P.amp i t * osc (P.k i) x * freq (P.k i)^0)
  have z : ∀ j, j ≠ (P.tag i).1 → F j = 0 := by
    intro j hj
    simp [F,selectDeg,hj]
  simpa [F,power,selectDeg,mul_assoc] using hasSum_single (P.tag i).1 z

def table (k : Fin N → ℝ) (a : Fin N → ℂ) (t : ℝ) (n j : ℕ) := sliceMass (layer k a n) t j

lemma sumTable (h : Bounds k a K A) (ht : |t| < spanT K A) :
    Summable (Function.uncurry (table k a t)) ∧
      (∑' j, ∑' n, table k a t n j) ≤ 2*A := by
  have g := (hasSum_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)).mul_left A
  have l : Summable (fun n => size (layer k a n) t) :=
    .of_nonneg_of_le (fun _ => sizePos _ _) (massBound h ht) g.summable
  have e (n : ℕ) : (∑' j, table k a t n j) = size (layer k a n) t :=
    (sliceSum _ _).tsum_eq
  have s : Summable (Function.uncurry (table k a t)) := by
    apply (summable_prod_of_nonneg (fun _ => slicePos _ _ _)).mpr
    exact ⟨fun n => (sliceSum (layer k a n) t).summable, l.congr (fun n => (e n).symm)⟩
  refine ⟨s,?_⟩
  rw [s.tsum_comm]
  simp_rw [e]
  apply (l.tsum_le_tsum (massBound h ht) g.summable).trans
  rw [g.tsum_eq]
  linarith

lemma coefficientBound (h : Bounds k a K A) (ht : |t| < spanT K A) (x : ℝ) :
    Summable (fun j => ‖wave k a (selectDeg j) 0 x t‖) ∧
      (∑' j, ‖wave k a (selectDeg j) 0 x t‖) ≤ 2*A := by
  obtain ⟨s,b⟩ := sumTable h ht
  have l : Summable (fun j => ∑' n, table k a t n j) := s.prod_symm.prod
  have q (j : ℕ) : ‖wave k a (selectDeg j) 0 x t‖ ≤ ∑' n, table k a t n j := by
    have d := (sumEntry h ht (boundedSel j) 0 x).norm
    exact (norm_tsum_le_tsum_norm d).trans
      (d.tsum_le_tsum (fun n => sliceBound _ x t j) (s.prod_symm.prod_factor j))
  have a := Summable.of_nonneg_of_le (fun j => norm_nonneg _) q l
  exact ⟨a,(a.tsum_le_tsum q l).trans b⟩

lemma expansion (h : Bounds k a K A) (ht : |t| < spanT K A) (he : ‖ε‖ ≤ 1) (x : ℝ) :
    HasSum (fun j => ε^j * wave k a (selectDeg j) 0 x t) (wave k a (power ε) 0 x t) := by
  let F (n j : ℕ) := ε^j * entry k a (selectDeg j) 0 n x t
  have s : Summable (Function.uncurry F) := by
    apply (sumTable h ht).1.of_norm_bounded
    rintro ⟨n,j⟩
    simp only [Function.uncurry_apply_pair,F,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)).trans
      (sliceBound _ _ _ _)
  have e (j : ℕ) : (∑' n, F n j) = ε^j * wave k a (selectDeg j) 0 x t := by
    unfold F wave
    rw [tsum_mul_left]
  have q (n : ℕ) : (∑' j, F n j) = entry k a (power ε) 0 n x t :=
    (sliced _ _ _ _).tsum_eq
  have a : HasSum (fun j => ∑' n, F n j) (∑' j, ∑' n, F n j) := s.prod_symm.prod.hasSum
  rw [s.tsum_comm] at a
  simp_rw [q, e] at a
  exact a


end AiryPackets
end

open AiryPackets

theorem OMA.solution : type_of% @OMA.S_mo_96651.main := by
  intro N k a K A hK hA hk ha
  have h : Bounds k a K A := ⟨hK,hA,hk,ha⟩
  refine ⟨fun e => wave k a (power e) 0, fun j => wave k a (selectDeg j) 0,
    wave k a switched 0, ?_, ?_, ?_⟩
  · simp only [zeroPower]
  · intro x
    simp [initial,switched,selectDeg,power]
  intro t ht
  change |t| < spanT K A at ht
  have z := fullPDE h ht (ε := 0) (by simp)
  rw [zeroPower] at z
  exact ⟨z, variationPDE h ht (boundedSel 1) 1 selRise selProd,
    variationPDE h ht boundedSwitch (-1) swRise switchProd, coefficientBound h ht,
    fun _ he => ⟨fullPDE h ht he, expansion h ht he⟩⟩
