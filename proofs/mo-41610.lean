import OMAStatements.S_mo_41610

/-!
# A continuous transverse velocity for arbitrary surface monodromy
Source: https://mathoverflow.net/questions/41610/flows-inducing-merely-continuous-monodromy-on-a-fibration
Credit: @Cameron-Lyons

Topological reduction. In the smooth return coordinates use a strip
from the identity to f⁻¹ h. The given isotopy allows a locally finite
(in space) sequence of disk changes. Indeed, on a compact exhaustion,
use isotopy extension to copy the residual isotopy on a neighborhood
of the next compact set, retaining the already fixed smaller compact
set. Divide time into finitely many pieces and fragment this compactly
supported ambient isotopy into chart disks off that smaller set. After
factoring out the resulting path on the right, the new residual is
stationary on the next compact set. At time one these factorizations
concatenate in order. Both endpoints and inverses stabilize locally.
Here one uses Edwards–Kirby, Deformations of spaces of imbeddings,
the relative deformation theorem and isotopy extension.

For one compactly supported homeomorphism of a coordinate disk,
work in the plane with a margin around the support. Choose nested
compact disks exhausting a slightly larger disk. At stage j cover
the current compact disk by small grid disks of radius Rj whose
doubles lie inside the next one. A fixed number m of colors suffices
to make the doubles disjoint within each color. Use Rj ≤ 4^(-mj)
starting at j = 1. Local fragmentation of a sufficiently small
homeomorphism supported in the current disk gives m factors, one
in each color union. This follows by the relative Edwards–Kirby
deformation applied successively to compact cores of the color
unions covering a slightly enlarged support, preserving the cores
already treated and the exterior. The factors are taken compactly
supported in those unions. No uniform fragmentation threshold is
required.

Start with one smooth approximation on a larger chart disk. Choose
it so close that the residual is small enough for stage one. At
each stage approximate all the disk factors by smooth changes,
arbitrarily accurately, so the next residual has displacement < 2^(-j)
and satisfies the next fragmentation threshold. This is the usual
relative surface smoothing (use a sufficiently fine triangulation in
Hatcher's The Kirby Torus Trick for Surfaces, proof of Theorem B).
Smooth disk changes are smoothly isotopic to the identity with support
inside the disk by Smale's disk theorem. Reparametrize each isotopy
to run over [-1,1], stationary at both ends. The intermediate products
still converge, since each of the m layers moves points by at most
2 Rj. The single initial stage costs only one extra time interval.

On each disk take b radial with magnitude r for r ≤ Rj, 2 Rj - r
in the outer annulus, zero beyond. This is 1-Lipschitz, by the radial
and tangential slope bounds on segments. On each inner disk
b(x) = x - center. This gives
exactly layer, with no uniform control whatsoever on the speeds.
Half-disks can be treated by reflection of boundary-preserving
isotopies. The radial changes there preserve the boundary line.

Analytic construction below. Compress during each motion, using
a smooth pulse. The speed becomes bounded by a universal multiple
of the radius. The differentiated series then converges uniformly
even with dyadic time compression. Its time derivative, composed with
the inverse strip homeomorphism, gives the continuous velocity.
The field (1,V) agrees with the vertical direction at both seams.
Thus consecutive strips glue, and on a noncompact surface they
stabilize locally towards the last seam. The smooth identification
by f gives the required return h.
-/

namespace OMA.S_mo_41610

open Filter Function Set Metric
open scoped Classical Topology NNReal BigOperators

noncomputable section

/-! ## Invertible compressions by the contraction principle -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def compress (b : E → E) (u : ℝ) (x : E) := x - u • b x

lemma compress_bijective [CompleteSpace E] {b : E → E} (hb : LipschitzWith 1 b)
    {u : ℝ} (hu : 0 ≤ u) (hus : u < 1) : Bijective (compress b u) := by
  let g (y : E) := fun x => y + u • b x
  have hc (y) : ContractingWith (⟨u,hu⟩ : ℝ≥0) (g y) := by
    refine ⟨NNReal.coe_lt_one.mp hus, LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    have hl : dist (b x) (b z) ≤ dist x z := by simpa using hb.dist_le_mul x z
    simp only [g, dist_add_left, dist_smul₀, Real.norm_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hl hu
  have eq (x y) : compress b u x = y ↔ IsFixedPt (g y) x := by
    change x - u • b x = y ↔ y + u • b x = x
    rw [sub_eq_iff_eq_add,eq_comm]
  constructor
  · intro x z hx
    exact (hc _).fixedPoint_unique' ((eq _ _).mp hx) ((eq _ _).mp rfl)
  · intro y
    exact ⟨_,(eq _ _).mpr (hc y).fixedPoint_isFixedPt⟩

lemma depth {M R : ℝ} (hm : 0 ≤ M) (hr : 0 < R) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ (1-a)*M ≤ R := by
  have h : 0 < M+R := by linarith
  refine ⟨M/(M+R), div_nonneg hm h.le, (div_lt_iff₀ h).mpr (by linarith), ?_⟩
  field_simp
  nlinarith [sq_nonneg R]

end

/-! ## One fixed smooth cutoff -/

def pulse : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

lemma pulse_reg : ContDiff ℝ 1 (fun t => pulse t) := pulse.contDiff (n := 1)

lemma pulse_d (t : ℝ) : HasDerivAt (fun s => pulse s) (deriv pulse t) t :=
  (pulse_reg.differentiable one_ne_zero t).hasDerivAt

lemma pulse_cont : Continuous (deriv pulse) := pulse_reg.continuous_deriv le_rfl

lemma pulse_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖deriv pulse t‖ ≤ K := by
  obtain ⟨K,hK⟩ := pulse.hasCompactSupport.deriv.exists_bound_of_continuous pulse_cont
  exact ⟨K, (norm_nonneg _).trans (hK 0), hK⟩

lemma pulse_on {t : ℝ} (ht : |t| ≤ 1) : pulse t = 1 :=
  pulse.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ht)

lemma pulse_off {t : ℝ} (ht : 2 ≤ |t|) : pulse t = 0 :=
  pulse.zero_of_le_dist (by rw [dist_zero_right]; exact ht)

lemma amp {a : ℝ} (ha : 0 ≤ a) (hl : a < 1) (t : ℝ) :
    0 ≤ a * pulse t ∧ a * pulse t < 1 :=
  ⟨mul_nonneg ha pulse.nonneg, (mul_le_of_le_one_right ha pulse.le_one).trans_lt hl⟩

lemma change_rate {K a : ℝ} (ha : 0 ≤ a) (hl : a < 1)
    (hk : ∀ t, ‖deriv pulse t‖ ≤ K) (t : ℝ) : ‖a * deriv pulse t‖ ≤ K := by
  rw [norm_mul,Real.norm_of_nonneg ha]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl.le).trans (hk t)

/-! ## Differentiating only along the trajectories -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma stationary {f v : ℝ × E → E} {p q : E ≃ₜ E}
    (hd : ∀ t x, HasDerivAt (fun s => f (s,x)) (v (t,x)) t)
    (hl : ∀ t ≤ -1, ∀ x, f (t,x) = x)
    (hr : ∀ t ≥ 1, ∀ x, f (t,p x) = q x)
    (t : ℝ) (x : E) (ht : 1 < |t|) : v (t,x) = 0 := by
  apply (hd t x).unique
  rcases lt_abs.mp ht with h | h
  · obtain ⟨y,rfl⟩ := p.surjective x
    exact (hasDerivAt_const t (q y)).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun s hs => hr s hs.le y)
  · have hh : t < -1 := by linarith
    exact (hasDerivAt_const t x).congr_of_eventuallyEq
      ((gt_mem_nhds hh).mono fun s hs => hl s hs.le x)

def slowed (a : ℝ) (b : E → E) (f : ℝ × E → E) (z : ℝ × E) :=
  compress b (a * pulse z.1) (f z)

def velocity (a : ℝ) (b : E → E) (f v : ℝ × E → E) (z : ℝ × E) :=
  (1 - a * pulse z.1) • v z - (a * deriv pulse z.1) • b (f z)

lemma slowed_diff {b : E → E} {f v : ℝ × E → E}
    (hb : ∀ t x, b (f (t,x)) = b x + (f (t,x) - x))
    (hd : ∀ t x, HasDerivAt (fun s => f (s,x)) (v (t,x)) t)
    (a t : ℝ) (x : E) :
    HasDerivAt (fun s => slowed a b f (s,x)) (velocity a b f v (t,x)) t := by
  have db : HasDerivAt (fun s => b (f (s,x))) (v (t,x)) t := by
    simp only [hb]
    exact ((hd t x).sub_const x).const_add (b x)
  have hz := (hd t x).sub (((pulse_d t).const_mul a).smul db)
  unfold velocity
  simp only [sub_smul,one_smul,sub_sub]
  exact hz

lemma slowed_dist {b : E → E} {R : ℝ} (hb : ∀ x, ‖b x‖ ≤ R)
    {f : ℝ × E → E} (he : ∀ t x, b (f (t,x)) = b x + (f (t,x) - x))
    {a : ℝ} (ha : 0 ≤ a) (hl : a < 1) (t : ℝ) (x : E) :
    ‖slowed a b f (t,x) - x‖ ≤ 2 * R := by
  have hu := amp ha hl t
  have hz : slowed a b f (t,x) - x =
      (1 - a * pulse t) • b (f (t,x)) - b x := by
    simp only [slowed,compress,sub_smul,one_smul]
    rw [he]
    abel
  rw [hz, two_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ (hb _))
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2.le)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hu.1)).trans (hb _)

end

/-! ## A speed estimate independent of the original motion -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slowed_bound {M R K : ℝ} {b : E → E} {f v : ℝ × E → E}
    (hb : ∀ x, ‖b x‖ ≤ R) (hm : ∀ t x, ‖v (t,x)‖ ≤ M)
    (hv : ∀ t x, 1 < |t| → v (t,x) = 0)
    (hk : ∀ t, ‖deriv pulse t‖ ≤ K) {a : ℝ} (ha : 0 ≤ a) (hl : a < 1)
    (hs : (1-a)*M ≤ R) (t : ℝ) (x : E) :
    ‖velocity a b f v (t,x)‖ ≤ (1+K)*R := by
  have hk0 := (norm_nonneg _).trans (hk t)
  unfold velocity
  rw [add_mul,one_mul]
  apply (norm_sub_le ..).trans
  refine add_le_add ?_ ?_
  · rcases le_or_gt |t| 1 with h|h
    · simp only [pulse_on h, mul_one,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hl.le)]
      exact (mul_le_mul_of_nonneg_left (hm t x) (sub_nonneg.mpr hl.le)).trans hs
    · simp only [hv _ _ h, smul_zero, norm_zero]
      exact (norm_nonneg _).trans (hb x)
  · rw [norm_smul]
    exact mul_le_mul (change_rate ha hl hk t) (hb _) (norm_nonneg _) hk0

def controlled (U : Set E) (R K : ℝ) (p q : E ≃ₜ E) (f v : ℝ × E → E) : Prop :=
  Continuous f ∧ Continuous v ∧ (∀ t, Bijective (fun x => f (t,x))) ∧
  (∀ t x, HasDerivAt (fun s => f (s,x)) (v (t,x)) t) ∧
  (∀ t x, ‖f (t,x) - x‖ ≤ 2 * R) ∧ (∀ t x, ‖v (t,x)‖ ≤ (1+K)*R) ∧
  (∀ t ≤ -2, ∀ x, f (t,x) = x) ∧ (∀ t ≥ 2, ∀ x, f (t,p x) = q x) ∧
  ∀ x ∉ U, ∀ t, f (t,x) = x

lemma slow_layer [CompleteSpace E] {R K : ℝ} {p q : E ≃ₜ E} {U : Set E}
    (hr : 0 < R) (hk : ∀ t, ‖deriv pulse t‖ ≤ K) (h : layer U R p q) :
    ∃ f v, controlled U R K p q f v := by
  obtain ⟨b,f,v,M,hb,hR,away,hf,hv,hj,hd,hM,he,hx,hy⟩ := h
  obtain ⟨a,ha,hl,hs⟩ := depth ((norm_nonneg _).trans (hM 0 0)) hr
  have ca : Continuous (fun z : ℝ × E => a * pulse z.1) :=
    continuous_const.mul (pulse.continuous.comp continuous_fst)
  have cd : Continuous (fun z : ℝ × E => a * deriv pulse z.1) :=
    continuous_const.mul (pulse_cont.comp continuous_fst)
  have cb := hb.continuous.comp hf
  refine ⟨slowed a b f,velocity a b f v,
    hf.sub (ca.smul cb), ((continuous_const.sub ca).smul hv).sub (cd.smul cb),
    fun t => (compress_bijective hb (amp ha hl t).1 (amp ha hl t).2).comp (hj t),
    slowed_diff he hd a, slowed_dist hR he ha hl,
    slowed_bound hR hM (stationary hd hx hy) hk ha hl hs, ?_, ?_, ?_⟩
  · intro t ht x
    have hu : 2 ≤ |t| := (show 2 ≤ -t by linarith).trans (neg_le_abs t)
    simp [slowed,compress,pulse_off hu,hx t (by linarith)]
  · intro t ht x
    have hu : 2 ≤ |t| := ht.trans (le_abs_self _)
    simp [slowed,compress,pulse_off hu,hy t (by linarith)]
  · intro x hx t
    simp [slowed,compress,(away x hx).2,(away x hx).1]

end

/-! ## Dyadic time intervals accumulating at one -/

def tick (n : ℕ) : ℝ := 1 - ((2 : ℝ)^n)⁻¹

def clock (n : ℕ) (t : ℝ) : ℝ := (8 * 2^n) * (t - tick n) - 2

lemma tick_zero : tick 0 = 0 := by simp [tick]

lemma tick_lt (n : ℕ) : tick n < 1 := sub_lt_self _ (by positivity)

lemma tick_mono : Monotone tick := by
  apply monotone_nat_of_le_succ
  intro n
  unfold tick
  apply sub_le_sub_left
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [pow_succ]
  have h : 0 < (2:ℝ)^n := by positivity
  linarith

lemma tick_limit : Tendsto tick atTop (𝓝 1) := by
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  simpa only [sub_zero,comp_def] using! (tendsto_const_nhds (x := (1:ℝ))).sub h

lemma active_tick {t : ℝ} (lo : 0 ≤ t) (hi : t < 1) : ∃ n, tick n ≤ t ∧ t ≤ tick (n+1) := by
  have h : ∃ n, t < tick n := (tick_limit.eventually_const_lt hi).exists
  have hn : Nat.find h ≠ 0 := by
    intro e
    have := Nat.find_spec h
    rw [e,tick_zero] at this
    exact lo.not_gt this
  refine ⟨Nat.find h - 1, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
  exact (Nat.find_spec h).le

lemma clock_d (n : ℕ) (t : ℝ) : HasDerivAt (clock n) (8 * (2 : ℝ)^n) t := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' t).sub_const (tick n)).const_mul (8*2^n)).sub_const 2)

lemma clock_early {n : ℕ} {t : ℝ} (h : t ≤ tick n) : clock n t ≤ -2 := by
  unfold clock
  have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8*(2:ℝ)^n) (sub_nonpos.mpr h)
  linarith

lemma clock_late {n : ℕ} {t : ℝ} (h : tick (n+1) ≤ t) : 2 ≤ clock n t := by
  have he : clock n (tick (n+1)) = 2 := by
    simp only [clock,tick,pow_succ]
    field_simp
    ring
  rw [← he]
  unfold clock
  gcongr

/-! ## The series of successive displacements and velocities -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {U : Set E} {r : ℕ → ℝ} {K : ℝ} {P : ℕ → E ≃ₜ E}
  {f v : ℕ → ℝ × E → E}

def input (P : ℕ → E ≃ₜ E) (n : ℕ) (z : ℝ × E) := (clock n z.1,P n z.2)

def increment (P : ℕ → E ≃ₜ E) (f : ℕ → ℝ × E → E) (n : ℕ) (z : ℝ × E) :=
  f n (input P n z) - P n z.2

def rate (P : ℕ → E ≃ₜ E) (v : ℕ → ℝ × E → E) (n : ℕ) (z : ℝ × E) :=
  (8 * (2:ℝ)^n) • v n (input P n z)

def pathSum (P : ℕ → E ≃ₜ E) (f : ℕ → ℝ × E → E) (z : ℝ × E) :=
  z.2 + ∑' n, increment P f n z

def pathRate (P : ℕ → E ≃ₜ E) (v : ℕ → ℝ × E → E) (z : ℝ × E) :=
  ∑' n, rate P v n z

def control (U : Set E) (r : ℕ → ℝ) (K : ℝ) (P : ℕ → E ≃ₜ E)
    (f v : ℕ → ℝ × E → E) : Prop :=
  ∀ n, controlled U (r n) K (P n) (P (n+1)) (f n) (v n)

omit [NormedSpace ℝ E] in
lemma input_cont (P : ℕ → E ≃ₜ E) (n : ℕ) : Continuous (input P n) :=
  ((show Continuous (clock n) from continuous_iff_continuousAt.mpr
    fun t => (clock_d n t).continuousAt).comp continuous_fst).prodMk
      ((P n).continuous.comp continuous_snd)

lemma increment_bound (hc : control U r K P f v) (n : ℕ) (z : ℝ × E) :
    ‖increment P f n z‖ ≤ 2 * r n :=
  (hc n).2.2.2.2.1 _ _

lemma rate_bound (hc : control U r K P f v) (n : ℕ) (z : ℝ × E) :
    ‖rate P v n z‖ ≤ (8 * (1+K)) * (2^n * r n) := by
  rw [rate,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h : ‖v n (input P n z)‖ ≤ (1+K) * r n := (hc n).2.2.2.2.2.1 _ _
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*(2:ℝ)^n)).trans (by ring_nf; exact le_rfl)

lemma increment_d (hc : control U r K P f v) (n : ℕ) (x : E) (t : ℝ) :
    HasDerivAt (fun s => increment P f n (s,x)) (rate P v n (t,x)) t := by
  have hd := (hc n).2.2.2.1 (clock n t) (P n x)
  exact (hd.scomp t (clock_d n t)).sub_const (P n x)

end

/-! ## Uniform convergence and differentiation through the endpoint -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {U : Set E} {r : ℕ → ℝ} {K : ℝ} {P : ℕ → E ≃ₜ E}
  {f v : ℕ → ℝ × E → E}

lemma uniform_bounds (hr : ∀ n, 0 < r n)
    (hs : Summable (fun n => (2:ℝ)^n * r n)) :
    Summable (fun n => 2 * r n) := by
  have sr : Summable r := Summable.of_nonneg_of_le (fun n => (hr n).le)
    (fun n => le_mul_of_one_le_left (hr n).le (one_le_pow₀ (by norm_num))) hs
  exact sr.mul_left 2

lemma regular_sum [CompleteSpace E] (hc : control U r K P f v)
    (hr : ∀ n, 0 < r n) (hs : Summable (fun n => (2:ℝ)^n * r n)) :
    Continuous (pathSum P f) ∧ Continuous (pathRate P v) ∧
    (∀ t x, HasDerivAt (fun s => pathSum P f (s,x)) (pathRate P v (t,x)) t) ∧
    ∃ C : ℝ, ∀ z, ‖pathSum P f z - z.2‖ ≤ C := by
  have h1 := uniform_bounds hr hs
  have h2 := hs.mul_left (8*(1+K))
  have incc (n : ℕ) : Continuous (increment P f n) :=
    ((hc n).1.comp (input_cont P n)).sub ((P n).continuous.comp continuous_snd)
  have ratec (n : ℕ) : Continuous (rate P v n) :=
    continuous_const.smul ((hc n).2.1.comp (input_cont P n))
  have bound (z : ℝ × E) : Summable (fun n => increment P f n z) :=
    h1.of_norm_bounded fun n => increment_bound hc n z
  refine ⟨continuous_snd.add (continuous_tsum incc h1 (increment_bound hc)),
    continuous_tsum ratec h2 (rate_bound hc), ?_, ?_⟩
  · intro t x
    have d := hasDerivAt_tsum (g := fun n s => increment P f n (s,x))
      (g' := fun n s => rate P v n (s,x)) (y₀ := 0) h2
      (fun n => increment_d hc n x) (fun n s => rate_bound hc n (s,x)) (bound (0,x)) t
    exact d.const_add x
  · refine ⟨∑' n, 2 * r n, ?_⟩
    intro z
    rw [pathSum,add_sub_cancel_left]
    have hn : Summable fun n => ‖increment P f n z‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => increment_bound hc n z) h1
    exact (norm_tsum_le_tsum_norm hn).trans
      (hn.tsum_le_tsum (fun n => increment_bound hc n z) h1)

end

/-! ## Identification of the active motion and of the return map -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {U : Set E} {r : ℕ → ℝ} {K : ℝ} {P : ℕ → E ≃ₜ E}
  {f v : ℕ → ℝ × E → E}

lemma dormant (hc : control U r K P f v) {n : ℕ} {t : ℝ} (ht : t ≤ tick n) (x : E) :
    increment P f n (t,x) = 0 :=
  sub_eq_zero.mpr ((hc n).2.2.2.2.2.2.1 _ (clock_early ht) _)

lemma finished (hc : control U r K P f v) {n : ℕ} {t : ℝ} (ht : tick (n+1) ≤ t) (x : E) :
    increment P f n (t,x) = P (n+1) x - P n x := by
  have h := (hc n).2.2.2.2.2.2.2.1 _ (clock_late ht) x
  exact congrArg (· - P n x) h

lemma partial_sum (hc : control U r K P f v) (hi : ∀ x, P 0 x = x)
    {n : ℕ} {t : ℝ} (ht : tick n ≤ t) (x : E) :
    ∑ i ∈ Finset.range n, increment P f i (t,x) = P n x - x := by
  calc
    _ = ∑ i ∈ Finset.range n, (P (i+1) x - P i x) := by
      refine Finset.sum_congr rfl ?_
      intro i h
      exact finished hc ((tick_mono (Finset.mem_range.mp h)).trans ht) x
    _ = _ := by simpa only [hi] using Finset.sum_range_sub (fun j => P j x) n

lemma before (hc : control U r K P f v) {t : ℝ} (ht : t ≤ 0) (x : E) :
    pathSum P f (t,x) = x := by
  have hz (n : ℕ) : increment P f n (t,x) = 0 :=
    dormant hc (ht.trans (tick_zero ▸ tick_mono (Nat.zero_le n))) x
  simp only [pathSum,hz,tsum_zero,add_zero]

lemma inside_window (hc : control U r K P f v) (hi : ∀ x, P 0 x = x)
    {n : ℕ} {t : ℝ} (hl : tick n ≤ t) (hr : t ≤ tick (n+1)) (x : E) :
    pathSum P f (t,x) = f n (clock n t,P n x) := by
  have h0 (i : ℕ) (h : i ∉ Finset.range (n+1)) : increment P f i (t,x) = 0 :=
    dormant hc (hr.trans (tick_mono (not_lt.mp (mt Finset.mem_range.mpr h)))) x
  rw [pathSum,tsum_eq_sum h0,Finset.sum_range_succ,partial_sum hc hi hl]
  change x + (P n x - x + (f n (clock n t,P n x) - P n x)) = _
  abel

lemma after [CompleteSpace E] (hc : control U r K P f v) (hi : ∀ x, P 0 x = x)
    (hr : ∀ n, 0 < r n) (hs : Summable (fun n => (2:ℝ)^n * r n))
    {h : E ≃ₜ E} (ht : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (h x)))
    {t : ℝ} (hl : 1 ≤ t) (x : E) : pathSum P f (t,x) = h x := by
  have inc : Summable (fun n => increment P f n (t,x)) :=
    (uniform_bounds hr hs).of_norm_bounded (fun n => increment_bound hc n (t,x))
  have hs' := inc.hasSum.tendsto_sum_nat
  have hh : Tendsto (fun n => ∑ i ∈ Finset.range n, increment P f i (t,x)) atTop
      (𝓝 (h x - x)) :=
    ((ht x).sub tendsto_const_nhds).congr' (Eventually.of_forall fun n =>
      (partial_sum hc hi ((tick_lt n).le.trans hl) x).symm)
  rw [pathSum,tendsto_nhds_unique hs' hh]
  exact add_sub_cancel _ _

end

/-! ## Support, bijective slices and joint continuity of the inverse -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {U : Set E} {r : ℕ → ℝ} {K : ℝ} {P : ℕ → E ≃ₜ E}
  {f v : ℕ → ℝ × E → E}

lemma spatial_support (hc : control U r K P f v) (hi : ∀ x, P 0 x = x)
    {x : E} (hx : x ∉ U) (t : ℝ) : pathSum P f (t,x) = x := by
  have still (n : ℕ) : P n x = x := by
    induction n with
    | zero => exact hi _
    | succ n ih =>
      have h := (hc n).2.2.2.2.2.2.2
      exact (h.1 2 le_rfl x).symm.trans (by rw [ih]; exact h.2 _ hx _)
  have zero (n : ℕ) : increment P f n (t,x) = 0 := by
    simp only [increment,input,still,(hc n).2.2.2.2.2.2.2.2 x hx,sub_self]
  simp only [pathSum,zero,tsum_zero,add_zero]

lemma slice_bij [CompleteSpace E] (hc : control U r K P f v) (hi : ∀ x, P 0 x = x)
    (hr : ∀ n, 0 < r n) (hs : Summable (fun n => (2:ℝ)^n * r n))
    {h : E ≃ₜ E} (ht : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (h x))) (t : ℝ) :
    Bijective (fun x => pathSum P f (t,x)) := by
  rcases le_or_gt t 0 with t0|t0
  · simp only [before hc t0]
    exact bijective_id
  rcases le_or_gt 1 t with t1|t1
  · simp only [after hc hi hr hs ht t1]
    exact h.bijective
  obtain ⟨n,ha,hb⟩ := active_tick t0.le t1
  simp only [inside_window hc hi ha hb]
  exact ((hc n).2.2.1 (clock n t)).comp (P n).bijective

omit [NormedSpace ℝ E] in
lemma trivialization [ProperSpace E] {A : ℝ × E → E}
    (ca : Continuous A) (bi : ∀ t, Bijective fun x => A (t,x))
    {C : ℝ} (bound : ∀ z, ‖A z - z.2‖ ≤ C) :
    ∃ R : (ℝ × E) ≃ₜ (ℝ × E), ∀ t x, R (t,x) = (t,A (t,x)) := by
  let G : ℝ × E → ℝ × E := fun z => (z.1, A z)
  have cg : Continuous G := continuous_fst.prodMk ca
  have bg : Bijective G := by
    constructor
    · rintro ⟨t,x⟩ ⟨s,y⟩ h
      obtain rfl : t = s := congrArg Prod.fst h
      exact Prod.ext rfl ((bi t).1 (congrArg Prod.snd h))
    · rintro ⟨t,x⟩
      obtain ⟨y,hy⟩ := (bi t).2 x
      exact ⟨(t,y),Prod.ext rfl hy⟩
  have gp : IsProperMap G := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨cg, ?_⟩
    intro s hs
    obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0 : ℝ × E)).mp hs.isBounded
    refine isCompact_iff_isClosed_bounded.mpr ⟨hs.isClosed.preimage cg,
      (isBounded_iff_subset_closedBall 0).mpr ⟨C+R,?_⟩⟩
    intro z hz
    have dd : dist z (G z) ≤ C := by
      rw [dist_comm,Prod.dist_eq]
      change max (dist z.1 z.1) (dist (A z) z.2) ≤ C
      rw [dist_self,dist_eq_norm]
      exact max_le ((norm_nonneg _).trans (bound z)) (bound z)
    exact mem_closedBall.mpr ((dist_triangle z (G z) 0).trans
      (add_le_add dd (mem_closedBall.mp (hR hz))))
  exact ⟨(Equiv.ofBijective G bg).toHomeomorphOfContinuousClosed cg gp.isClosedMap, fun _ _ => rfl⟩

end

/-! ## A continuous velocity in the physical coordinates -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma stopped {A : ℝ → E} {v : E} {t : ℝ} (hd : HasDerivAt A v t)
    {D : Set ℝ} (hu : UniqueDiffWithinAt ℝ D t) (ht : t ∈ D)
    {x : E} (he : ∀ s ∈ D, A s = x) : v = 0 :=
  hu.eq_deriv D hd.hasDerivWithinAt
    ((hasDerivAt_const t x).hasDerivWithinAt.congr_of_mem he ht)

lemma field_of_strip {A D : ℝ × E → E} {h : E ≃ₜ E} {U : Set E}
    (R : (ℝ × E) ≃ₜ (ℝ × E)) (he : ∀ t x, R (t,x) = (t,A (t,x)))
    (cd : Continuous D) (hd : ∀ t x, HasDerivAt (fun s => A (s,x)) (D (t,x)) t)
    (hl : ∀ t ≤ 0, ∀ x, A (t,x) = x) (hr : ∀ t ≥ 1, ∀ x, A (t,x) = h x)
    (hs : ∀ x ∉ U, ∀ t, A (t,x) = x) :
    realized U h := by
  let V := D ∘ R.symm
  have on_path (t : ℝ) (x : E) : V (R (t,x)) = D (t,x) := by simp [V]
  refine ⟨R,V,cd.comp R.symm.continuous, fun t x => congrArg Prod.fst (he t x),
    ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have e : R (t,x) = (t,x) := by rw [he,hl t ht]
    refine ⟨e,?_⟩
    have d : D (t,x) = 0 := stopped (hd t x) (uniqueDiffWithinAt_Iic t) (mem_Iic.mpr le_rfl)
      (fun s hs => hl s (le_trans (mem_Iic.mp hs) ht) x)
    exact (congrArg V e.symm).trans ((on_path t x).trans d)
  · intro t ht x
    refine ⟨by rw [he,hr t ht],?_⟩
    obtain ⟨y,rfl⟩ := h.surjective x
    have e : R (t,y) = (t,h y) := by rw [he,hr t ht]
    have d : D (t,y) = 0 := stopped (hd t y) (uniqueDiffWithinAt_Ici t) (mem_Ici.mpr le_rfl)
      (fun s hs => hr s (ht.trans (mem_Ici.mp hs)) y)
    exact (congrArg V e.symm).trans ((on_path t y).trans d)
  · intro x hx t
    have e : R (t,x) = (t,x) := by rw [he,hs x hx]
    have d := stopped (hd t x) (uniqueDiffWithinAt_Ici t) (mem_Ici.mpr le_rfl)
      (fun s _ => hs x hx s)
    exact ⟨e,(congrArg V e.symm).trans ((on_path t x).trans d)⟩
  · intro t x
    rw [on_path]
    simp only [he]
    exact (hasDerivAt_id' t).prodMk (hd t x)

lemma realization [ProperSpace E] (U : Set E) (h : E ≃ₜ E) (hh : diskProduct U h) :
    realized U h := by
  obtain ⟨P,r,hr,hs,hi,ht,hc⟩ := hh
  obtain ⟨K,_,hk⟩ := pulse_bound
  choose f v hv using fun n => slow_layer (hr n) hk (hc n)
  have cc : control U r K P f v := hv
  obtain ⟨ca,cd,hd,C,hC⟩ := regular_sum cc hr hs
  obtain ⟨R,he⟩ := trivialization ca (slice_bij cc hi hr hs ht) hC
  exact field_of_strip R he cd hd (fun _ hl => before cc hl)
    (fun _ hl => after cc hi hr hs ht hl) (fun _ hx => spatial_support cc hi hx)

end

end

end OMA.S_mo_41610

open OMA.S_mo_41610

theorem OMA.solution : type_of% @OMA.S_mo_41610.main := by
  intro E _ _ _ U h
  exact realization U h
