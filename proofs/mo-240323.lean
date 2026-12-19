import OMAStatements.S_mo_240323

/-!
# A point deletion on a Hilbert sphere by local rotations

Source https://mathoverflow.net/questions/240323 by Xiaoyang Chen.

The abstract sphere result is classical (C. Bessaga, *Every infinite-
dimensional Hilbert space is diffeomorphic with its unit sphere*, cited
in the discussion). See also D. Azagra, *Diffeomorphisms between spheres
and hyperplanes in infinite-dimensional Banach spaces*. We construct a
direct point deletion on the sphere. Its inverse is explicit too, with
only finitely many rotations needed locally. In particular neither
direction of this construction needs an implicit scalar root.
-/

namespace MovingPole
open OMA.S_mo_240323 Filter Submodule
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

omit [CompleteSpace E] in
theorem rot_coord {u v : E} (hu : ⟪u,u⟫ = 2) (hv : ⟪v,v⟫ = 2) (h : ⟪u,v⟫ = 0)
    (t : ℝ) (x : E) :
    ⟪u,rotate u v t x⟫ = Real.cos t * ⟪u,x⟫ - Real.sin t * ⟪v,x⟫ ∧
    ⟪v,rotate u v t x⟫ = Real.sin t * ⟪u,x⟫ + Real.cos t * ⟪v,x⟫ := by
  have he : ⟪v,u⟫ = 0 := (real_inner_comm _ _).trans h
  simp only [rotate,inner_add_right,real_inner_smul_right,hu,hv,h,he]
  constructor <;> ring

omit [CompleteSpace E] in
theorem rot_inverse {u v : E} (hu : ⟪u,u⟫ = 2) (hv : ⟪v,v⟫ = 2) (h : ⟪u,v⟫ = 0)
    (t : ℝ) (x : E) : rotate u v (-t) (rotate u v t x) = x := by
  obtain ⟨h₁,h₂⟩ := rot_coord hu hv h t x
  set y := rotate u v t x
  unfold rotate
  simp only [h₁,h₂,Real.sin_neg,Real.cos_neg]
  have hp : ((Real.cos t - 1)*(Real.cos t*⟪u,x⟫ - Real.sin t*⟪v,x⟫) -
      -Real.sin t*(Real.sin t*⟪u,x⟫ + Real.cos t*⟪v,x⟫))/2 =
      -(((Real.cos t - 1)*⟪u,x⟫ - Real.sin t*⟪v,x⟫)/2) := by
    linear_combination (⟪u,x⟫/2) * Real.sin_sq_add_cos_sq t
  have hq : (-Real.sin t*(Real.cos t*⟪u,x⟫ - Real.sin t*⟪v,x⟫) +
      (Real.cos t - 1)*(Real.sin t*⟪u,x⟫ + Real.cos t*⟪v,x⟫))/2 =
      -((Real.sin t*⟪u,x⟫ + (Real.cos t - 1)*⟪v,x⟫)/2) := by
    linear_combination (⟪v,x⟫/2) * Real.sin_sq_add_cos_sq t
  rw [hp,hq]
  unfold y rotate
  dsimp only
  module

omit [CompleteSpace E] in
theorem rot_norm {u v : E} (hu : ⟪u,u⟫ = 2) (hv : ⟪v,v⟫ = 2) (h : ⟪u,v⟫ = 0)
    (t : ℝ) (x : E) : ‖rotate u v t x‖ = ‖x‖ := by
  suffices hm : ⟪rotate u v t x,rotate u v t x⟫ = ⟪x,x⟫ by
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm
  have he : ⟪v,u⟫ = 0 := (real_inner_comm _ _).trans h
  simp only [rotate,inner_add_right,real_inner_smul_right,inner_add_left,real_inner_smul_left,
    hu,hv,h,he,real_inner_comm u x,real_inner_comm v x]
  linear_combination ((⟪u,x⟫ ^ 2 + ⟪v,x⟫ ^ 2)/2) * Real.sin_sq_add_cos_sq t

omit [CompleteSpace E] in
theorem rot_fixed {u v w : E} (hu : ⟪w,u⟫ = 0) (hv : ⟪w,v⟫ = 0)
    (t : ℝ) (x : E) : ⟪w,rotate u v t x⟫ = ⟪w,x⟫ := by
  simp only [rotate,inner_add_right,real_inner_smul_right,hu,hv,mul_zero,add_zero]

omit [CompleteSpace E] in
theorem rot_zero (u v x : E) : rotate u v 0 x = x := by simp [rotate]

omit [CompleteSpace E] in
theorem rot_pi (u v x : E) : rotate u v Real.pi x = x - ⟪u,x⟫ • u - ⟪v,x⟫ • v := by
  simp only [rotate,Real.sin_pi,Real.cos_pi]
  module

end

/-! ## Orthogonal projections onto the fixed subspaces -/

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

abbrev P (e : ℕ → E) (k : ℕ) := (frozen e k).starProjection

omit [CompleteSpace E] in
theorem frozen_mem {x : E} {k : ℕ} :
    x ∈ frozen e k ↔ ∀ i ≥ k, ⟪e i,x⟫ = 0 := by
  rw [frozen,mem_orthogonal]
  refine ⟨fun h i hi => h _ (subset_span ⟨i,hi,rfl⟩),?_⟩
  intro h y hy
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,hi,rfl⟩ := hu
    exact h i hi
  | zero => simp
  | add _ _ _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
  | smul _ _ _ hu => rw [real_inner_smul_left,hu,mul_zero]

omit [CompleteSpace E] in
theorem frozen_mono (e : ℕ → E) : Monotone (frozen e) := by
  intro i j hij x hx
  exact frozen_mem.mpr fun k hk => frozen_mem.mp hx k (hij.trans hk)

theorem proj_zero {x : E} {k : ℕ} : P e k x = 0 ↔ x ∈ (frozen e k)ᗮ := by
  rw [← ker_starProjection]
  rfl

theorem proj_axis {k i : ℕ} (h : k ≤ i) : P e k (e i) = 0 :=
  proj_zero.mpr <| (span ℝ (e '' Set.Ici k)).le_orthogonal_orthogonal
    (subset_span ⟨i,h,rfl⟩)

theorem proj_mono (e : ℕ → E) (x : E) {i j : ℕ} (h : i ≤ j) : ‖P e i x‖ ≤ ‖P e j x‖ := by
  have hp : P e i (P e j x) = P e i x :=
    congrArg Subtype.val (orthogonalProjectionOnto_starProjection_of_le (frozen_mono e h) x)
  rw [← hp]
  exact ((P e i).le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_right (starProjection_norm_le _) (norm_nonneg _)).trans (one_mul _).le

variable (h : Orthonormal ℝ e)
include h

omit [CompleteSpace E] in
theorem axis_frozen {i j : ℕ} (hij : i < j) : e i ∈ frozen e j :=
  frozen_mem.mpr fun _ hk => h.inner_eq_zero (ne_of_gt (hij.trans_le hk))

theorem exhaustive : (⨆ k, frozen e k).topologicalClosure = ⊤ := by
  have he : (⨆ k, frozen e k)ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : x ∈ frozen e 0 := by
      apply frozen_mem.mpr
      intro i _
      exact inner_right_of_mem_orthogonal
        ((le_iSup (frozen e) (i+1)) (axis_frozen h i.lt_succ_self)) hx
    have hz := inner_right_of_mem_orthogonal ((le_iSup (frozen e) 0) hx') hx
    change x = 0
    simpa [real_inner_self_eq_norm_sq] using hz
  rw [← orthogonal_orthogonal_eq_closure,he]
  simp

theorem proj_limit (x : E) : Tendsto (fun n => P e n x) atTop (𝓝 x) :=
  starProjection_tendsto_self _ (frozen_mono e) x (exhaustive h).ge

omit [CompleteSpace E] in
theorem self (i : ℕ) : ⟪e i,e i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,h.norm_eq_one,one_pow]

omit [CompleteSpace E] in
theorem step_orthogonal {k : ℕ} {x : E} (hx : x ∈ (frozen e k)ᗮ) :
    x - ⟪e k,x⟫ • e k ∈ (frozen e (k+1))ᗮ := by
  rw [mem_orthogonal]
  intro w hw
  have hm : w - ⟪e k,w⟫ • e k ∈ frozen e k := by
    apply frozen_mem.mpr
    intro j hj
    rw [inner_sub_right,real_inner_smul_right]
    rcases hj.eq_or_lt with rfl|hlt
    · rw [self h,mul_one,sub_self]
    · rw [frozen_mem.mp hw j hlt,h.inner_eq_zero hlt.ne',mul_zero,sub_zero]
  have hh := inner_right_of_mem_orthogonal hm hx
  rw [inner_sub_left,real_inner_smul_left] at hh
  rw [inner_sub_right,real_inner_smul_right,real_inner_comm (e k) w,mul_comm]
  exact hh

end

/-! ## Invariants and inverse products -/

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

def u (e : ℕ → E) (n : ℕ) := e (2*n) - e (2*n+2)
def v (e : ℕ → E) (n : ℕ) := Real.sqrt 2 • e (2*n+1)
def w (e : ℕ → E) (n : ℕ) := e (2*n) + e (2*n+2)

theorem proj_move (e : ℕ → E) {k n : ℕ} (hk : k ≤ 2*n) (s : ℝ) (x : E) :
    P e k (move e n s x) = P e k x := by
  simp only [move,rotate,map_add,map_sub,map_smul,
    proj_axis hk,proj_axis (show k ≤ 2*n+1 by omega),proj_axis (show k ≤ 2*n+2 by omega),
    sub_zero,smul_zero,add_zero]

variable (h : Orthonormal ℝ e)
include h

omit [CompleteSpace E] in
theorem axes (n : ℕ) :
    ⟪u e n,u e n⟫ = 2 ∧ ⟪v e n,v e n⟫ = 2 ∧ ⟪u e n,v e n⟫ = 0 ∧
      ⟪w e n,u e n⟫ = 0 ∧ ⟪w e n,v e n⟫ = 0 := by
  have h₁ := h.inner_eq_zero (show 2*n ≠ 2*n+1 by omega)
  have h₂ := h.inner_eq_zero (show 2*n ≠ 2*n+2 by omega)
  have h₃ := h.inner_eq_zero (show 2*n+2 ≠ 2*n+1 by omega)
  have h₄ := h.inner_eq_zero (show 2*n+2 ≠ 2*n by omega)
  simp only [u,v,w,inner_sub_left,inner_sub_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,h₁,h₂,h₃,h₄,self h]
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem angle_fixed (n : ℕ) (s : ℝ) (x : E) :
    angle e n (move e n s x) = angle e n x := by
  obtain ⟨_,_,_,h₁,h₂⟩ := axes h n
  have hm : ⟪e (2*n)+e (2*n+2), move e n s x⟫ = ⟪e (2*n)+e (2*n+2),x⟫ :=
    rot_fixed h₁ h₂ _ _
  unfold angle
  rw [hm,proj_move e le_rfl]

theorem move_inv (n : ℕ) (s : ℝ) (x : E) :
    move e n (-s) (move e n s x) = x := by
  obtain ⟨hu,hv,h₁,_,_⟩ := axes h n
  change rotate (u e n) (v e n) (-s * angle e n (move e n s x)) (move e n s x) = _
  rw [angle_fixed h,neg_mul]
  exact rot_inverse hu hv h₁ _ _

theorem move_norm (n : ℕ) (s : ℝ) (x : E) : ‖move e n s x‖ = ‖x‖ := by
  obtain ⟨hu,hv,h₁,_,_⟩ := axes h n
  exact rot_norm hu hv h₁ _ _

theorem move_coord (n : ℕ) {x : E} (ha : angle e n x = Real.pi) :
    ⟪e (2*n+2),move e n 1 x⟫ = ⟪e (2*n),x⟫ := by
  rw [move,ha,one_mul,rot_pi]
  simp only [inner_sub_right,real_inner_smul_right,inner_sub_left,
    h.inner_eq_zero (show 2*n+2 ≠ 2*n by omega),
    h.inner_eq_zero (show 2*n+2 ≠ 2*n+1 by omega),self h]
  ring

theorem run_norm (n : ℕ) (x : E) : ‖run e n x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,Function.comp_apply,move_norm h,ih]

theorem undo_run (n : ℕ) (x : E) : undo e n (run e n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [undo,run,Function.comp_apply,Function.comp_apply,move_inv h,ih]

theorem run_undo (n : ℕ) (x : E) : run e n (undo e n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [undo,run,Function.comp_apply,Function.comp_apply,ih]
    simpa only [neg_neg] using move_inv h n (-1) x

theorem move_pole (n : ℕ) : move e n 1 (e (2*n)) = e (2*n+2) := by
  have h₁ := h.inner_eq_zero (show 2*n+2 ≠ 2*n by omega)
  have h₂ := h.inner_eq_zero (show 2*n+1 ≠ 2*n by omega)
  have hm : angle e n (e (2*n)) = Real.pi := by
    rw [angle,inner_add_left,self h,h₁,proj_axis le_rfl]
    simp only [norm_zero]
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num),mul_one,mul_one]
  rw [move,hm,one_mul,rot_pi,inner_sub_left,self h,h₁,real_inner_smul_left,h₂]
  simp

theorem run_pole (n : ℕ) : run e n (e 0) = e (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,Function.comp_apply,ih,move_pole h,Nat.mul_succ]

end

/-! ## Smoothness from an open stopping condition -/

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

variable (e : ℕ → E)

theorem smooth_angle (n : ℕ) : ContDiff ℝ ∞ (angle e n) := by
  unfold angle
  apply ContDiff.mul
  · apply ContDiff.mul contDiff_const
    apply Real.smoothTransition.contDiff.comp
    exact (contDiff_const.mul (ContDiff.inner ℝ contDiff_const contDiff_id)).sub contDiff_const
  · apply Real.smoothTransition.contDiff.comp
    exact contDiff_const.sub (contDiff_const.mul (ContDiff.norm_sq ℝ (P e (2*n)).contDiff))

theorem smooth_move (n : ℕ) (s : ℝ) : ContDiff ℝ ∞ (move e n s) := by
  have ha := smooth_angle e n
  have hu : ContDiff ℝ ∞ (fun x => ⟪e (2*n) - e (2*n+2),x⟫) :=
    ContDiff.inner ℝ contDiff_const contDiff_id
  have hv : ContDiff ℝ ∞ (fun x => ⟪Real.sqrt 2 • e (2*n+1),x⟫) :=
    ContDiff.inner ℝ contDiff_const contDiff_id
  unfold move rotate
  dsimp only
  fun_prop

theorem smooth_run (n : ℕ) : ContDiff ℝ ∞ (run e n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact (smooth_move e n 1).comp ih

theorem smooth_undo (n : ℕ) : ContDiff ℝ ∞ (undo e n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact ih.comp (smooth_move e n (-1))

def safe (n : ℕ) (x : E) : Prop := 1 < (n+1:ℝ)*‖P e (2*n) x‖^2

theorem safe_open (n : ℕ) : IsOpen {x | safe e n x} :=
  isOpen_lt continuous_const (continuous_const.mul (((P e (2*n)).continuous.norm).pow 2))

variable {e}

theorem safe_mono {m n : ℕ} {x : E} (hs : safe e n x) (hn : n ≤ m) : safe e m x := by
  apply lt_of_lt_of_le hs
  gcongr
  exact proj_mono e x (by omega)

theorem safe_move {n : ℕ} {x : E} (hs : safe e n x) (s : ℝ) : move e n s x = x := by
  have ha : angle e n x = 0 := by
    rw [angle,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.le),mul_zero]
  rw [move,ha,mul_zero,rot_zero]

theorem stable_undo {n : ℕ} {x : E} (hs : safe e n x) {m : ℕ} (hm : n ≤ m) :
    undo e m x = undo e n x := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [undo,Function.comp_apply,safe_move (safe_mono hs hm),ih]

theorem stable_run {n : ℕ} {x : E} (hs : safe e n (run e n x)) {m : ℕ} (hm : n ≤ m) :
    run e m x = run e n x := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [run,Function.comp_apply,ih,safe_move (safe_mono hs hm)]

theorem delete_eq {n : ℕ} {x : E} (hs : safe e n x) : delete e x = undo e n x :=
  Tendsto.limUnder_eq (tendsto_const_nhds.congr' (eventually_atTop.2
    ⟨n,fun _ hm => (stable_undo hs hm).symm⟩))

theorem fill_eq {n : ℕ} {x : E} (hs : safe e n (run e n x)) : fill e x = run e n x :=
  Tendsto.limUnder_eq (tendsto_const_nhds.congr' (eventually_atTop.2
    ⟨n,fun _ hm => (stable_run hs hm).symm⟩))

theorem smooth_delete {n : ℕ} {x : E} (hs : safe e n x) : ContDiffAt ℝ ∞ (delete e) x := by
  apply (smooth_undo e n).contDiffAt.congr_of_eventuallyEq
  exact Eventually.mono ((safe_open e n).mem_nhds hs) fun _ h => delete_eq h

theorem smooth_fill {n : ℕ} {x : E} (hs : safe e n (run e n x)) : ContDiffAt ℝ ∞ (fill e) x := by
  apply (smooth_run e n).contDiffAt.congr_of_eventuallyEq
  exact Eventually.mono ((smooth_run e n).continuous.continuousAt ((safe_open e n).mem_nhds hs))
    fun _ h => fill_eq h

end

/-! ## The residual of a trajectory that never stops -/

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

theorem proj_run {i j : ℕ} (hij : i ≤ j) (x : E) :
    P e (2*i) (run e j x) = P e (2*i) (run e i x) := by
  induction j,hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => rw [run,Function.comp_apply,proj_move e (by omega),ih]

theorem large_index {a : ℝ} (ha : 0 < a) (i : ℕ) :
    ∃ n ≥ i, 1 < (n+1:ℝ) * a^2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/a^2)
  refine ⟨max i m,le_max_left _ _,?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < a^2)).mp
  exact hm.trans_le ((Nat.cast_le.mpr (le_max_right i m)).trans (le_add_of_nonneg_right zero_le_one))

theorem safe_of_projection {x : E} {i : ℕ} (hp : P e i x ≠ 0) :
    ∃ n, safe e n x := by
  obtain ⟨n,hn,ha⟩ := large_index (norm_pos_iff.mpr hp) i
  refine ⟨n,lt_of_lt_of_le ha ?_⟩
  gcongr
  exact proj_mono e x (by omega)

theorem safe_run_of_projection {x : E} {i : ℕ} (hp : P e (2*i) (run e i x) ≠ 0) :
    ∃ n, safe e n (run e n x) := by
  obtain ⟨n,hn,ha⟩ := large_index (norm_pos_iff.mpr hp) i
  rw [← proj_run hn] at ha
  refine ⟨n,lt_of_lt_of_le ha ?_⟩
  gcongr
  exact proj_mono e _ (by omega)

def a (e : ℕ → E) (x : E) (n : ℕ) := ⟪e (2*n),run e n x⟫
def rest (e : ℕ → E) (x : E) (n : ℕ) := run e n x - a e x n • e (2*n)

variable (h : Orthonormal ℝ e)
include h

theorem safe_exists {x : E} (hx : ‖x‖ = 1) : ∃ n, safe e n x := by
  by_contra he
  have hz : (fun i => P e i x) = fun _ => 0 :=
    funext fun _ => by_contra fun hn => he (safe_of_projection hn)
  have hp := proj_limit h x
  rw [hz] at hp
  have hm : x = 0 := tendsto_nhds_unique hp tendsto_const_nhds
  simp [hm] at hx

theorem displacement (n : ℕ) (x : E) : run e n x - x ∈ frozen e (2*n+1) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    let W := frozen e (2*(n+1)+1)
    have h₁ : e (2*n) ∈ W := axis_frozen h (by omega)
    have h₂ : e (2*n+1) ∈ W := axis_frozen h (by omega)
    have h₃ : e (2*n+2) ∈ W := axis_frozen h (by omega)
    have h₄ : run e n x - x ∈ W := frozen_mono e (by omega : 2*n+1 ≤ 2*(n+1)+1) ih
    rw [run,Function.comp_apply,move,rotate]
    rw [add_sub_right_comm,add_sub_right_comm]
    exact W.add_mem (W.add_mem h₄ (W.smul_mem _ (W.sub_mem h₁ h₃)))
      (W.smul_mem _ (W.smul_mem _ h₂))

variable {x : E} (hp : ∀ n, P e (2*n) (run e n x) = 0)
include hp

theorem rest_formula (n : ℕ) : rest e x n = x - P e (2*n+1) x := by
  have hr : rest e x n ∈ (frozen e (2*n+1))ᗮ :=
    step_orthogonal h (proj_zero.mp (hp n))
  have hs : rest e x n - x ∈ frozen e (2*n+1) := by
    rw [rest,sub_right_comm]
    exact sub_mem (displacement h n x) (Submodule.smul_mem _ _ (axis_frozen h (by omega)))
  have he : P e (2*n+1) x = x - rest e x n :=
    eq_starProjection_of_mem_orthogonal
      (by simpa using (frozen e (2*n+1)).neg_mem hs)
      (by rw [sub_sub_cancel]; exact hr)
  rw [he,sub_sub_cancel]

theorem rest_tends : Tendsto (fun n => ‖rest e x n‖) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k,fun j hj => by omega⟩
  have hm := (tendsto_const_nhds (x := x)).sub ((proj_limit h x).comp hi)
  rw [sub_self] at hm
  simp only [rest_formula h hp]
  simpa only [Function.comp_def,norm_zero] using hm.norm

end

/-! ## The only trajectory that never stops is the pole -/

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

variable (h : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1)
include h

theorem next_small (n : ℕ) :
    |⟪e (2*n+2),run e n x⟫| ≤ ‖rest e x n‖ := by
  have hi := abs_real_inner_le_norm (e (2*n+2)) (rest e x n)
  rw [h.norm_eq_one,one_mul] at hi
  have he : ⟪e (2*n+2),rest e x n⟫ = ⟪e (2*n+2),run e n x⟫ := by
    rw [rest,inner_sub_right,real_inner_smul_right,h.inner_eq_zero (by omega),mul_zero,sub_zero]
  rwa [he] at hi

include hx

theorem rest_sq (n : ℕ) : ‖rest e x n‖^2 = 1 - a e x n ^ 2 := by
  rw [rest,norm_sub_sq_real,run_norm h,hx,real_inner_smul_right,real_inner_comm (e _),
    norm_smul,h.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs]
  unfold a
  ring

variable (hp : ∀ n, P e (2*n) (run e n x) = 0)

include hp in
theorem eventually_full (n : ℕ) (hs : ‖rest e x n‖ < 1/10) :
    9/10 < a e x n ∧ angle e n (run e n x) = Real.pi := by
  have hi := rest_sq h hx n
  have hj := (abs_lt.mp ((next_small h n).trans_lt hs))
  have hn := norm_nonneg (rest e x n)
  have hc : 9/10 < a e x n := by
    by_contra! hc
    have hneg : a e x n < -(9/10) := by nlinarith
    have ha : angle e n (run e n x) = 0 := by
      unfold a at hneg
      rw [angle,inner_add_left,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero,zero_mul]
    have he : run e (n+1) x = run e n x := by
      rw [run,Function.comp_apply,move,ha,mul_zero,rot_zero]
    have hz := inner_right_of_mem_orthogonal
      (axis_frozen h (by omega : 2*n < 2*(n+1))) (proj_zero.mp (hp (n+1)))
    rw [he] at hz
    unfold a at hneg
    linarith
  refine ⟨hc,?_⟩
  unfold a at hc
  rw [angle,inner_add_left,Real.smoothTransition.one_of_one_le (by linarith),hp,
    norm_zero,Real.smoothTransition.one_of_one_le (by norm_num),mul_one,mul_one]

include hp in
theorem only_pole : x = e 0 := by
  have hlim := rest_tends h hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/10)))
  have he (m : ℕ) (hm : N ≤ m) : a e x m = a e x N := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hf := (eventually_full h hx hp m (hN m hm)).2
      unfold a at *
      rw [run,Function.comp_apply,Nat.mul_succ,move_coord h _ hf,ih]
  have hq : 1 - a e x N ^ 2 = 0 := by
    have hi : (fun m => ‖rest e x m‖^2) =ᶠ[atTop] fun _ => 1 - a e x N ^ 2 := by
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [rest_sq h hx,he m hm]
    simpa using (tendsto_nhds_unique tendsto_const_nhds ((hlim.pow 2).congr' hi) :
      1 - a e x N ^ 2 = 0^2)
  have ha : a e x N = 1 := by nlinarith [(eventually_full h hx hp N (hN N le_rfl)).1]
  have hz : rest e x N = 0 := by
    have hi := (rest_sq h hx N).trans hq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  rw [rest,ha,one_smul,sub_eq_zero] at hz
  exact (undo_run h N x).symm.trans ((congrArg (undo e N) (hz.trans (run_pole h N).symm)).trans
    (undo_run h N _))

theorem safe_run_exists (hne : x ≠ e 0) : ∃ n, safe e n (run e n x) := by
  by_contra he
  apply hne
  exact only_pole h hx fun _ => by_contra fun hz => he (safe_run_of_projection hz)

end

/-! ## Deleting the pole and passing to the hyperplane -/

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

variable (h : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1)
include h hx

theorem delete_result :
    ‖delete e x‖ = 1 ∧ delete e x ≠ e 0 ∧ fill e (delete e x) = x ∧
      ContDiffAt ℝ ∞ (delete e) x ∧ ∃ N, ∀ n ≥ N, undo e n x = delete e x := by
  obtain ⟨N,hs⟩ := safe_exists h hx
  have he : run e N (delete e x) = x := by rw [delete_eq hs,run_undo h]
  have hr : safe e N (run e N (delete e x)) := he.symm ▸ hs
  refine ⟨?_,?_,(fill_eq hr).trans he,smooth_delete hs,N,
    fun _ hn => (stable_undo hs hn).trans (delete_eq hs).symm⟩
  · rw [← run_norm h N,he,hx]
  · intro hn
    rw [hn,run_pole h] at he
    rw [← he,safe,proj_axis le_rfl] at hs
    norm_num at hs

theorem fill_result (hne : x ≠ e 0) :
    ‖fill e x‖ = 1 ∧ delete e (fill e x) = x ∧ ContDiffAt ℝ ∞ (fill e) x ∧
      ∃ N, ∀ n ≥ N, run e n x = fill e x := by
  obtain ⟨N,hs⟩ := safe_run_exists h hx hne
  refine ⟨?_,?_,smooth_fill hs,N,fun _ hn => (stable_run hs hn).trans (fill_eq hs).symm⟩
  · rw [fill_eq hs,run_norm h,hx]
  · rw [fill_eq hs,delete_eq hs,undo_run h]

theorem flat_result : lift e (flatten e x) = x ∧ ContDiffAt ℝ ∞ (flatten e) x := by
  obtain ⟨hn,he,hi,hs,_⟩ := delete_result h hx
  let y : Metric.sphere (0:E) 1 := ⟨delete e x,by simpa using hn⟩
  have ht := stereo_left_inv (h.norm_eq_one 0) (x := y) he
  constructor
  · exact (congrArg (fun z => fill e z.val) ht).trans hi
  · have ha : innerSL ℝ (e 0) (delete e x) ≠ 1 := by
      change ⟪e 0, delete e x⟫ ≠ 1
      intro ha
      have hd : ‖delete e x - e 0‖^2 = 0 := by
        rw [norm_sub_sq_real,hn,h.norm_eq_one,real_inner_comm (e 0),ha]
        norm_num
      exact he (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd)))
    have ho : IsOpen {z : E | innerSL ℝ (e 0) z ≠ 1} :=
      isOpen_ne_fun (innerSL ℝ (e 0)).continuous continuous_const
    exact (contDiffOn_stereoToFun.contDiffAt (ho.mem_nhds ha)).comp x hs

omit hx in
theorem lift_result (z : Plane e) :
    ‖lift e z‖ = 1 ∧ flatten e (lift e z) = z ∧ ContDiffAt ℝ ∞ (lift e) z := by
  have hn : ‖stereoInvFunAux (e 0) z‖ = 1 := by
    simpa using stereoInvFunAux_mem (h.norm_eq_one 0) z.prop
  have he : stereoInvFunAux (e 0) z ≠ e 0 :=
    fun hi => stereoInvFun_ne_north_pole (h.norm_eq_one 0) z (Subtype.ext hi)
  obtain ⟨hm,hi,hs,_⟩ := fill_result h hn he
  refine ⟨hm,?_,?_⟩
  · rw [flatten,lift,hi]
    exact stereo_right_inv (h.norm_eq_one 0) z
  · exact hs.comp z ((contDiff_stereoInvFunAux.comp (Plane e).subtypeL.contDiff).contDiffAt)

end

/-! ## Splitting and joining -/

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

variable (h : Orthonormal ℝ e) (A : Split e)
include h

theorem first {x : E} (hx : ‖x‖ = 1) :
    (∃ N, ∀ n ≥ N, undo e n x = delete e x) ∧
    (x ≠ e 0 → ∃ N, ∀ n ≥ N, run e n x = fill e x) ∧
    ‖(separate e A x).1‖ = 1 ∧ ‖(separate e A x).2‖ = 1 ∧
    combine e A (separate e A x) = x ∧ ContDiffAt ℝ ∞ (separate e A) x := by
  obtain ⟨hi,hf⟩ := flat_result h hx
  let z := A (flatten e x)
  obtain ⟨hu,h₁,h₂⟩ := lift_result h z.1
  obtain ⟨hv,h₃,h₄⟩ := lift_result h z.2
  refine ⟨(delete_result h hx).2.2.2.2,fun hne => (fill_result h hx hne).2.2.2,hu,hv,?_,?_⟩
  · change lift e (A.symm (flatten e (lift e z.1),flatten e (lift e z.2))) = x
    rw [h₁,h₃,Prod.mk.eta]
    exact (congrArg (lift e) (A.symm_apply_apply _)).trans hi
  · have ha := (A.contDiff (n := ∞)).contDiffAt.comp x hf
    exact (h₂.comp x ha.fst).prodMk (h₄.comp x ha.snd)

theorem second {y : E × E} (hx : ‖y.1‖ = 1) (hy : ‖y.2‖ = 1) :
    ‖combine e A y‖ = 1 ∧ separate e A (combine e A y) = y ∧
      ContDiffAt ℝ ∞ (combine e A) y := by
  obtain ⟨hi,hf⟩ := flat_result h hx
  obtain ⟨hj,hg⟩ := flat_result h hy
  let z := A.symm (flatten e y.1,flatten e y.2)
  obtain ⟨hn,he,hs⟩ := lift_result h z
  refine ⟨hn,?_,?_⟩
  · rw [separate,combine,he]
    unfold z
    rw [A.apply_symm_apply,hi,hj]
  · have hm := (hf.comp y contDiffAt_fst).prodMk (hg.comp y contDiffAt_snd)
    exact hs.comp y ((A.symm.contDiff.contDiffAt).comp y hm)

end

/-! ## Interleaving a Hilbert basis -/

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {e : ℕ → E}

open scoped ENNReal Cardinal
abbrev Coords (I : Type*) := lp (fun _ : I => ℝ) 2

variable {I : Type*}

theorem two_pos : 0 < (2:ℝ≥0∞).toReal := by norm_num

def pick (i : I ↪ I) : Coords I →ₗ[ℝ] Coords I where
  toFun x := ⟨fun k => x (i k),
    (memℓp_gen_iff two_pos).mpr (((lp.memℓp x).summable two_pos).comp_injective i.injective)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def select (i : I ↪ I) : Coords I →L[ℝ] Coords I :=
  (pick i).mkContinuous 1 fun x => by
    rw [one_mul]
    apply lp.norm_le_of_forall_sum_le two_pos (norm_nonneg _)
    intro s
    have hi := lp.sum_rpow_le_norm_rpow two_pos x (s.map i)
    rw [Finset.sum_map] at hi
    exact hi

theorem pick_split (p : I ⊕ I ≃ I) :
    Nonempty (Coords I ≃L[ℝ] (Coords I × Coords I)) := by
  let l : I ↪ I := ⟨fun i => p (.inl i),fun i j h => Sum.inl.inj (p.injective h)⟩
  let r : I ↪ I := ⟨fun i => p (.inr i),fun i j h => Sum.inr.inj (p.injective h)⟩
  let F := (select l).prod (select r)
  have hi : Function.Injective F := by
    intro x y he
    apply lp.ext
    funext k
    obtain ⟨i,rfl⟩ := p.surjective k
    cases i with
    | inl j => exact congrArg (fun v : Coords I × Coords I => v.1 j) he
    | inr j => exact congrArg (fun v : Coords I × Coords I => v.2 j) he
  have hs : Function.Surjective F := by
    rintro ⟨x,y⟩
    let z : I → ℝ := fun j => Sum.elim (fun i => x i) (fun i => y i) (p.symm j)
    have hl (i : I) : z (p (.inl i)) = x i := by simp [z]
    have hr (i : I) : z (p (.inr i)) = y i := by simp [z]
    have hz : Memℓp z 2 := by
      rw [memℓp_gen_iff two_pos,← p.summable_iff]
      apply Summable.sum
      · simp only [Function.comp_def,hl]
        exact (lp.memℓp x).summable two_pos
      · simp only [Function.comp_def,hr]
        exact (lp.memℓp y).summable two_pos
    refine ⟨⟨z,hz⟩,Prod.ext ?_ ?_⟩
    · exact lp.ext (funext hl)
    · exact lp.ext (funext hr)
  exact ⟨ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)⟩

omit [CompleteSpace E] in
theorem finite_of_top {U : Submodule ℝ E} (h : U = ⊤) [FiniteDimensional ℝ U] :
    FiniteDimensional ℝ E := by
  apply FiniteDimensional.of_surjective U.subtype
  exact fun x => ⟨⟨x,by rw [h]; trivial⟩,rfl⟩

omit [CompleteSpace E] in
theorem infinite_basis (b : HilbertBasis I ℝ E) (hne : ¬ FiniteDimensional ℝ E) : Infinite I := by
  refine ⟨fun h => hne ?_⟩
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have hc := (span ℝ (Set.range b)).closed_of_finiteDimensional
  have ht := b.dense_span
  rw [show (span ℝ (Set.range b)).topologicalClosure = span ℝ (Set.range b) from
    SetLike.coe_injective ((topologicalClosure_coe _).trans hc.closure_eq)] at ht
  exact finite_of_top ht

theorem split_infinite (hne : ¬ FiniteDimensional ℝ E) : Nonempty (E ≃L[ℝ] E × E) := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℝ E
  have := infinite_basis b hne
  obtain ⟨p⟩ := Cardinal.eq.mp (show #(I ⊕ I) = #I by simp [Cardinal.mk_sum])
  obtain ⟨A⟩ := pick_split p
  let f := b.repr.toContinuousLinearEquiv
  exact ⟨(f.trans A).trans (f.symm.prodCongr f.symm)⟩

theorem inputs (hne : ¬ FiniteDimensional ℝ E) :
    ∃ e : ℕ → E, Orthonormal ℝ e ∧ Nonempty (Split e) := by
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℝ E
  have := infinite_basis b hne
  let e := b ∘ Infinite.natEmbedding I
  refine ⟨e,b.orthonormal.comp _ (Infinite.natEmbedding I).injective,split_infinite ?_⟩
  intro h
  have := Submodule.finiteDimensional_sup (ℝ ∙ e 0) (Plane e)
  exact hne (finite_of_top (U := (ℝ ∙ e 0) ⊔ Plane e) sup_orthogonal_of_hasOrthogonalProjection)

end
end MovingPole

open MovingPole in
theorem OMA.solution : type_of% @OMA.S_mo_240323.main := by
  intro E _ _ _ hi
  exact ⟨inputs hi,fun _ h A => ⟨fun _ hx => first h A hx,fun _ hx hy => second h A hx hy⟩⟩
