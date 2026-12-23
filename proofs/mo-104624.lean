import OMAStatements.S_mo_104624

namespace OMA.X_mo_104624

open OMA.S_mo_104624 Set Filter Metric
open scoped ContDiff Topology

noncomputable section

abbrev Plane := E 2
abbrev Smooth (f : Plane → ℝ) := ContDiff ℝ ∞ f

def lap (f : Plane → ℝ) (x : Plane) := D 0 (D 0 f) x + D 1 (D 1 f) x

theorem d_smooth {f : Plane → ℝ} (hf : Smooth f) (i : Fin 2) : Smooth (D i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem lap_smooth {f : Plane → ℝ} (hf : Smooth f) : Smooth (lap f) :=
  (d_smooth (d_smooth hf _) _).add (d_smooth (d_smooth hf _) _)

theorem d_local {f g : Plane → ℝ} {x : Plane} (h : f =ᶠ[𝓝 x] g) (i : Fin 2) :
    D i f =ᶠ[𝓝 x] D i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l (Pi.single i 1)) hz

theorem dd_local {f g : Plane → ℝ} {x : Plane} (h : f =ᶠ[𝓝 x] g) (i : Fin 2) :
    D i (D i f) x = D i (D i g) x := (d_local (d_local h i) i).eq_of_nhds

theorem lap_local {f g : Plane → ℝ} {x : Plane} (h : f =ᶠ[𝓝 x] g) :
    lap f x = lap g x := by simp [lap, dd_local h]

theorem d_const (i : Fin 2) (c : ℝ) : D i (fun _ : Plane => c) = 0 := by
  funext x; simp [D]

theorem d_add {f g : Plane → ℝ} (hf : Smooth f) (hg : Smooth g) (i : Fin 2) :
    D i (fun x => f x + g x) = fun x => D i f x + D i g x := by
  funext x
  simp [D, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

theorem dd_add {f g : Plane → ℝ} (hf : Smooth f) (hg : Smooth g) (i : Fin 2) :
    D i (D i (fun x => f x + g x)) = fun x => D i (D i f) x + D i (D i g) x := by
  rw [d_add hf hg i, d_add (d_smooth hf i) (d_smooth hg i) i]

def scale (a b : ℝ) (f : Plane → ℝ) (x : Plane) := a * f (b • x)

theorem scale_smooth (a b : ℝ) {f : Plane → ℝ} (h : Smooth f) : Smooth (scale a b f) :=
  contDiff_const.mul (h.comp (by fun_prop))

theorem d_scale (a b : ℝ) {f : Plane → ℝ} (h : Smooth f) (i : Fin 2) :
    D i (scale a b f) = scale (a*b) b (D i f) := by
  funext x
  have hl := ((h.differentiable (by simp) (b • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul b)).const_mul a
  change fderiv ℝ (fun z : Plane => a * f (b • z)) x (Pi.single i 1) = _
  simp only [Function.comp_def] at hl
  rw [hl.fderiv]
  simp [scale, D, mul_assoc]

theorem dd_scale {f : Plane → ℝ} (h : Smooth f) (i : Fin 2) :
    D i (D i (scale (1/16) 4 f)) = fun x => D i (D i f) ((4:ℝ) • x) := by
  rw [d_scale _ _ h, d_scale _ _ (d_smooth h _)]
  funext x
  norm_num [scale]

def q (x : Plane) := x 0 * x 0 - x 1 * x 1

theorem has_q (x : Plane) : HasFDerivAt q
    (((x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
      (x 0) • ContinuousLinearMap.proj 0) -
      ((x 1) • ContinuousLinearMap.proj 1 + (x 1) • ContinuousLinearMap.proj 1)) x :=
  ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).mul (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x)).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x))

theorem d_q0 : D 0 q = fun x => x 0 + x 0 := by
  funext x
  simp [D, (has_q x).fderiv, Pi.single_apply]

theorem d_q1 : D 1 q = fun x => -(x 1 + x 1) := by
  funext x
  simp [D, (has_q x).fderiv, Pi.single_apply]

theorem dd_q0 (x : Plane) : D 0 (D 0 q) x = 2 := by
  rw [d_q0]
  have h := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).add (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x)
  unfold D
  change ((fderiv ℝ ((fun z : Plane => z 0) + (fun z : Plane => z 0)) x) _) = _
  rw [h.fderiv]
  norm_num

theorem dd_q1 (x : Plane) : D 1 (D 1 q) x = -2 := by
  rw [d_q1]
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).add (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x)).neg
  unfold D
  change ((fderiv ℝ (-((fun z : Plane => z 1) + (fun z : Plane => z 1))) x) _) = _
  rw [h.fderiv]
  norm_num

def bump : ContDiffBump (0 : Plane) := ⟨1,2,by norm_num,by norm_num⟩
def seed (x : Plane) := bump x * q x

theorem seed_smooth : Smooth seed := bump.contDiff.mul (by unfold q; fun_prop)
theorem seed_inner {x : Plane} (hx : ‖x‖ < 1) : seed =ᶠ[𝓝 x] q := by
  have hb := bump.eventuallyEq_one_of_mem_ball (x := x) (by simpa [bump, mem_ball] using hx)
  filter_upwards [hb] with y hy
  simp [seed, hy]
theorem seed_outer {x : Plane} (hx : 2 ≤ ‖x‖) : seed x = 0 := by
  have h := bump.zero_of_le_dist (x := x) (by simpa [bump] using hx)
  simp [seed,h]

theorem eventually_const {f : Plane → ℝ} {c : ℝ} (h : ∀ x, 2 ≤ ‖x‖ → f x = c)
    {x : Plane} (hx : 2 < ‖x‖) : f =ᶠ[𝓝 x] (fun _ => c) := by
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt hx] with y hy using h y hy.le

theorem bounded_of_flat {f : Plane → ℝ} {c : ℝ} (hf : Smooth f)
    (h : ∀ x, 2 < ‖x‖ → f x = c) : SmoothBounded f := by
  refine ⟨hf, fun j => ?_⟩
  have hc := hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Plane) 3).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B |c|, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 3
  · exact (hB x (by simpa [mem_closedBall] using hx)).trans (le_max_left _ _)
  have hnear : f =ᶠ[𝓝 x] (fun _ => c) := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt (show 2 < ‖x‖ by linarith)] with y hy using h y hy
  have he := hnear.iteratedFDeriv (𝕜 := ℝ) j
  rw [he.eq_of_nhds]
  apply le_trans _ (le_max_right _ _)
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => simp [iteratedFDeriv_succ_const, abs_nonneg]

theorem bounded_const (c : ℝ) : SmoothBounded (fun _ : Plane => c) :=
  bounded_of_flat contDiff_const (fun _ _ => rfl)

def tower : ℕ → Plane → ℝ
  | 0 => 0
  | n+1 => fun x => seed x + scale (1/16) 4 (tower n) x

theorem tower_smooth (n : ℕ) : Smooth (tower n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact seed_smooth.add (scale_smooth _ _ ih)

theorem tower_outer (n : ℕ) (x : Plane) (hx : 2 ≤ ‖x‖) : tower n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have he : 2 ≤ ‖(4:ℝ) • x‖ := by rw [norm_smul]; norm_num; linarith
    simp [tower, scale, seed_outer hx, ih _ he]

theorem lap_zero (x : Plane) : lap (fun _ => 0) x = 0 := by
  simp [lap, d_const, D]

theorem tower_lap_outer (n : ℕ) {x : Plane} (hx : 2 < ‖x‖) : lap (tower n) x = 0 := by
  rw [lap_local (eventually_const (tower_outer n) hx), lap_zero]

theorem seed_lap_inner {x : Plane} (hx : ‖x‖ < 1) : lap seed x = 0 := by
  rw [lap_local (seed_inner hx)]
  simp [lap, dd_q0, dd_q1]

theorem seed_lap_outer {x : Plane} (hx : 2 < ‖x‖) : lap seed x = 0 := by
  rw [lap_local (eventually_const (fun _ hy => seed_outer hy) hx), lap_zero]

theorem tower_lap_add (n : ℕ) (x : Plane) :
    lap (tower (n+1)) x = lap seed x + lap (tower n) ((4:ℝ) • x) := by
  simp only [lap, tower, dd_add seed_smooth (scale_smooth _ _ (tower_smooth n)),
    dd_scale (tower_smooth n)]
  ring

theorem tower_hess (n : ℕ) : D 0 (D 0 (tower n)) 0 = 2 * (n:ℝ) := by
  induction n with
  | zero =>
    change D 0 (D 0 (fun _ : Plane => 0)) 0 = _
    rw [d_const]
    simp [D]
  | succ n ih =>
    have he := dd_local (seed_inner (x := 0) (by simp)) 0
    simp only [tower, dd_add seed_smooth (scale_smooth _ _ (tower_smooth n)),
      dd_scale (tower_smooth n), smul_zero, he, dd_q0, ih, Nat.cast_succ]
    ring

theorem tower_bounds : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n x,
    |tower n x| ≤ A ∧ |lap (tower n) x| ≤ B := by
  obtain ⟨a,ha⟩ := (isCompact_closedBall (0 : Plane) 3).exists_bound_of_continuousOn
    seed_smooth.continuous.continuousOn
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : Plane) 3).exists_bound_of_continuousOn
    (lap_smooth seed_smooth).continuous.continuousOn
  let A := max a 0
  let B := max b 0
  have ha0 : 0 ≤ A := le_max_right _ _
  have hb0 : 0 ≤ B := le_max_right _ _
  have hseed (x : Plane) : |seed x| ≤ A ∧ |lap seed x| ≤ B := by
    by_cases hx : ‖x‖ ≤ 3
    · have hm : x ∈ closedBall 0 3 := by simpa [mem_closedBall] using hx
      exact ⟨(ha x hm).trans (le_max_left _ _), (hb x hm).trans (le_max_left _ _)⟩
    simp [seed_outer (x := x) (by linarith), seed_lap_outer (x := x) (by linarith), ha0, hb0]
  refine ⟨2*A,B,by linarith,hb0,?_⟩
  intro n
  induction n with
  | zero =>
    intro x
    change |0| ≤ 2*A ∧ |lap (fun _ => 0) x| ≤ B
    rw [lap_zero, abs_zero]
    exact ⟨by linarith,hb0⟩
  | succ n ih =>
    intro x
    constructor
    · calc
        |tower (n+1) x| ≤ |seed x| + |(1/16:ℝ)*tower n ((4:ℝ) • x)| := abs_add_le _ _
        _ ≤ 2*A := by rw [abs_mul]; norm_num; linarith [(hseed x).1, (ih ((4:ℝ) • x)).1]
    · rw [tower_lap_add]
      by_cases hx : ‖x‖ < 1
      · simpa [seed_lap_inner hx] using (ih ((4:ℝ) • x)).2
      have he : 2 < ‖(4:ℝ) • x‖ := by rw [norm_smul]; norm_num; linarith
      simpa [tower_lap_outer n he] using (hseed x).2

set_option maxHeartbeats 1200000 in
theorem disprove : ¬ (type_of% @OMA.S_mo_104624.main) := by
  intro claim
  obtain ⟨A,B,hA,hB,hab⟩ := tower_bounds
  let T := 2*A+B+2
  let M := T+B+1
  have hM : 1 ≤ M := by dsimp [M,T]; linarith
  choose P hP using (bounded_const (-T)).2
  obtain ⟨C,hC⟩ := claim 2 (by decide) 1 1 M (by norm_num) (by norm_num) P
  obtain ⟨n,hn⟩ := exists_nat_gt (|C|+1)
  let u := fun x : Plane => A+1+tower n x
  have hu (x : Plane) : 1 ≤ u x ∧ u x ≤ 2*A+1 := by
    dsimp [u]
    have h := abs_le.mp (hab n x).1
    constructor <;> linarith
  have huS : Smooth u := contDiff_const.add (tower_smooth n)
  have huB : SmoothBounded u := bounded_of_flat (c := A+1) huS
    (fun x hx => by simp [u, tower_outer n x hx.le])
  let c := fun x : Plane => 1 - (T + lap (tower n) x) / u x
  have hne (x : Plane) : u x ≠ 0 := by linarith [(hu x).1]
  have hcS : Smooth c :=
    contDiff_const.sub ((contDiff_const.add (lap_smooth (tower_smooth n))).div huS hne)
  have hcB : SmoothBounded c := by
    apply bounded_of_flat (c := 1-T/(A+1)) hcS
    intro x hx
    simp [c,u,tower_outer n x hx.le,tower_lap_outer n hx]
  have hcneg (x : Plane) : c x ≤ 0 := by
    have hpos : 0 < u x := by linarith [(hu x).1]
    have hquot : 1 ≤ (T+lap (tower n) x)/u x := (le_div_iff₀ hpos).mpr (by
      dsimp [T]; linarith [(hu x).2, (abs_le.mp (hab n x).2).1])
    dsimp [c]; linarith
  have hcb (x : Plane) : |c x| ≤ M := by
    rw [abs_of_nonpos (hcneg x)]
    have hpos : 0 < u x := by linarith [(hu x).1]
    have hquot : (T+lap (tower n) x)/u x ≤ M :=
      (div_le_iff₀ hpos).mpr (by
        have ht : T+B ≤ M := by dsimp [M]; linarith
        nlinarith [(abs_le.mp (hab n x).2).2, mul_nonneg (show 0 ≤ M by linarith)
          (show 0 ≤ u x-1 by linarith [(hu x).1])])
    dsimp [c]; linarith
  have hdd (i : Fin 2) : D i (D i u) = D i (D i (tower n)) := by
    have h : D i u = D i (tower n) := by funext x; simp [D,u,fderiv_const_add]
    rw [h]
  let a := fun (i j : Fin 2) (_ : Plane) => if i=j then (1:ℝ) else 0
  let b := fun (_ : Fin 2) (_ : Plane) => (0:ℝ)
  have hE (x ξ : Plane) : 1*(∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j := by
    simp [a, Fin.sum_univ_two, pow_two]
  have hEq (x : Plane) : (∑ i, ∑ j, a i j x * D i (D j u) x) +
      (∑ i, b i x * D i u x) + c x * u x - 1 * u x = -T := by
    simp [a,b,Fin.sum_univ_two,hdd,c,lap]
    field_simp [hne x]
    <;> ring
  have hbound := hC a b c (fun _ => -T) u (fun _ _ => bounded_const _)
    (fun _ => bounded_const _) hcB (bounded_const _) huB
    (fun i j x => by dsimp [a]; split <;> norm_num <;> linarith) (fun _ _ => by dsimp [b]; simpa using (by linarith : 0 ≤ M))
    hcb hcneg hE hP hEq 0
  have hh := hbound 0 0
  rw [hdd, tower_hess] at hh
  have hle := le_abs_self C
  have hl := le_abs_self (2*(n:ℝ))
  linarith

end
end OMA.X_mo_104624

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104624.main) := by
  exact OMA.X_mo_104624.disprove

