import OMAStatements.S_mo_271923

namespace OMA.Aux

noncomputable def P (m : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, a, _ => m * a
  | (n+2), a, b => ((2*(n:ℝ)+2+m)*a*P m (n+1) a b - b*((n:ℝ)+m)*P m n a b)/((n:ℝ)+2)

noncomputable def A (m : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => m
  | (n+2), a, b => ((2*(n:ℝ)+2+m)*(P m (n+1) a b + a*A m (n+1) a b)
      - b*((n:ℝ)+m)*A m n a b)/((n:ℝ)+2)

lemma P_rec (m a b : ℝ) (n : ℕ) : ((n:ℝ)+2) * P m (n+2) a b =
    (2*(n:ℝ)+2+m)*a*P m (n+1) a b - b*((n:ℝ)+m)*P m n a b := by
  rw [P]; field_simp

lemma A_rec (m a b : ℝ) (n : ℕ) : ((n:ℝ)+2) * A m (n+2) a b =
    (2*(n:ℝ)+2+m)*(P m (n+1) a b + a*A m (n+1) a b) - b*((n:ℝ)+m)*A m n a b := by
  rw [A]; field_simp

lemma P_hom (m a b t : ℝ) : ∀ n : ℕ, P m n (t*a) (t^2*b) = t^n * P m n a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [P]
    | 1 => simp [P]; ring
    | k+2 =>
      have h1 := ih (k+1) (by omega)
      have h0 := ih k (by omega)
      have e1 := P_rec m (t*a) (t^2*b) k
      have e2 := P_rec m a b k
      have hk : ((k:ℝ)+2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk
      rw [e1, h1, h0]
      linear_combination (-t^(k+2)) * e2

lemma P_one_rec (m : ℝ) : ∀ n : ℕ, ((n:ℝ)+1) * P m (n+1) 1 1 = ((n:ℝ)+m) * P m n 1 1 := by
  intro n
  induction n with
  | zero => simp [P]
  | succ k ih =>
    have e := P_rec m 1 1 k
    push_cast
    linear_combination e + ih

lemma P_one_pos (m : ℝ) (hm : 0 < m) : ∀ n : ℕ, 0 < P m n 1 1 := by
  intro n
  induction n with
  | zero => simp [P]
  | succ k ih =>
    have e := P_one_rec m k
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    have : 0 < ((k:ℝ)+1) * P m (k+1) 1 1 := by rw [e]; positivity
    exact pos_of_mul_pos_right this hk.le

lemma P_hasDerivAt (m b : ℝ) : ∀ n : ℕ, ∀ a : ℝ,
    HasDerivAt (fun a => P m n a b) (A m n a b) a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro a; simp [P, A]; exact hasDerivAt_const _ _
    | 1 => intro a; simp only [P, A]; simpa using (hasDerivAt_id a).const_mul m
    | k+2 =>
      intro a
      have h1 := ih (k+1) (by omega) a
      have h0 := ih k (by omega) a
      have e : (fun a => P m (k+2) a b) = fun x => ((2*(k:ℝ)+2+m)*x*P m (k+1) x b
          - b*((k:ℝ)+m)*P m k x b)/((k:ℝ)+2) := by funext x; rw [P]
      rw [e]
      have := ((((hasDerivAt_id' a).const_mul (2*(k:ℝ)+2+m)).mul h1).sub
        (h0.const_mul (b*((k:ℝ)+m)))).div_const ((k:ℝ)+2)
      have hk : ((k:ℝ)+2) ≠ 0 := by positivity
      refine this.congr_deriv ?_
      rw [div_eq_iff hk]
      linear_combination -(A_rec m a b k)

lemma key_I (m a b : ℝ) : ∀ n : ℕ,
    (b-a^2)*A m (n+1) a b + ((n:ℝ)+1)*a*P m (n+1) a b = ((n:ℝ)+m)*b*P m n a b ∧
    (b-a^2)*A m (n+2) a b + ((n:ℝ)+2)*a*P m (n+2) a b = ((n:ℝ)+1+m)*b*P m (n+1) a b := by
  intro n
  induction n with
  | zero =>
    have r := P_rec m a b 0
    have ra := A_rec m a b 0
    simp [P, A] at r ra ⊢
    constructor
    · ring
    · have h2 : (2:ℝ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2
      linear_combination (b - a^2) * ra + 2 * a * r
  | succ k ih =>
    obtain ⟨H1, H2⟩ := ih
    refine ⟨by push_cast; linear_combination H2, ?_⟩
    have R2 := P_rec m a b k
    have R3 := P_rec m a b (k+1)
    have RA3 := A_rec m a b (k+1)
    push_cast at R3 RA3 ⊢
    have hk : ((k:ℝ)+3) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk
    linear_combination (b-a^2)*RA3 + ((k:ℝ)+3)*a*R3 - ((m+k+1)*b)*H1
      + ((m+2*k+4)*a)*H2 - ((m+k+1)*b)*R2

lemma P_chain (m a b : ℝ) (hm : 0 < m) (hb : 0 < b) :
    ∀ j : ℕ, P m (j+1) a b = 0 → P m j a b = 0 → False := by
  intro j
  induction j with
  | zero => intro _ h; simp [P] at h
  | succ k ih =>
    intro h2 h1
    have r := P_rec m a b k
    rw [h2, h1] at r
    have : b * ((k:ℝ)+m) * P m k a b = 0 := by linarith
    have hne : b * ((k:ℝ)+m) ≠ 0 := by positivity
    exact ih h1 ((mul_eq_zero.mp this).resolve_left hne)

lemma no_double (m a b : ℝ) (hm : 0 < m) (hb : 0 < b) (n : ℕ)
    (hP : P m (n+1) a b = 0) (hA : A m (n+1) a b = 0) : False := by
  have I := (key_I m a b n).1
  rw [hP, hA] at I
  have : ((n:ℝ)+m)*b*P m n a b = 0 := by linarith
  have hne : ((n:ℝ)+m)*b ≠ 0 := by positivity
  exact P_chain m a b hm hb n hP ((mul_eq_zero.mp this).resolve_left hne)


lemma iD_hasDeriv (h : ℝ → ℝ) (t : ℝ) (ht : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h t) (k : ℕ) :
    HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k+1) h t) t := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  rw [iteratedDeriv_eq_equiv_comp]
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k h) t :=
    ht.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top k)
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt.comp t hd

lemma ode_step (μ a b : ℝ) (V : Set ℝ) (hV : IsOpen V) (h : ℝ → ℝ)
    (hs : ∀ t ∈ V, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h t)
    (hode : ∀ t ∈ V, (1 - 2*a*t + b*t^2) * iteratedDeriv 1 h t = μ * (a - b*t) * iteratedDeriv 0 h t) :
    ∀ n : ℕ, ∀ t ∈ V, (1 - 2*a*t + b*t^2) * iteratedDeriv (n+1) h t
      + (n:ℝ) * (-2*a + 2*b*t) * iteratedDeriv n h t
      + (n:ℝ) * ((n:ℝ)-1) * b * iteratedDeriv (n-1) h t
      = μ * ((a - b*t) * iteratedDeriv n h t - (n:ℝ) * b * iteratedDeriv (n-1) h t) := by
  intro n
  induction n with
  | zero => intro t ht; have := hode t ht; simp at this ⊢; linarith
  | succ k ih =>
    intro t ht
    have hev : (fun s => (1 - 2*a*s + b*s^2) * iteratedDeriv (k+1) h s
      + (k:ℝ) * (-2*a + 2*b*s) * iteratedDeriv k h s
      + (k:ℝ) * ((k:ℝ)-1) * b * iteratedDeriv (k-1) h s
      - μ * ((a - b*s) * iteratedDeriv k h s - (k:ℝ) * b * iteratedDeriv (k-1) h s))
        =ᶠ[nhds t] fun _ => (0:ℝ) := by
      filter_upwards [hV.mem_nhds ht] with s hs'
      rw [ih s hs']; ring
    have d2 := iD_hasDeriv h t (hs t ht) (k+1)
    have d1 := iD_hasDeriv h t (hs t ht) k
    have d0 := iD_hasDeriv h t (hs t ht) (k-1)
    have hq : HasDerivAt (fun s : ℝ => 1 - 2*a*s + b*s^2) (-2*a + 2*b*t) t := by
      have := (((hasDerivAt_id t).const_mul (2*a)).const_sub 1).add ((hasDerivAt_pow 2 t).const_mul b)
      exact this.congr_deriv (by simp; ring)
    have hq' : HasDerivAt (fun s : ℝ => (k:ℝ) * (-2*a + 2*b*s)) ((k:ℝ) * (2*b)) t := by
      have := ((((hasDerivAt_id t).const_mul (2*b)).const_add (-2*a))).const_mul (k:ℝ)
      exact this.congr_deriv (by simp)
    have hl : HasDerivAt (fun s : ℝ => a - b*s) (-b) t := by
      have := ((hasDerivAt_id t).const_mul b).const_sub a
      exact this.congr_deriv (by simp)
    have hD := (((hq.mul d2).add (hq'.mul d1)).add (d0.const_mul ((k:ℝ) * ((k:ℝ)-1) * b))).sub
      (((hl.mul d1).sub (d0.const_mul ((k:ℝ) * b))).const_mul μ)
    have hz := hD.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hev)
    have hk1 : k + 1 - 1 = k := by omega
    rw [hk1]
    push_cast
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hz ⊢
      linear_combination hz
    · have hk2 : k - 1 + 1 = k := by omega
      rw [hk2] at hz
      linear_combination hz

lemma ode_coeff (μ a b : ℝ) (V : Set ℝ) (hV : IsOpen V) (h0V : (0:ℝ) ∈ V) (h : ℝ → ℝ)
    (hs : ∀ t ∈ V, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h t)
    (hode : ∀ t ∈ V, (1 - 2*a*t + b*t^2) * iteratedDeriv 1 h t = μ * (a - b*t) * iteratedDeriv 0 h t)
    (h00 : h 0 = 1) : ∀ n : ℕ, iteratedDeriv n h 0 = (n.factorial : ℝ) * P μ n a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [P, h00]
    | 1 =>
      have := ode_step μ a b V hV h hs hode 0 0 h0V
      simp [h00] at this
      simp [P]; linarith
    | k+2 =>
      have E := ode_step μ a b V hV h hs hode (k+1) 0 h0V
      have h1 := ih (k+1) (by omega)
      have h0 := ih k (by omega)
      have R := P_rec μ a b k
      simp only [show k + 1 + 1 = k + 2 from rfl, show k + 1 - 1 = k by omega] at E
      rw [h1, h0] at E
      simp only [Nat.factorial_succ] at E ⊢
      push_cast at E ⊢
      linear_combination E - ((k:ℝ)+1) * (k.factorial : ℝ) * R

open OMA.S_mo_271923 in
lemma fs_contDiffAt (d : ℕ) (e y : EuclideanSpace ℝ (Fin d)) (hy : y ≠ e) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fundSol d e) y := by
  unfold fundSol
  have hn : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ‖z - e‖) y :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hy)
  exact contDiffAt_const.div (hn.pow _)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)))

open OMA.S_mo_271923 in
lemma line_eq (d n : ℕ) (e x : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    iteratedFDeriv ℝ n (fundSol d e) 0 (fun _ => x)
      = iteratedDeriv n (fun t : ℝ => fundSol d e (t • x)) 0 := by
  set s : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (1/2) with hs
  have hso : IsOpen s := Metric.isOpen_ball
  obtain ⟨g, hg⟩ : ∃ g : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d), ∀ t, g t = t • x :=
    ⟨(ContinuousLinearMap.id ℝ ℝ).smulRight x, fun t => rfl⟩
  have hVo : IsOpen (g ⁻¹' s) := hso.preimage g.continuous
  have h0s : (0 : EuclideanSpace ℝ (Fin d)) ∈ s := Metric.mem_ball_self (by norm_num)
  have h0V : (0:ℝ) ∈ g ⁻¹' s := by simp [hg, h0s]
  have hne : ∀ y ∈ s, y ≠ e := by
    intro y hy hye
    rw [hye, hs, Metric.mem_ball, dist_zero_right, he] at hy
    norm_num at hy
  have hcd : ContDiffOn ℝ n (fundSol d e) s := by
    intro y hy
    exact ((fs_contDiffAt d e y (hne y hy)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have key := g.iteratedFDerivWithin_comp_right hcd hso.uniqueDiffOn hVo.uniqueDiffOn
    (x := 0) (by rw [map_zero]; exact h0s) (i := n) le_rfl
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have e1 : iteratedFDeriv ℝ n (fun t : ℝ => fundSol d e (t • x)) 0
      = iteratedFDerivWithin ℝ n (fundSol d e ∘ g) (g ⁻¹' s) 0 := by
    have : (fun t : ℝ => fundSol d e (t • x)) = fundSol d e ∘ g := by
      funext t; simp [hg]
    rw [this]; exact (iteratedFDerivWithin_of_isOpen n hVo h0V).symm
  rw [e1, key]
  rw [map_zero, iteratedFDerivWithin_of_isOpen n hso h0s]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [hg]

open OMA.S_mo_271923 in
lemma Z_eq (d n : ℕ) (hd : 3 ≤ d) (e x : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    Z d n e x = P ((d-2 : ℕ) : ℝ) n (inner ℝ x e) (‖x‖^2) := by
  obtain ⟨j, hj⟩ : ∃ j, d - 2 = j + 1 := ⟨d - 3, by omega⟩
  set a := inner ℝ x e with ha
  set b := ‖x‖^2 with hb
  have hq : ∀ t : ℝ, ‖t • x - e‖^2 = 1 - 2*a*t + b*t^2 := by
    intro t
    rw [norm_sub_sq_real, norm_smul, inner_smul_left, he, ha, hb]
    simp [mul_pow]; ring
  set h : ℝ → ℝ := fun t => fundSol d e (t • x) with hh
  have hhq : ∀ t, h t = ((√(1 - 2*a*t + b*t^2)) ^ (j+1))⁻¹ := by
    intro t
    simp only [hh, fundSol, hj, one_div]
    rw [← hq t, Real.sqrt_sq (norm_nonneg _)]
  set V : Set ℝ := (fun t : ℝ => t • x) ⁻¹' {e}ᶜ with hV
  have hVo : IsOpen V := isOpen_compl_singleton.preimage (continuous_id.smul continuous_const)
  have h0V : (0:ℝ) ∈ V := by
    simp only [hV, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, zero_smul]
    intro h0; rw [← h0] at he; simp at he
  have hs : ∀ t ∈ V, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h t := by
    intro t ht
    have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => t • x) t := by fun_prop
    have := ContDiffAt.comp (g := fundSol d e) (f := fun t : ℝ => t • x) t
      (fs_contDiffAt d e (t • x) ht) hf
    exact this
  have hode : ∀ t ∈ V, (1 - 2*a*t + b*t^2) * iteratedDeriv 1 h t
      = ((d-2:ℕ):ℝ) * (a - b*t) * iteratedDeriv 0 h t := by
    intro t ht
    have hq0 : 0 < 1 - 2*a*t + b*t^2 := by
      rw [← hq t]
      have : t • x - e ≠ 0 := sub_ne_zero.mpr ht
      positivity
    have hQ : HasDerivAt (fun s : ℝ => 1 - 2*a*s + b*s^2) (-2*a + 2*b*t) t := by
      have := (((hasDerivAt_id t).const_mul (2*a)).const_sub 1).add ((hasDerivAt_pow 2 t).const_mul b)
      exact this.congr_deriv (by simp; ring)
    have hS := hQ.sqrt hq0.ne'
    have hSpos : 0 < √(1 - 2*a*t + b*t^2) := Real.sqrt_pos.mpr hq0
    have hP : HasDerivAt (fun y => ((√(1 - 2*a*y + b*y^2)) ^ (j+1))⁻¹) _ t :=
      (hS.pow (j+1)).inv (pow_ne_zero _ hSpos.ne')
    have hfun : h = fun y => ((√(1 - 2*a*y + b*y^2)) ^ (j+1))⁻¹ := funext hhq
    rw [iteratedDeriv_one, iteratedDeriv_zero, hfun, hP.deriv, hj]
    have hsq := Real.sq_sqrt hq0.le
    set S := √(1 - 2*a*t + b*t^2)
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    rw [← hsq]
    field_simp
    push_cast
    rw [Real.sqrt_sq hSpos.le]
    ring
  have h00 : h 0 = 1 := by simp [hh, fundSol, he]
  have co := ode_coeff _ a b V hVo h0V h hs hode h00 n
  unfold Z
  rw [line_eq d n e x he]
  change (n.factorial : ℝ)⁻¹ * iteratedDeriv n h 0 = _
  rw [co]
  field_simp

lemma P_diff (μ : ℝ) : ∀ n : ℕ, Differentiable ℝ (fun p : ℝ × ℝ => P μ n p.1 p.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [P]; fun_prop
    | 1 => simp only [P]; fun_prop
    | k+2 =>
      have h1 := ih (k+1) (by omega)
      have h0 := ih k (by omega)
      have e : (fun p : ℝ × ℝ => P μ (k+2) p.1 p.2) = fun p => ((2*(k:ℝ)+2+μ)*p.1*P μ (k+1) p.1 p.2
          - p.2*((k:ℝ)+μ)*P μ k p.1 p.2)/((k:ℝ)+2) := by funext p; rw [P]
      rw [e]
      fun_prop

end OMA.Aux

open OMA.Aux OMA.S_mo_271923 in
theorem OMA.solution : type_of% @OMA.S_mo_271923.main := by
  intro d hd n hn e he x hx hfd
  set μ : ℝ := ((d-2 : ℕ) : ℝ) with hμ
  have hμpos : 0 < μ := by rw [hμ]; exact_mod_cast (by omega : 0 < d - 2)
  set a := inner ℝ x e with ha
  set b := ‖x‖^2 with hb
  have hbpos : 0 < b := by rw [hb]; have := norm_pos_iff.mpr hx; positivity
  set Φ : ℝ × ℝ → ℝ := fun p => P μ n p.1 p.2 with hΦ
  have hZ : Z d n e = fun y => Φ (inner ℝ y e, ‖y‖^2) := by
    funext y; rw [Z_eq d n hd e y he]
  have DZ : DifferentiableAt ℝ (Z d n e) x := by
    rw [hZ]
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ y e) x :=
      DifferentiableAt.inner ℝ differentiableAt_id (differentiableAt_const e)
    have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖^2) x :=
      differentiableAt_id.norm_sq ℝ
    exact (P_diff μ n _).comp x (h1.prodMk h2)
  -- directional derivatives vanish
  have hdir : ∀ v, HasDerivAt (fun s : ℝ => Z d n e (x + s • v)) 0 0 := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have hF : HasFDerivAt (Z d n e) (fderiv ℝ (Z d n e) x) (x + (0:ℝ) • v) := by
      rw [zero_smul, add_zero]; exact DZ.hasFDerivAt
    have := hF.comp_hasDerivAt (0:ℝ) hl
    rw [hfd] at this
    exact this
  -- Step A: P a b = 0
  have hPab : P μ n a b = 0 := by
    have hfun : (fun s : ℝ => Z d n e (x + s • x)) = fun s => (1+s)^n * P μ n a b := by
      funext s
      rw [hZ]
      have e1 : x + s • x = (1+s) • x := by rw [add_smul, one_smul]
      simp only [hΦ, e1, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← P_hom]
    have h2 := hdir x
    rw [hfun] at h2
    have h3 : HasDerivAt (fun s : ℝ => (1+s)^n * P μ n a b) ((n:ℝ) * (1+0)^(n-1) * 1 * P μ n a b) 0 :=
      (((hasDerivAt_id (0:ℝ)).const_add 1).pow n).mul_const _
    have := h2.unique h3
    simp at this
    rcases this with h | h
    · omega
    · exact h
  -- Step B: derivative in direction w
  set w : EuclideanSpace ℝ (Fin d) := e - (a/b) • x with hw
  set c : ℝ := inner ℝ w e with hc
  set W : ℝ := ‖w‖^2 with hW
  have hxw : inner ℝ x w = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← ha, ← hb]
    field_simp; ring
  have hfun : (fun s : ℝ => Z d n e (x + s • w)) = fun s => Φ (a + s*c, b + s^2*W) := by
    funext s
    rw [hZ]
    simp only [inner_add_left, real_inner_smul_left, norm_add_sq_real, real_inner_smul_right,
      hxw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← ha, ← hc, ← hb, ← hW]
    congr 2; ring
  have hγ : HasDerivAt (fun s : ℝ => (a + s*c, b + s^2*W)) ((c, 0) : ℝ × ℝ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => a + s*c) c 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add a
    have h2 : HasDerivAt (fun s : ℝ => b + s^2*W) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0:ℝ)).mul_const W).const_add b
    exact h1.prodMk h2
  set L := fderiv ℝ Φ (a, b) with hL
  have hΦd : HasFDerivAt Φ L (a, b) := (P_diff μ n _).hasFDerivAt
  have hc1 : HasDerivAt (fun s : ℝ => Φ (a + s*c, b + s^2*W)) (L ((c, 0) : ℝ × ℝ)) 0 := by
    have hF : HasFDerivAt Φ L (a + (0:ℝ)*c, b + (0:ℝ)^2*W) := by simpa using hΦd
    exact hF.comp_hasDerivAt (0:ℝ) hγ
  have hLc : L ((c, 0) : ℝ × ℝ) = 0 := by
    have h2 := hdir w
    rw [hfun] at h2
    exact hc1.unique h2
  have hL1 : L ((1, 0) : ℝ × ℝ) = A μ n a b := by
    have hp : HasDerivAt (fun s : ℝ => (s, b)) ((1, 0) : ℝ × ℝ) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    have := hΦd.comp_hasDerivAt a hp
    exact this.unique (P_hasDerivAt μ b n a)
  have hcA : c * A μ n a b = 0 := by
    have : ((c, 0) : ℝ × ℝ) = c • ((1, 0) : ℝ × ℝ) := by simp
    rw [this, map_smul, hL1, smul_eq_mul] at hLc
    exact hLc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hc0 : c = 0
  · have hcv : c = 1 - a/b * a := by
      rw [hc, hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, ← ha]
      ring
    have hab : b = a^2 := by
      rw [hc0] at hcv; field_simp at hcv; linarith
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0] at hab; linarith
    have := P_hom μ 1 1 a (m+1)
    simp only [mul_one] at this
    rw [← hab, hPab] at this
    have hp := P_one_pos μ hμpos (m+1)
    have : a^(m+1) * P μ (m+1) 1 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha0) hp.ne'
    simp_all
  · have hA0 : A μ (m+1) a b = 0 := (mul_eq_zero.mp hcA).resolve_left hc0
    exact no_double μ a b hμpos hbpos m hPab hA0

