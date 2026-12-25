import OMAStatements.S_mo_233908

open OMA.S_mo_233908
open Filter Finset
open scoped Topology

private theorem second_congr {f g : ℝ → ℝ} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) : deriv (deriv f) t = deriv (deriv g) t :=
  h.deriv.deriv_eq

private theorem log_second {f : ℝ → ℝ} {t u v : ℝ}
    (hn : f t ≠ 0) (hf : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s)
    (h₁ : HasDerivAt f u t) (h₂ : HasDerivAt (deriv f) v t) :
    deriv (deriv (fun s => Real.log (f s))) t = (v * f t - u * u) / (f t)^2 := by
  have he : deriv (fun s => Real.log (f s)) =ᶠ[𝓝 t]
      (fun s => deriv f s / f s) := by
    filter_upwards [hf, h₁.continuousAt.eventually_ne hn] with s hs hne
    exact (hs.hasDerivAt.log hne).deriv
  rw [he.deriv_eq]
  simpa only [h₁.deriv] using (h₂.fun_div h₁ hn).deriv

private theorem quad_log (t c : ℝ) (hn : t^2 + c^2 ≠ 0) :
    deriv (deriv (fun s : ℝ => Real.log (s^2 + c^2))) t =
      (2 * (t^2 + c^2) - (2*t)*(2*t)) / (t^2+c^2)^2 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => r^2+c^2) (2*s) s := by
    convert ((hasDerivAt_id s).pow 2).add_const (c^2) using 1 <;> (try simp only [id_eq]) <;> (first | rfl | ring)
  have he : deriv (fun r : ℝ => r^2+c^2) = fun s => 2*s :=
    funext fun s => (hd s).deriv
  apply log_second (f := fun s : ℝ => s^2+c^2) hn
    (Eventually.of_forall fun s => (hd s).differentiableAt) (hd t)
  rw [he]
  simpa using (hasDerivAt_id t).const_mul (2 : ℝ)

private theorem gauge_slice (h : ℝ → ℝ) (t c : ℝ)
    (hn : t^2+c^2 ≠ 0) (hp : 0 < h t) (hs : ContDiffAt ℝ 2 h t) :
    deriv (deriv (fun s => Real.log ((s^2+c^2)*h s))) t =
      deriv (deriv (fun s => Real.log (s^2+c^2))) t +
      deriv (deriv (fun s => Real.log (h s))) t := by
  let q : ℝ → ℝ := fun s => s^2+c^2
  have hq : ContDiff ℝ 2 q := (contDiff_id.pow 2).add contDiff_const
  have hh : ContDiffAt ℝ 2 (fun s => Real.log (h s)) t :=
    hs.log hp.ne'
  have hq' : ContDiffAt ℝ 2 (fun s => Real.log (q s)) t :=
    hq.contDiffAt.log hn
  have he : (fun s => Real.log (q s * h s)) =ᶠ[𝓝 t]
      (fun s => Real.log (q s) + Real.log (h s)) := by
    filter_upwards [hq.continuous.continuousAt.eventually_ne hn,
      hs.continuousAt.eventually_ne hp.ne'] with s hqs hhs
    exact Real.log_mul hqs hhs
  rw [second_congr he]
  have he' : deriv (fun s => Real.log (q s) + Real.log (h s)) =ᶠ[𝓝 t]
      (fun s => deriv (fun r => Real.log (q r)) s + deriv (fun r => Real.log (h r)) s) := by
    filter_upwards [hq'.eventually (by decide),
      hh.eventually (by decide)] with s hqs hhs
    exact deriv_fun_add (hqs.differentiableAt (by decide)) (hhs.differentiableAt (by decide))
  rw [he'.deriv_eq]
  have hqd : ContDiffAt ℝ 1 (deriv (fun s => Real.log (q s))) t :=
    hq'.derivWithin (by decide)
  have hhd : ContDiffAt ℝ 1 (deriv (fun s => Real.log (h s))) t :=
    hh.derivWithin (by decide)
  exact deriv_fun_add hqd.differentiableAt_one hhd.differentiableAt_one

private theorem berg_deriv (m : ℕ) (w a : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (bergMetric m w a) (bergMetric m (fun j => w j * a j) a t) t := by
  unfold bergMetric
  refine HasDerivAt.fun_sum (u := univ) (A := fun j s => w j * Real.exp (a j * s))
    (A' := fun j => w j * a j * Real.exp (a j * t)) fun j _ => ?_
  convert (((hasDerivAt_id t).const_mul (a j)).exp.const_mul (w j)) using 1 <;> (try simp only [id_eq]) <;> (first | rfl | ring)

private theorem weighted_var {m : ℕ} (b a : Fin m → ℝ) (hb : ∀ j, 0 < b j)
    (hB : 0 < ∑ j, b j) :
    let N := (∑ j, b j * (a j * a j)) * (∑ j, b j) - (∑ j, b j * a j)^2
    0 ≤ N ∧ (0 < N ↔ ∃ i j, a i ≠ a j) := by
  let B := ∑ j, b j
  let A := ∑ j, b j * a j
  let M := A / B
  let C := ∑ j, b j * (a j - M)^2
  have hC : 0 ≤ C := sum_nonneg fun j _ => mul_nonneg (hb j).le (sq_nonneg _)
  have hEq : C * B = (∑ j, b j * (a j * a j)) * B - A^2 := by
    have ht : C = (∑ j, b j * (a j * a j)) - 2*M*A + M^2*B := by
      dsimp only [C, A, B]
      simp_rw [show ∀ j, b j * (a j - M)^2 =
        b j * (a j * a j) - (2*M)*(b j*a j) + M^2*b j by intro j; ring,
        sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hMB : M * B = A := div_mul_cancel₀ A hB.ne'
    calc
      C * B = ((∑ j, b j * (a j * a j)) - 2*M*A + M^2*B) * B := by rw [ht]
      _ = (∑ j, b j * (a j * a j)) * B - 2*(M*B)*A + (M*B)^2 := by ring
      _ = _ := by rw [hMB]; ring
  change 0 ≤ _ ∧ (0 < _ ↔ _)
  rw [← hEq]
  refine ⟨mul_nonneg hC hB.le, ?_⟩
  rw [mul_pos_iff_of_pos_right hB]
  constructor
  · intro hc
    by_contra hn
    push_neg at hn
    have hz : A = a ⟨0, Nat.pos_of_ne_zero (by
        intro hz
        subst m
        simpa [B] using hB)⟩ * B := by
      simp only [A, B, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hn j]
      ring
    have hm : ∀ j, a j = M := by
      intro j
      dsimp only [M]
      rw [hz, mul_div_cancel_right₀ _ hB.ne']
      exact hn _ _
    simpa [C, hm] using hc
  · rintro ⟨i, j, hij⟩
    have hk : ∃ k, a k ≠ M := by
      by_contra hn
      push_neg at hn
      exact hij ((hn i).trans (hn j).symm)
    obtain ⟨k, hk⟩ := hk
    exact lt_of_lt_of_le (mul_pos (hb k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)))
      (single_le_sum (fun j _ => mul_nonneg (hb j).le (sq_nonneg (a j - M))) (mem_univ k))

theorem OMA.solution : type_of% @OMA.S_mo_233908.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ x y _ _
    simp [lap2, Real.log_exp, add_comm]
  · intro h x y hn hp hx hy
    have hn' : y^2+x^2 ≠ 0 := by rwa [add_comm]
    have hy' : (fun t => Real.log ((x^2+t^2)*h x t)) =
        fun t => Real.log ((t^2+x^2)*h x t) := by simp_rw [add_comm (x^2)]
    unfold lap2
    change -(deriv (deriv (fun s => Real.log ((s^2+y^2)*h s y))) x +
      deriv (deriv (fun s => Real.log ((x^2+s^2)*h x s))) y) / 4 = _
    rw [hy', gauge_slice _ _ _ hn hp hx, gauge_slice _ _ _ hn' hp hy,
      quad_log _ _ hn, quad_log _ _ hn']
    rw [add_comm (y^2) (x^2)]
    ring
  · intro m w a t hm hw
    let b : Fin m → ℝ := fun j => w j * Real.exp (a j * t)
    have hb (j : Fin m) : 0 < b j := mul_pos (hw j) (Real.exp_pos _)
    have hp : 0 < ∑ j, b j :=
      sum_pos (fun j _ => hb j) ⟨⟨0, hm⟩, mem_univ _⟩
    refine ⟨hp, ?_⟩
    have he : deriv (bergMetric m w a) = bergMetric m (fun j => w j * a j) a :=
      funext fun s => (berg_deriv m w a s).deriv
    have h₂ := berg_deriv m (fun j => w j * a j) a t
    rw [← he] at h₂
    rw [log_second hp.ne' (Eventually.of_forall fun s => (berg_deriv m w a s).differentiableAt)
      (berg_deriv m w a t) h₂]
    have hA : bergMetric m (fun j => w j * a j) a t = ∑ j, b j * a j := by
      unfold bergMetric
      apply sum_congr rfl
      intro j _
      dsimp [b]
      ring
    have hQ : bergMetric m (fun j => (w j * a j) * a j) a t =
        ∑ j, b j * (a j * a j) := by
      unfold bergMetric
      apply sum_congr rfl
      intro j _
      dsimp [b]
      ring
    rw [hA, hQ, ← sq, show bergMetric m w a t = ∑ j, b j from rfl]
    rw [le_div_iff₀ (sq_pos_of_pos hp), zero_mul,
      div_pos_iff_of_pos_right (sq_pos_of_pos hp)]
    exact weighted_var b a hb hp
  · intro t
    have hd (s : ℝ) : HasDerivAt (fun r : ℝ => 1 + Real.exp (2*r))
        (2*Real.exp (2*s)) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (2 : ℝ)).exp).const_add 1
    have h₂ : HasDerivAt (deriv (fun r : ℝ => 1 + Real.exp (2*r)))
        (4*Real.exp (2*t)) t := by
      rw [show deriv (fun r : ℝ => 1 + Real.exp (2*r)) = fun s => 2*Real.exp (2*s) from
        funext fun s => (hd s).deriv]
      convert (((hasDerivAt_id t).const_mul (2 : ℝ)).exp.const_mul (2 : ℝ)) using 1 <;> (try simp only [id_eq]) <;> (first | rfl | ring)
    have hp : 0 < 1 + Real.exp (2*t) := by positivity
    rw [log_second (f := fun s : ℝ => 1 + Real.exp (2*s)) hp.ne'
      (Eventually.of_forall fun s => (hd s).differentiableAt) (hd t) h₂]
    constructor
    · congr 1
      ring
    · apply div_pos _ (sq_pos_of_pos hp)
      nlinarith [Real.exp_pos (2*t)]
