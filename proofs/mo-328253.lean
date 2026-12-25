import OMAStatements.S_mo_328253
import Mathlib

open OMA.S_mo_328253

private lemma lap2_log_const_add (C x y : ℝ) (hpos : 0 < C + x ^ 2 + y ^ 2) :
    lap2 (fun a b => Real.log (C + a ^ 2 + b ^ 2)) x y =
      4 * C / (C + x ^ 2 + y ^ 2) ^ 2 := by
  have hd_x : ∀ a b : ℝ, 0 < C + a ^ 2 + b ^ 2 →
      HasDerivAt (fun t : ℝ => Real.log (C + t ^ 2 + b ^ 2)) (2 * a / (C + a ^ 2 + b ^ 2)) a :=
    fun a b hab => by
      have hin : HasDerivAt (fun t : ℝ => C + t ^ 2 + b ^ 2) (2 * a) a := by
        simpa using ((hasDerivAt_pow 2 a).const_add C).add_const (b ^ 2)
      have h := hin.log hab.ne'
      rwa [show 2 * a / (C + a ^ 2 + b ^ 2) = 2 * a / (C + a ^ 2 + b ^ 2) from rfl] at h
  have hxx : deriv (fun s => deriv (fun t => Real.log (C + t ^ 2 + y ^ 2)) s) x =
      (2 * (C + x ^ 2 + y ^ 2) - 4 * x ^ 2) / (C + x ^ 2 + y ^ 2) ^ 2 := by
    have hopen : IsOpen {s : ℝ | 0 < C + s ^ 2 + y ^ 2} :=
      isOpen_lt continuous_const ((continuous_const.add (continuous_pow 2)).add continuous_const)
    have hev : (fun s => deriv (fun t => Real.log (C + t ^ 2 + y ^ 2)) s) =ᶠ[nhds x]
        fun s => 2 * s / (C + s ^ 2 + y ^ 2) := by
      filter_upwards [hopen.mem_nhds hpos] with s hs
      exact (hd_x s y hs).deriv
    have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
    have hden : HasDerivAt (fun s : ℝ => C + s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add C).add_const (y ^ 2)
    rw [hev.deriv_eq, (hnum.fun_div hden hpos.ne').deriv]; ring
  have hyy : deriv (fun s => deriv (fun t => Real.log (C + x ^ 2 + t ^ 2)) s) y =
      (2 * (C + x ^ 2 + y ^ 2) - 4 * y ^ 2) / (C + x ^ 2 + y ^ 2) ^ 2 := by
    have hopen : IsOpen {s : ℝ | 0 < C + s ^ 2 + x ^ 2} :=
      isOpen_lt continuous_const ((continuous_const.add (continuous_pow 2)).add continuous_const)
    have hev : (fun s => deriv (fun t => Real.log (C + x ^ 2 + t ^ 2)) s) =ᶠ[nhds y]
        fun s => 2 * s / (C + s ^ 2 + x ^ 2) := by
      filter_upwards [hopen.mem_nhds (by linarith : 0 < C + y ^ 2 + x ^ 2)] with s hs
      have hfn : (fun t => Real.log (C + x ^ 2 + t ^ 2)) = fun t => Real.log (C + t ^ 2 + x ^ 2) :=
        funext fun t => by congr 1; ring
      rw [hfn]; exact (hd_x s x hs).deriv
    have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 y := by simpa using (hasDerivAt_id' y).const_mul 2
    have hden : HasDerivAt (fun s : ℝ => C + s ^ 2 + x ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add C).add_const (x ^ 2)
    rw [hev.deriv_eq, (hnum.fun_div hden (by linarith)).deriv]; ring
  unfold lap2; rw [hxx, hyy]; field_simp [hpos.ne']; ring

theorem OMA.solution : type_of% @OMA.S_mo_328253.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Harmonicity of log(x^2 + y^2) away from 0
    intro x y hne
    have hpos : 0 < (0 : ℝ) + x ^ 2 + y ^ 2 := by
      have hnn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
      linarith [lt_of_le_of_ne hnn (Ne.symm hne)]
    have h := lap2_log_const_add 0 x y hpos
    simpa using h
  · -- (2) Flat-cone Kähler potential metric and Ricci-flatness
    intro α x y hα hr
    dsimp only
    have hg_all : ∀ a b : ℝ, 0 < a ^ 2 + b ^ 2 →
        lap2 (conePot α) a b / 4 = (a ^ 2 + b ^ 2) ^ (α - 1) / 4 := fun a b hab => by
      have hd_x : ∀ p q : ℝ, 0 < p ^ 2 + q ^ 2 →
          HasDerivAt (fun t : ℝ => conePot α t q) (p * (p ^ 2 + q ^ 2) ^ (α - 1) / (2 * α)) p :=
        fun p q hpq => by
          unfold conePot
          have hin : HasDerivAt (fun t : ℝ => t ^ 2 + q ^ 2) (2 * p) p := by
            simpa using (hasDerivAt_pow 2 p).add_const (q ^ 2)
          have hrp := (hin.rpow_const (p := α) (Or.inl hpq.ne')).div_const (4 * α ^ 2)
          have hval : 2 * p * α * (p ^ 2 + q ^ 2) ^ (α - 1) / (4 * α ^ 2) =
              p * (p ^ 2 + q ^ 2) ^ (α - 1) / (2 * α) := by field_simp [hα.ne']; ring
          rwa [hval] at hrp
      have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + b ^ 2} :=
        isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
      have hev_x : (fun s => deriv (fun t => conePot α t b) s) =ᶠ[nhds a]
          fun s => s * (s ^ 2 + b ^ 2) ^ (α - 1) / (2 * α) := by
        filter_upwards [hopen.mem_nhds hab] with s hs; exact (hd_x s b hs).deriv
      have hd2_x : deriv (fun s => deriv (fun t => conePot α t b) s) a =
          ((a ^ 2 + b ^ 2) ^ (α - 1) + 2 * (α - 1) * a ^ 2 * (a ^ 2 + b ^ 2) ^ (α - 2)) / (2 * α) := by
        have hin : HasDerivAt (fun s : ℝ => s ^ 2 + b ^ 2) (2 * a) a := by
          simpa using (hasDerivAt_pow 2 a).add_const (b ^ 2)
        have hp := ((hasDerivAt_id' a).fun_mul (hin.rpow_const (p := α - 1) (Or.inl hab.ne'))).div_const (2 * α)
        rw [hev_x.deriv_eq, hp.deriv]
        have hsub : α - 1 - 1 = α - 2 := by ring
        rw [hsub]; field_simp [hα.ne']
      have hopen_y : IsOpen {s : ℝ | 0 < s ^ 2 + a ^ 2} :=
        isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
      have hev_y : (fun s => deriv (fun t => conePot α a t) s) =ᶠ[nhds b]
          fun s => s * (s ^ 2 + a ^ 2) ^ (α - 1) / (2 * α) := by
        filter_upwards [hopen_y.mem_nhds (by linarith : 0 < b ^ 2 + a ^ 2)] with s hs
        have hfn : (fun t => conePot α a t) = fun t => conePot α t a :=
          funext fun t => by unfold conePot; congr 2; ring
        rw [hfn]; exact (hd_x s a hs).deriv
      have hd2_y : deriv (fun s => deriv (fun t => conePot α a t) s) b =
          ((a ^ 2 + b ^ 2) ^ (α - 1) + 2 * (α - 1) * b ^ 2 * (a ^ 2 + b ^ 2) ^ (α - 2)) / (2 * α) := by
        have hin : HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2) (2 * b) b := by
          simpa using (hasDerivAt_pow 2 b).add_const (a ^ 2)
        have hp := ((hasDerivAt_id' b).fun_mul (hin.rpow_const (p := α - 1) (Or.inl (by linarith : b ^ 2 + a ^ 2 ≠ 0)))).div_const (2 * α)
        rw [hev_y.deriv_eq, hp.deriv]
        have hsub : α - 1 - 1 = α - 2 := by ring
        rw [hsub, show b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 by ring]; field_simp [hα.ne']
      unfold lap2; rw [hd2_x, hd2_y]
      have hpow : (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) ^ (α - 2) = (a ^ 2 + b ^ 2) ^ (α - 1) := by
        calc (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) ^ (α - 2)
            = (a ^ 2 + b ^ 2) ^ (1 : ℝ) * (a ^ 2 + b ^ 2) ^ (α - 2) := by rw [Real.rpow_one]
          _ = (a ^ 2 + b ^ 2) ^ (1 + (α - 2)) := (Real.rpow_add hab _ _).symm
          _ = (a ^ 2 + b ^ 2) ^ (α - 1) := by ring_nf
      field_simp [hα.ne']
      linear_combination 2 * (α - 1) * hpow
    have hric : lap2 (fun a b => Real.log (lap2 (conePot α) a b / 4)) x y = 0 := by
      have hev_fn : ∀ a b : ℝ, 0 < a ^ 2 + b ^ 2 →
          Real.log (lap2 (conePot α) a b / 4) = (α - 1) * Real.log (a ^ 2 + b ^ 2) - Real.log 4 :=
        fun a b hab => by
          rw [hg_all a b hab, Real.log_div (Real.rpow_pos_of_pos hab _).ne' (by norm_num),
            Real.log_rpow hab]
      have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2} :=
        isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      have hev_x : (fun s => deriv (fun t => Real.log (lap2 (conePot α) t y / 4)) s) =ᶠ[nhds x]
          fun s => (α - 1) * deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s := by
        have hox : IsOpen {s : ℝ | 0 < s ^ 2 + y ^ 2} :=
          isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
        filter_upwards [hox.mem_nhds hr] with s hs
        have hfev : (fun t => Real.log (lap2 (conePot α) t y / 4)) =ᶠ[nhds s]
            fun t => (α - 1) * Real.log (t ^ 2 + y ^ 2) - Real.log 4 := by
          filter_upwards [hox.mem_nhds hs] with t ht; exact hev_fn t y ht
        rw [hfev.deriv_eq, deriv_sub_const, deriv_const_mul]
        have hin : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s).add_const (y ^ 2)
        exact (hin.log hs.ne').differentiableAt
      have hev_y : (fun s => deriv (fun t => Real.log (lap2 (conePot α) x t / 4)) s) =ᶠ[nhds y]
          fun s => (α - 1) * deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s := by
        have hoy : IsOpen {s : ℝ | 0 < x ^ 2 + s ^ 2} :=
          isOpen_lt continuous_const (continuous_const.add (continuous_pow 2))
        filter_upwards [hoy.mem_nhds hr] with s hs
        have hfev : (fun t => Real.log (lap2 (conePot α) x t / 4)) =ᶠ[nhds s]
            fun t => (α - 1) * Real.log (x ^ 2 + t ^ 2) - Real.log 4 := by
          filter_upwards [hoy.mem_nhds hs] with t ht; exact hev_fn x t ht
        rw [hfev.deriv_eq, deriv_sub_const, deriv_const_mul]
        have hin : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s).const_add (x ^ 2)
        exact (hin.log hs.ne').differentiableAt
      change deriv (fun s => deriv (fun t => Real.log (lap2 (conePot α) t y / 4)) s) x +
          deriv (fun s => deriv (fun t => Real.log (lap2 (conePot α) x t / 4)) s) y = 0
      rw [hev_x.deriv_eq, hev_y.deriv_eq]
      have hd_log_x : DifferentiableAt ℝ (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) x := by
        have hox : IsOpen {s : ℝ | 0 < s ^ 2 + y ^ 2} :=
          isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
        have hev : (fun s => deriv (fun t => Real.log (t ^ 2 + y ^ 2)) s) =ᶠ[nhds x]
            fun s => 2 * s / (s ^ 2 + y ^ 2) := by
          filter_upwards [hox.mem_nhds hr] with s hs
          have h := (by simpa using (hasDerivAt_pow 2 s).add_const (y ^ 2) :
            HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * s) s).log hs.ne'
          rw [h.deriv]
        have hnum : DifferentiableAt ℝ (fun s : ℝ => 2 * s) x := differentiableAt_id.const_mul 2
        have hden : DifferentiableAt ℝ (fun s : ℝ => s ^ 2 + y ^ 2) x :=
          (differentiableAt_pow 2).add_const (y ^ 2)
        exact (hnum.div hden hr.ne').congr_of_eventuallyEq hev
      have hd_log_y : DifferentiableAt ℝ (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) y := by
        have hoy : IsOpen {s : ℝ | 0 < x ^ 2 + s ^ 2} :=
          isOpen_lt continuous_const (continuous_const.add (continuous_pow 2))
        have hev : (fun s => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) s) =ᶠ[nhds y]
            fun s => 2 * s / (x ^ 2 + s ^ 2) := by
          filter_upwards [hoy.mem_nhds hr] with s hs
          have h := (by simpa using (hasDerivAt_pow 2 s).const_add (x ^ 2) :
            HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * s) s).log hs.ne'
          rw [h.deriv]
        have hnum : DifferentiableAt ℝ (fun s : ℝ => 2 * s) y := differentiableAt_id.const_mul 2
        have hden : DifferentiableAt ℝ (fun s : ℝ => x ^ 2 + s ^ 2) y :=
          (differentiableAt_pow 2).const_add (x ^ 2)
        exact (hnum.div hden hr.ne').congr_of_eventuallyEq hev
      rw [deriv_const_mul _ hd_log_x, deriv_const_mul _ hd_log_y, ← mul_add]
      have h0 := lap2_log_const_add 0 x y (by linarith)
      simp only [zero_add, mul_zero, zero_div] at h0
      unfold lap2 at h0; rw [h0, mul_zero]
    exact ⟨hg_all x y hr, hric⟩
  · -- (3) Fubini-Study Kähler metric and positive Ricci curvature
    intro x y
    dsimp only
    have hg_all : ∀ a b : ℝ, lap2 fsPot a b / 4 = 1 / (1 + a ^ 2 + b ^ 2) ^ 2 := fun a b => by
      have h := lap2_log_const_add 1 a b (by positivity)
      change lap2 (fun p q => Real.log (1 + p ^ 2 + q ^ 2)) a b / 4 = 1 / (1 + a ^ 2 + b ^ 2) ^ 2
      rw [h]; ring
    have hlog_eq : (fun a b => Real.log (lap2 fsPot a b / 4)) =
        fun a b => -2 * Real.log (1 + a ^ 2 + b ^ 2) := by
      ext a b; rw [hg_all a b, one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    have hlap : lap2 (fun a b => Real.log (lap2 fsPot a b / 4)) x y =
        -2 * lap2 (fun a b => Real.log (1 + a ^ 2 + b ^ 2)) x y := by
      rw [hlog_eq]
      unfold lap2
      have hdx : ∀ s : ℝ, deriv (fun t => -2 * Real.log (1 + t ^ 2 + y ^ 2)) s =
          -2 * deriv (fun t => Real.log (1 + t ^ 2 + y ^ 2)) s := fun s =>
        deriv_const_mul (-2)
          ((by simpa using ((hasDerivAt_pow 2 s).const_add 1).add_const (y ^ 2) :
            HasDerivAt (fun t : ℝ => 1 + t ^ 2 + y ^ 2) (2 * s) s).log (by positivity)).differentiableAt
      have hdy : ∀ s : ℝ, deriv (fun t => -2 * Real.log (1 + x ^ 2 + t ^ 2)) s =
          -2 * deriv (fun t => Real.log (1 + x ^ 2 + t ^ 2)) s := fun s =>
        deriv_const_mul (-2)
          ((by simpa using (hasDerivAt_pow 2 s).const_add (1 + x ^ 2) :
            HasDerivAt (fun t : ℝ => 1 + x ^ 2 + t ^ 2) (2 * s) s).log (by positivity)).differentiableAt
      simp_rw [hdx, hdy]
      have hd1 : DifferentiableAt ℝ (fun s => deriv (fun t => Real.log (1 + t ^ 2 + y ^ 2)) s) x := by
        have hfn : (fun s => deriv (fun t => Real.log (1 + t ^ 2 + y ^ 2)) s) =
            fun s => 2 * s / (1 + s ^ 2 + y ^ 2) := funext fun s =>
          ((by simpa using ((hasDerivAt_pow 2 s).const_add 1).add_const (y ^ 2) :
            HasDerivAt (fun t : ℝ => 1 + t ^ 2 + y ^ 2) (2 * s) s).log (by positivity)).deriv
        rw [hfn]
        exact (differentiableAt_id.const_mul 2).div
          (((differentiableAt_pow 2).const_add 1).add_const (y ^ 2)) (by positivity)
      have hd2 : DifferentiableAt ℝ (fun s => deriv (fun t => Real.log (1 + x ^ 2 + t ^ 2)) s) y := by
        have hfn : (fun s => deriv (fun t => Real.log (1 + x ^ 2 + t ^ 2)) s) =
            fun s => 2 * s / (1 + x ^ 2 + s ^ 2) := funext fun s =>
          ((by simpa using (hasDerivAt_pow 2 s).const_add (1 + x ^ 2) :
            HasDerivAt (fun t : ℝ => 1 + x ^ 2 + t ^ 2) (2 * s) s).log (by positivity)).deriv
        rw [hfn]
        exact (differentiableAt_id.const_mul 2).div
          ((differentiableAt_pow 2).const_add (1 + x ^ 2)) (by positivity)
      rw [deriv_const_mul (-2) hd1, deriv_const_mul (-2) hd2]; ring
    have hric : -(lap2 (fun a b => Real.log (lap2 fsPot a b / 4)) x y) / 2 =
        4 * (lap2 fsPot x y / 4) := by
      rw [hlap, lap2_log_const_add 1 x y (by positivity), hg_all x y]; ring
    have hpos : 0 < 4 * (lap2 fsPot x y / 4) := by rw [hg_all x y]; positivity
    exact ⟨hg_all x y, hric, hpos⟩
  · -- (4) Boltzmann expectation covariance derivative identity
    intro m O S dS t₀ hm hS
    have hZ_pos : 0 < ∑ i : Fin m, Real.exp (-S t₀ i) :=
      Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hnum_d : HasDerivAt (fun t => ∑ i : Fin m, O i * Real.exp (-S t i))
        (-(∑ i : Fin m, O i * dS i * Real.exp (-S t₀ i))) t₀ := by
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((hS i).fun_neg.exp).const_mul (O i)
      have hval : (∑ i : Fin m, O i * (Real.exp (-S t₀ i) * -dS i)) =
          -(∑ i : Fin m, O i * dS i * Real.exp (-S t₀ i)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rwa [hval] at hs
    have hden_d : HasDerivAt (fun t => ∑ i : Fin m, Real.exp (-S t i))
        (-(∑ i : Fin m, dS i * Real.exp (-S t₀ i))) t₀ := by
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hS i).fun_neg.exp
      have hval : (∑ i : Fin m, Real.exp (-S t₀ i) * -dS i) =
          -(∑ i : Fin m, dS i * Real.exp (-S t₀ i)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rwa [hval] at hs
    have hq := hnum_d.fun_div hden_d hZ_pos.ne'
    unfold boltzExp
    have hval : (-(∑ i : Fin m, O i * dS i * Real.exp (-S t₀ i)) * (∑ i : Fin m, Real.exp (-S t₀ i)) -
        (∑ i : Fin m, O i * Real.exp (-S t₀ i)) * (-(∑ i : Fin m, dS i * Real.exp (-S t₀ i)))) /
        (∑ i : Fin m, Real.exp (-S t₀ i)) ^ 2 =
        -((∑ i : Fin m, O i * dS i * Real.exp (-S t₀ i)) / (∑ i : Fin m, Real.exp (-S t₀ i)) -
          (∑ i : Fin m, O i * Real.exp (-S t₀ i)) / (∑ i : Fin m, Real.exp (-S t₀ i)) *
          ((∑ i : Fin m, dS i * Real.exp (-S t₀ i)) / (∑ i : Fin m, Real.exp (-S t₀ i)))) := by
      field_simp [hZ_pos.ne']; ring
    rwa [hval] at hq
