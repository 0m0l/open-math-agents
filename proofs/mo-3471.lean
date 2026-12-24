import OMAStatements.S_mo_3471
import Mathlib

open Filter

namespace L3471

noncomputable section

/-- Cubic of the Lienard transformation. -/
def F (u : ℝ) : ℝ := u ^ 3 / 3 - u

/-- `y` solves the Van der Pol equation with parameter `g` (C^2, equation everywhere). -/
def Sol (g : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ t : ℝ, deriv (deriv y) t + y t = g * deriv y t * (1 - y t ^ 2)

/-- Lienard variable `w = y' / g + F y`. -/
def W (g : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ := deriv y t / g + F (y t)

/-- Slow clock: `K' = 1/g + y'^2/(g y^2)` wherever `y > 0`. -/
def K (g : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  OMA.S_mo_3471.branchTime (y t) - deriv y t / (g * y t)

/-- A symmetric half-turn: upward zero at 0, positive on (0,s), downward zero at s with
opposite slope. -/
def HalfTurn (g : ℝ) (y : ℝ → ℝ) (s : ℝ) : Prop :=
  Sol g y ∧ y 0 = 0 ∧ 0 < deriv y 0 ∧ 0 < s ∧ y s = 0 ∧
    (∀ t ∈ Set.Ioo 0 s, 0 < y t) ∧ deriv y s = -deriv y 0

/-! Part I: ODE facts and the structure of the cycle -/

namespace basic

theorem sol_diff {g : ℝ} {y : ℝ → ℝ} (hy : Sol g y) :
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Continuous (deriv (deriv y)) := by
  have h2 : ContDiff ℝ (1 + 1) y := by rw [one_add_one_eq_two]; exact hy.1
  have h3 := (contDiff_succ_iff_deriv.mp h2)
  have h4 : ContDiff ℝ (0 + 1) (deriv y) := by rw [zero_add]; exact h3.2.2
  have h5 := contDiff_succ_iff_deriv.mp h4
  exact ⟨h3.1, h5.1, h5.2.2.continuous⟩

theorem sol_shift {g : ℝ} {y : ℝ → ℝ} (hy : Sol g y) (c : ℝ) :
    Sol g (fun t => y (t + c)) := by
  obtain ⟨hd1, hd2, -⟩ := sol_diff hy
  have e1 : deriv (fun t => y (t + c)) = fun t => deriv y (t + c) := by
    funext t; exact deriv_comp_add_const _ _ _
  have e2 : deriv (deriv (fun t => y (t + c))) = fun t => deriv (deriv y) (t + c) := by
    rw [e1]; funext t; exact deriv_comp_add_const _ _ _
  refine ⟨hy.1.comp (by fun_prop), fun t => ?_⟩
  rw [e2, e1]
  exact hy.2 (t + c)

theorem sol_neg {g : ℝ} {y : ℝ → ℝ} (hy : Sol g y) :
    Sol g (fun t => -y t) := by
  have e1 : deriv (fun t => -y t) = fun t => -deriv y t := by
    funext t; exact deriv.neg
  have e2 : deriv (deriv (fun t => -y t)) = fun t => -deriv (deriv y) t := by
    rw [e1]; funext t; exact deriv.neg
  refine ⟨hy.1.neg, fun t => ?_⟩
  rw [e2, e1]
  have := hy.2 t
  linear_combination -this

theorem sol_basic_aux {g : ℝ} {y : ℝ → ℝ} (hg : 0 < g) (hy : Sol g y) :
    Continuous y ∧ Continuous (deriv y) ∧
    (∀ t, HasDerivAt y (deriv y t) t) ∧
    (∀ t, HasDerivAt (deriv y) (deriv (deriv y) t) t) ∧
    (∀ t, HasDerivAt (W g y) (-(y t) / g) t) ∧
    (∀ c : ℝ, Sol g (fun t => y (t + c)) ∧ Sol g (fun t => -y (t + c))) ∧
    (∀ a b : ℝ, (∀ t ∈ Set.Ioo a b, 0 < y t) → StrictAntiOn (W g y) (Set.Icc a b)) := by
  obtain ⟨hd1, hd2, -⟩ := basic.sol_diff hy
  have hW : ∀ t, HasDerivAt (W g y) (-(y t) / g) t := by
    intro t
    have h1 := (hd2 t).hasDerivAt.div_const g
    have h2 : HasDerivAt (fun t => F (y t)) ((y t) ^ 2 * deriv y t - deriv y t) t := by
      have := (((hd1 t).hasDerivAt.pow 3).div_const 3).sub (hd1 t).hasDerivAt
      exact HasDerivAt.congr_deriv (f := fun t => F (y t)) this (by push_cast; ring)
    have h3 := h1.add h2
    refine HasDerivAt.congr_deriv (f := W g y) h3 ?_
    have e : deriv (deriv y) t = -y t + g * deriv y t * (1 - y t ^ 2) := by linarith [hy.2 t]
    rw [e]
    field_simp
    ring
  have hWc : Continuous (W g y) := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  refine ⟨hd1.continuous, hd2.continuous, fun t => (hd1 t).hasDerivAt,
    fun t => (hd2 t).hasDerivAt, hW, fun c => ⟨basic.sol_shift hy c,
      basic.sol_neg (basic.sol_shift hy c)⟩, fun a b hpos => ?_⟩
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) hWc.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(hW t).deriv]
  have := hpos t ht
  exact div_neg_of_neg_of_pos (by linarith) hg

end basic

/-- L01: basic calculus facts for solutions, shifts/reflections, Lienard derivative,
strict decrease of `W` where `y > 0`. -/
theorem sol_basic {g : ℝ} {y : ℝ → ℝ} (hg : 0 < g) (hy : Sol g y) :
    Continuous y ∧ Continuous (deriv y) ∧
    (∀ t, HasDerivAt y (deriv y t) t) ∧
    (∀ t, HasDerivAt (deriv y) (deriv (deriv y) t) t) ∧
    (∀ t, HasDerivAt (W g y) (-(y t) / g) t) ∧
    (∀ c : ℝ, Sol g (fun t => y (t + c)) ∧ Sol g (fun t => -y (t + c))) ∧
    (∀ a b : ℝ, (∀ t ∈ Set.Ioo a b, 0 < y t) → StrictAntiOn (W g y) (Set.Icc a b)) := by
  exact basic.sol_basic_aux hg hy

namespace uniq

/-- First-order Van der Pol vector field on the phase plane. -/
def vf (g : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -p.1 + g * p.2 * (1 - p.1 ^ 2))

theorem diffs {g : ℝ} {y : ℝ → ℝ} (hy : Sol g y) :
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) := by
  have h2 : ContDiff ℝ (1 + 1) y := by
    have e : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
    rw [e]; exact hy.1
  rw [contDiff_succ_iff_deriv] at h2
  exact ⟨h2.1, h2.2.2.differentiable one_ne_zero⟩

theorem state_hasDeriv {g : ℝ} {y : ℝ → ℝ} (hy : Sol g y) (t : ℝ) :
    HasDerivAt (fun t => (y t, deriv y t)) (vf g (y t, deriv y t)) t := by
  obtain ⟨h1, h2⟩ := diffs hy
  have e : vf g (y t, deriv y t) = (deriv y t, deriv (deriv y) t) := by
    simp only [vf, Prod.mk.injEq]
    exact ⟨trivial, by linarith [hy.2 t]⟩
  rw [e]
  exact (h1 t).hasDerivAt.prodMk (h2 t).hasDerivAt

theorem lip (g R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (1 + |g| + 3 * |g| * R ^ 2)) (vf g)
      (Metric.closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [Metric.mem_closedBall, dist_zero_right] at hp hq
  have hp1 : |p.1| ≤ R := le_trans (norm_fst_le p) hp
  have hq1 : |q.1| ≤ R := le_trans (norm_fst_le q) hq
  have hq2 : |q.2| ≤ R := le_trans (norm_snd_le q) hq
  have hg0 : 0 ≤ |g| := abs_nonneg g
  rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq, Prod.dist_eq]
  simp only [vf, Real.dist_eq]
  have hD1 : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have hD2 : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  set D := max |p.1 - q.1| |p.2 - q.2| with hD
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) hD1
  have hKD : D ≤ (1 + |g| + 3 * |g| * R ^ 2) * D := by
    have : 0 ≤ (|g| + 3 * |g| * R ^ 2) * D := by positivity
    nlinarith
  apply max_le (le_trans hD2 hKD)
  have e : -p.1 + g * p.2 * (1 - p.1 ^ 2) - (-q.1 + g * q.2 * (1 - q.1 ^ 2)) =
      -(p.1 - q.1) + g * (p.2 - q.2) - g * ((p.2 - q.2) * p.1 ^ 2) -
        g * (q.2 * (p.1 - q.1) * (p.1 + q.1)) := by ring
  rw [e]
  have t1 : |-(p.1 - q.1)| ≤ D := by rw [abs_neg]; exact hD1
  have t2 : |g * (p.2 - q.2)| ≤ |g| * D := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hD2 hg0
  have t3 : |g * ((p.2 - q.2) * p.1 ^ 2)| ≤ |g| * (D * R ^ 2) := by
    rw [abs_mul, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hD2 (pow_le_pow_left₀ (abs_nonneg _) hp1 2) (by positivity) hD0) hg0
  have t4 : |g * (q.2 * (p.1 - q.1) * (p.1 + q.1))| ≤ |g| * (R * D * (2 * R)) := by
    rw [abs_mul, abs_mul, abs_mul]
    have h5 : |p.1 + q.1| ≤ 2 * R := by
      have := abs_add_le p.1 q.1; linarith
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hq2 hD1 (abs_nonneg _) hR) h5 (abs_nonneg _) (by positivity)) hg0
  have a1 := abs_le.mp t1
  have a2 := abs_le.mp t2
  have a3 := abs_le.mp t3
  have a4 := abs_le.mp t4
  rw [abs_le]
  constructor <;> nlinarith

end uniq

/-- L02: uniqueness for the second-order equation. -/
theorem sol_unique {g : ℝ} {y z : ℝ → ℝ} (hy : Sol g y) (hz : Sol g z) (a : ℝ)
    (h0 : y a = z a) (h1 : deriv y a = deriv z a) : y = z := by
  funext t
  obtain ⟨hy1, hy2⟩ := uniq.diffs hy
  obtain ⟨hz1, hz2⟩ := uniq.diffs hz
  have hcy : Continuous (fun t => (y t, deriv y t)) := hy1.continuous.prodMk hy2.continuous
  have hcz : Continuous (fun t => (z t, deriv z t)) := hz1.continuous.prodMk hz2.continuous
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := min a t - 1) (b := max a t + 1)).exists_bound_of_continuousOn
    hcy.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := min a t - 1) (b := max a t + 1)).exists_bound_of_continuousOn
    hcz.continuousOn
  have hR : (0 : ℝ) ≤ max (max C1 C2) 0 := le_max_right _ _
  have ha : a ∈ Set.Ioo (min a t - 1) (max a t + 1) :=
    ⟨by linarith [min_le_left a t], by linarith [le_max_left a t]⟩
  have key := ODE_solution_unique_of_mem_Icc (v := fun _ => uniq.vf g)
    (s := fun _ => Metric.closedBall (0 : ℝ × ℝ) (max (max C1 C2) 0))
    (fun _ _ => uniq.lip g _ hR) ha hcy.continuousOn
    (fun t _ => uniq.state_hasDeriv hy t)
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hC1 t (Set.Ioo_subset_Icc_self ht))
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    hcz.continuousOn
    (fun t _ => uniq.state_hasDeriv hz t)
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hC2 t (Set.Ioo_subset_Icc_self ht))
        (le_trans (le_max_right _ _) (le_max_left _ _)))
    (by simp only [h0, h1])
  have ht : t ∈ Set.Icc (min a t - 1) (max a t + 1) :=
    ⟨by linarith [min_le_right a t], by linarith [le_max_right a t]⟩
  exact congrArg Prod.fst (key ht)

/-- L03: first zero after an upward zero, with negative slope there. -/
theorem first_zero {g : ℝ} {y : ℝ → ℝ} (hg : 0 < g) (hy : Sol g y) (h0 : y 0 = 0)
    (h1 : 0 < deriv y 0) (hex : ∃ t, 0 < t ∧ y t = 0) :
    ∃ s, 0 < s ∧ y s = 0 ∧ (∀ t ∈ Set.Ioo 0 s, 0 < y t) ∧ deriv y s < 0 := by
  obtain ⟨hyc, hdc, hyd, -, -, -, -⟩ := sol_basic hg hy
  -- positivity just after 0
  obtain ⟨ε, hε, hεpos⟩ : ∃ ε > 0, ∀ t ∈ Set.Ioc 0 ε, 0 < y t := by
    have hev : ∀ᶠ t in nhds (0 : ℝ), 0 < deriv y t := (hdc.tendsto 0).eventually (lt_mem_nhds h1)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ / 2, by linarith, fun t ht => ?_⟩
    have hmono : StrictMonoOn y (Set.Icc 0 (δ / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) hyc.continuousOn
      intro u hu
      rw [interior_Icc] at hu
      apply hball
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have := hmono ⟨le_refl 0, by linarith⟩ ⟨ht.1.le, ht.2⟩ ht.1
    rwa [h0] at this
  set S : Set ℝ := {t | ε ≤ t ∧ y t = 0} with hS
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hyt⟩ := hex
    refine ⟨t, ?_, hyt⟩
    by_contra hlt
    have := hεpos t ⟨ht, (not_le.mp hlt).le⟩
    linarith
  have hSc : IsClosed S := (isClosed_le continuous_const continuous_id).inter
    (isClosed_eq hyc continuous_const)
  have hSb : BddBelow S := ⟨ε, fun t ht => ht.1⟩
  set s := sInf S with hs
  have hsS : s ∈ S := hSc.csInf_mem hSne hSb
  have hspos : 0 < s := lt_of_lt_of_le hε hsS.1
  have hpos : ∀ t ∈ Set.Ioo 0 s, 0 < y t := by
    intro t ht
    rcases le_or_gt t ε with hte | hte
    · exact hεpos t ⟨ht.1, hte⟩
    · by_contra hneg
      replace hneg := not_lt.mp hneg
      have hyε : 0 < y ε := hεpos ε ⟨hε, le_refl ε⟩
      obtain ⟨u, hu, hyu⟩ := intermediate_value_Icc' hte.le hyc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (y t) (y ε) from ⟨hneg, hyε.le⟩)
      have : s ≤ u := csInf_le hSb ⟨hu.1, hyu⟩
      linarith [hu.2, ht.2]
  refine ⟨s, hspos, hsS.2, hpos, ?_⟩
  rcases lt_trichotomy (deriv y s) 0 with hneg | hzero | hposd
  · exact hneg
  · exfalso
    have hz : Sol g (fun _ : ℝ => (0 : ℝ)) := ⟨contDiff_const, fun t => by simp⟩
    have := sol_unique hy hz s hsS.2 (by rw [hzero]; simp)
    rw [this] at h1
    simp at h1
  · exfalso
    have hev : ∀ᶠ t in nhds s, 0 < deriv y t := (hdc.tendsto s).eventually (lt_mem_nhds hposd)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set a := s - min (δ / 2) (s / 2) with ha
    have hamin1 : min (δ / 2) (s / 2) ≤ δ / 2 := min_le_left _ _
    have hamin2 : min (δ / 2) (s / 2) ≤ s / 2 := min_le_right _ _
    have hamin3 : 0 < min (δ / 2) (s / 2) := lt_min (by linarith) (by linarith)
    have hmono : StrictMonoOn y (Set.Icc a s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a s) hyc.continuousOn
      intro u hu
      rw [interior_Icc] at hu
      apply hball
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have h1' := hmono ⟨le_refl a, by linarith⟩ ⟨by linarith, le_refl s⟩ (by linarith)
    rw [hsS.2] at h1'
    have := hpos a ⟨by linarith, by linarith⟩
    linarith

namespace halfturn_mono

theorem inv_exists {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hf : ContinuousOn f (Set.Icc p q))
    (hanti : StrictAntiOn f (Set.Icc p q)) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ ∀ v ∈ Set.Icc (f q) (f p), σ v ∈ Set.Icc p q ∧ f (σ v) = v := by
  have hsurj : ∀ v ∈ Set.Icc (f q) (f p), ∃ t ∈ Set.Icc p q, f t = v :=
    fun v hv => intermediate_value_Icc' hpq hf hv
  choose! σ0 hσ0 hfσ0 using hsurj
  have hpI : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
  have hqI : q ∈ Set.Icc p q := ⟨hpq, le_rfl⟩
  have hfqp : f q ≤ f p := hanti.antitoneOn hpI hqI hpq
  set cl : ℝ → ℝ := fun v => max (f q) (min v (f p)) with hcl_def
  have hcl : ∀ v, cl v ∈ Set.Icc (f q) (f p) := fun v =>
    ⟨le_max_left _ _, max_le hfqp (min_le_right _ _)⟩
  have hcl_id : ∀ v ∈ Set.Icc (f q) (f p), cl v = v := fun v hv => by
    simp only [hcl_def]
    rw [min_eq_left hv.2, max_eq_right hv.1]
  have hcl_mono : Monotone cl := fun v w hvw => max_le_max le_rfl (min_le_min hvw le_rfl)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hinj : ∀ t ∈ Set.Icc p q, σ0 (f t) = t := fun t ht => by
    have hv : f t ∈ Set.Icc (f q) (f p) :=
      ⟨hanti.antitoneOn ht hqI ht.2, hanti.antitoneOn hpI ht ht.1⟩
    exact hanti.injOn (hσ0 _ hv) ht (hfσ0 _ hv)
  set σ : ℝ → ℝ := fun v => σ0 (cl v) with hσ_def
  have hσanti : Antitone σ := by
    intro v w hvw
    simp only [hσ_def]
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hanti (hσ0 _ (hcl v)) (hσ0 _ (hcl w)) hlt
    rw [hfσ0 _ (hcl v), hfσ0 _ (hcl w)] at h1
    exact absurd (hcl_mono hvw) (not_le.mpr h1)
  set ψ : ℝ → ℝ := fun v => -σ v + (v - cl v) with hψ_def
  have hdmono : Monotone (fun v => v - cl v) := by
    intro v w hvw
    simp only [hcl_def, max_def, min_def]
    split_ifs <;> linarith
  have hψmono : Monotone ψ := fun v w hvw => by
    simp only [hψ_def]
    have := hσanti hvw
    have := hdmono hvw
    simp only at this
    linarith
  have hψsurj : Function.Surjective ψ := by
    intro w
    by_cases h1 : w ≤ -q
    · refine ⟨f q + (w + q), ?_⟩
      have hc : cl (f q + (w + q)) = f q := by
        simp only [hcl_def]
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      simp only [hψ_def, hσ_def, hc, hinj q hqI]
      ring
    by_cases h2 : -p ≤ w
    · refine ⟨f p + (w + p), ?_⟩
      have hc : cl (f p + (w + p)) = f p := by
        simp only [hcl_def]
        rw [min_eq_right (by linarith), max_eq_right hfqp]
      simp only [hψ_def, hσ_def, hc, hinj p hpI]
      ring
    · rw [not_le] at h1 h2
      have ht : -w ∈ Set.Icc p q := ⟨by linarith, by linarith⟩
      have hv : f (-w) ∈ Set.Icc (f q) (f p) :=
        ⟨hanti.antitoneOn ht hqI ht.2, hanti.antitoneOn hpI ht ht.1⟩
      refine ⟨f (-w), ?_⟩
      simp only [hψ_def, hσ_def, hcl_id _ hv, hinj _ ht]
      ring
  have hψc : Continuous ψ := hψmono.continuous_of_surjective hψsurj
  refine ⟨σ, ?_, fun v hv => ?_⟩
  · have : σ = fun v => (v - cl v) - ψ v := by
      funext v; simp only [hψ_def]; ring
    rw [this]
    exact (continuous_id.sub hcl_cont).sub hψc
  · simp only [hσ_def, hcl_id v hv]
    exact ⟨hσ0 v hv, hfσ0 v hv⟩


theorem deriv_nonpos_at_zero {z : ℝ → ℝ} {b z' : ℝ} (hd : HasDerivAt z z' b) (hb : 0 < b)
    (hzb : z b = 0) (hpos : ∀ t ∈ Set.Ioo 0 b, 0 < z t) : z' ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  have ht' : Tendsto (slope z b) (nhdsWithin b (Set.Iio b)) (nhds z') :=
    ht.mono_left (nhdsWithin_mono _ (fun t (htb : t < b) => ne_of_lt htb))
  have h1 : ∀ᶠ t in nhdsWithin b (Set.Iio b), 0 < slope z b t := ht' (Ioi_mem_nhds h)
  have h2 : ∀ᶠ t in nhdsWithin b (Set.Iio b), t ∈ Set.Ioo 0 b := Ioo_mem_nhdsLT hb
  obtain ⟨t, hs, htI⟩ := (h1.and h2).exists
  rw [slope_def_field, hzb, sub_zero] at hs
  have hzt := hpos t htI
  have htb : t - b < 0 := by linarith [htI.2]
  have : z t / (t - b) < 0 := div_neg_of_pos_of_neg hzt htb
  linarith

end halfturn_mono

/-- L04: the half-turn map is strictly increasing (orbits in the right half plane do not
cross). -/
theorem halfturn_mono {g : ℝ} {y z : ℝ → ℝ} (hg : 0 < g) (hy : Sol g y) (hz : Sol g z)
    (hy0 : y 0 = 0) (hz0 : z 0 = 0) (hyd : 0 < deriv y 0) (hlt : deriv y 0 < deriv z 0)
    {a b : ℝ} (ha : 0 < a) (hya : y a = 0) (hypos : ∀ t ∈ Set.Ioo 0 a, 0 < y t)
    (hb : 0 < b) (hzb : z b = 0) (hzpos : ∀ t ∈ Set.Ioo 0 b, 0 < z t) :
    deriv z b < deriv y a := by
  obtain ⟨hyc, -, hyD, -, hyW, hyshift, hyanti⟩ := sol_basic hg hy
  obtain ⟨hzc, -, hzD, -, hzW, -, hzanti⟩ := sol_basic hg hz
  have hF0 : F 0 = 0 := by simp [F]
  have hWy0 : W g y 0 = deriv y 0 / g := by simp [W, hy0, hF0]
  have hWya : W g y a = deriv y a / g := by simp [W, hya, hF0]
  have hWz0 : W g z 0 = deriv z 0 / g := by simp [W, hz0, hF0]
  have hWzb : W g z b = deriv z b / g := by simp [W, hzb, hF0]
  have hAy := hyanti 0 a hypos
  have hAz := hzanti 0 b hzpos
  have hWyc : Continuous (W g y) := continuous_iff_continuousAt.2 fun t => (hyW t).continuousAt
  have hWzc : Continuous (W g z) := continuous_iff_continuousAt.2 fun t => (hzW t).continuousAt
  have hzb' : deriv z b ≤ 0 := L3471.halfturn_mono.deriv_nonpos_at_zero (hzD b) hb hzb hzpos
  have h0a : (0 : ℝ) ∈ Set.Icc 0 a := ⟨le_rfl, ha.le⟩
  have haa : a ∈ Set.Icc 0 a := ⟨ha.le, le_rfl⟩
  have h0b : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb.le⟩
  have hbb : b ∈ Set.Icc 0 b := ⟨hb.le, le_rfl⟩
  have hya0 : deriv y a < deriv y 0 := by
    have := hAy h0a haa ha
    rw [hWya, hWy0] at this
    exact (div_lt_div_iff_of_pos_right hg).1 this
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨σy, hσyc, hσy⟩ := L3471.halfturn_mono.inv_exists ha.le hWyc.continuousOn hAy
  obtain ⟨σz, hσzc, hσz⟩ := L3471.halfturn_mono.inv_exists hb.le hWzc.continuousOn hAz
  have hlohi : W g z b < W g y 0 := by
    rw [hWzb, hWy0]
    exact (div_lt_div_iff_of_pos_right hg).2 (by linarith)
  have hJy : ∀ v ∈ Set.Icc (W g z b) (W g y 0), v ∈ Set.Icc (W g y a) (W g y 0) := by
    intro v hv
    refine ⟨le_trans ?_ hv.1, hv.2⟩
    rw [hWya, hWzb]
    exact div_le_div_of_nonneg_right hcon hg.le
  have hJz : ∀ v ∈ Set.Icc (W g z b) (W g y 0), v ∈ Set.Icc (W g z b) (W g z 0) := by
    intro v hv
    refine ⟨hv.1, le_trans hv.2 ?_⟩
    rw [hWz0, hWy0]
    exact div_le_div_of_nonneg_right hlt.le hg.le
  have hlo := hJz _ ⟨le_rfl, hlohi.le⟩
  have hhi := hJy _ ⟨hlohi.le, le_rfl⟩
  have hσz_lo : σz (W g z b) = b :=
    hAz.injOn (hσz _ hlo).1 hbb (hσz _ hlo).2
  have hσy_hi : σy (W g y 0) = 0 :=
    hAy.injOn (hσy _ hhi).1 h0a (hσy _ hhi).2
  have hynn : ∀ t ∈ Set.Icc 0 a, 0 ≤ y t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hy0]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', hya]
    exact (hypos t ⟨h, h'⟩).le
  set D : ℝ → ℝ := fun v => z (σz v) - y (σy v) with hD_def
  have hDc : Continuous D := (hzc.comp hσzc).sub (hyc.comp hσyc)
  have hDlo : D (W g z b) ≤ 0 := by
    simp only [hD_def, hσz_lo, hzb]
    linarith [hynn _ (hσy _ (hJy _ ⟨le_rfl, hlohi.le⟩)).1]
  have hDhi : 0 < D (W g y 0) := by
    simp only [hD_def, hσy_hi, hy0, sub_zero]
    obtain ⟨hI, hW⟩ := hσz _ (hJz _ ⟨hlohi.le, le_rfl⟩)
    apply hzpos
    refine ⟨lt_of_le_of_ne hI.1 ?_, lt_of_le_of_ne hI.2 ?_⟩
    · intro h
      rw [← h, hWz0, hWy0] at hW
      have := (div_left_inj' hg.ne').1 hW
      linarith
    · intro h
      rw [h] at hW
      linarith
  obtain ⟨v, hv, hDv⟩ := intermediate_value_Icc hlohi.le hDc.continuousOn ⟨hDlo, hDhi.le⟩
  obtain ⟨hτI, hτW⟩ := hσz v (hJz v hv)
  obtain ⟨htI, htW⟩ := hσy v (hJy v hv)
  set τ := σz v with hτ_def
  set t := σy v with ht_def
  have hzτ : z τ = y t := by
    have : z τ - y t = 0 := hDv
    linarith
  have hdτ : deriv z τ = deriv y t := by
    have h1 : W g z τ = W g y t := by rw [hτW, htW]
    simp only [W, hzτ] at h1
    have h2 : deriv z τ / g = deriv y t / g := by linarith
    exact (div_left_inj' hg.ne').1 h2
  set c := t - τ with hc_def
  have hshift := (hyshift c).1
  have heq : z = fun s => y (s + c) := by
    refine sol_unique hz hshift τ ?_ ?_
    · simp only [hc_def, add_sub_cancel, hzτ]
    · rw [deriv_comp_add_const, hc_def, add_sub_cancel, hdτ]
  have hzv : ∀ s, z s = y (s + c) := fun s => by rw [heq]
  have hzd : ∀ s, deriv z s = deriv y (s + c) := fun s => by
    rw [heq, deriv_comp_add_const]
  have hc1 : c ≤ a := by linarith [htI.2, hτI.1]
  have hc2 : -b ≤ c := by linarith [htI.1, hτI.2]
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rcases eq_or_lt_of_le hc2 with hc' | hc'
    · have := hzd b
      rw [← hc', add_neg_cancel] at this
      linarith
    · have := hzv (-c)
      rw [neg_add_cancel, hy0] at this
      have := hzpos (-c) ⟨by linarith, by linarith⟩
      linarith
  · have := hzd 0
    rw [hc, zero_add] at this
    linarith
  · rcases eq_or_lt_of_le hc1 with hc' | hc'
    · have := hzd 0
      rw [zero_add, hc'] at this
      linarith
    · have := hzv 0
      rw [zero_add, hz0] at this
      have := hypos c ⟨hc, hc'⟩
      linarith

namespace symmetric_of_periodic

theorem shift_refl {g : ℝ} {x : ℝ → ℝ} (hg : 0 < g) (hx : Sol g x) (σ c : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ y : ℝ → ℝ, Sol g y ∧ (∀ u, y u = σ * x (u + c)) ∧
      ∀ u, deriv y u = σ * deriv x (u + c) := by
  obtain ⟨-, -, hd, -, -, hsr, -⟩ := sol_basic hg hx
  rcases hσ with rfl | rfl
  · refine ⟨fun u => x (u + c), (hsr c).1, fun u => by simp, fun u => ?_⟩
    rw [((hd (u + c)).comp_add_const u c).deriv]
    simp
  · refine ⟨fun u => -x (u + c), (hsr c).2, fun u => by simp, fun u => ?_⟩
    exact (((hd (u + c)).comp_add_const u c).neg.deriv).trans (by ring)

theorem exists_sigma (d : ℝ) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * d = |d| := by
  rcases le_or_gt 0 d with h | h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩

theorem next_zero {g : ℝ} {x : ℝ → ℝ} {T : ℝ} (hg : 0 < g) (hx : Sol g x) (hT : 0 < T)
    (hper : Function.Periodic x T) (t : ℝ) (hz : x t = 0) (hd : deriv x t ≠ 0) :
    ∃ s, 0 < s ∧ x (t + s) = 0 ∧ (∀ u ∈ Set.Ioo 0 s, 0 < deriv x t * x (t + u)) ∧
      deriv x t * deriv x (t + s) < 0 := by
  obtain ⟨σ, hσ, hσd⟩ := exists_sigma (deriv x t)
  obtain ⟨y, hy, hyv, hyd⟩ := shift_refl hg hx σ t hσ
  have hpos : 0 < |deriv x t| := abs_pos.mpr hd
  have hy0 : y 0 = 0 := by rw [hyv]; simp [hz]
  have hy1 : 0 < deriv y 0 := by rw [hyd, zero_add, hσd]; exact hpos
  have hex : ∃ τ, 0 < τ ∧ y τ = 0 := ⟨T, hT, by rw [hyv, add_comm, hper t, hz, mul_zero]⟩
  obtain ⟨s, hs, hys, hypos, hyds⟩ := first_zero hg hy hy0 hy1 hex
  refine ⟨s, hs, ?_, fun u hu => ?_, ?_⟩
  · have := hys
    rw [hyv, add_comm] at this
    rcases hσ with rfl | rfl <;> linarith
  · have := hypos u hu
    rw [hyv, add_comm] at this
    rcases hσ with rfl | rfl
    · have h1 : 0 < deriv x t := by linarith [abs_nonneg (deriv x t)]
      nlinarith
    · have h1 : deriv x t < 0 := by
        rcases lt_or_gt_of_ne hd with h | h
        · exact h
        · rw [abs_of_pos h] at hσd; linarith
      nlinarith
  · rw [hyd, add_comm] at hyds
    rcases hσ with rfl | rfl
    · have h1 : 0 < deriv x t := by linarith [abs_nonneg (deriv x t)]
      nlinarith
    · have h1 : deriv x t < 0 := by
        rcases lt_or_gt_of_ne hd with h | h
        · exact h
        · rw [abs_of_pos h] at hσd; linarith
      nlinarith

theorem mono_pair {g : ℝ} {x : ℝ → ℝ} (hg : 0 < g) (hx : Sol g x) {t s t' s' : ℝ}
    (hz : x t = 0) (hd : deriv x t ≠ 0) (hs : 0 < s) (hzs : x (t + s) = 0)
    (hpos : ∀ u ∈ Set.Ioo 0 s, 0 < deriv x t * x (t + u))
    (hsg : deriv x t * deriv x (t + s) < 0)
    (hz' : x t' = 0) (hs' : 0 < s') (hzs' : x (t' + s') = 0)
    (hpos' : ∀ u ∈ Set.Ioo 0 s', 0 < deriv x t' * x (t' + u))
    (hsg' : deriv x t' * deriv x (t' + s') < 0)
    (hlt : |deriv x t| < |deriv x t'|) :
    |deriv x (t + s)| < |deriv x (t' + s')| := by
  have hd' : deriv x t' ≠ 0 := by
    intro h; rw [h, zero_mul] at hsg'; exact lt_irrefl _ hsg'
  obtain ⟨σ, hσ, hσd⟩ := exists_sigma (deriv x t)
  obtain ⟨y, hy, hyv, hyd⟩ := shift_refl hg hx σ t hσ
  obtain ⟨σ', hσ', hσd'⟩ := exists_sigma (deriv x t')
  obtain ⟨z, hz2, hzv, hzd⟩ := shift_refl hg hx σ' t' hσ'
  have key : ∀ (σ d e v : ℝ), (σ = 1 ∨ σ = -1) → σ * d = |d| → d ≠ 0 →
      (0 < d * v → 0 < σ * v) ∧ (d * e < 0 → σ * e = -|e|) := by
    intro σ d e v hσ hσd hd
    rcases hσ with rfl | rfl
    · have h1 : 0 < d := by
        rcases lt_or_gt_of_ne hd with h | h
        · rw [abs_of_neg h] at hσd; linarith
        · exact h
      refine ⟨fun h => by nlinarith, fun h => ?_⟩
      have : e < 0 := by nlinarith
      rw [abs_of_neg this]; ring
    · have h1 : d < 0 := by
        rcases lt_or_gt_of_ne hd with h | h
        · exact h
        · rw [abs_of_pos h] at hσd; linarith
      refine ⟨fun h => by nlinarith, fun h => ?_⟩
      have : 0 < e := by nlinarith
      rw [abs_of_pos this]; ring
  have hy0 : y 0 = 0 := by rw [hyv]; simp [hz]
  have hz0 : z 0 = 0 := by rw [hzv]; simp [hz']
  have hy1 : 0 < deriv y 0 := by rw [hyd, zero_add, hσd]; exact abs_pos.mpr hd
  have hlt2 : deriv y 0 < deriv z 0 := by rw [hyd, hzd, zero_add, zero_add, hσd, hσd']; exact hlt
  have hya : y s = 0 := by rw [hyv, add_comm, hzs, mul_zero]
  have hzb : z s' = 0 := by rw [hzv, add_comm, hzs', mul_zero]
  have hypos : ∀ u ∈ Set.Ioo 0 s, 0 < y u := by
    intro u hu
    rw [hyv, add_comm]
    exact (key σ _ 0 _ hσ hσd hd).1 (hpos u hu)
  have hzpos : ∀ u ∈ Set.Ioo 0 s', 0 < z u := by
    intro u hu
    rw [hzv, add_comm]
    exact (key σ' _ 0 _ hσ' hσd' hd').1 (hpos' u hu)
  have hm := halfturn_mono hg hy hz2 hy0 hz0 hy1 hlt2 hs hya hypos hs' hzb hzpos
  rw [hyd, hzd, add_comm s, add_comm s', (key σ _ _ 0 hσ hσd hd).2 hsg,
    (key σ' _ _ 0 hσ' hσd' hd').2 hsg'] at hm
  linarith

theorem sol_zero {g : ℝ} : Sol g (fun _ => 0) := by
  refine ⟨contDiff_const, fun t => ?_⟩
  simp

end symmetric_of_periodic

/-- L05: a periodic solution through an upward zero makes a symmetric half-turn. -/
theorem symmetric_of_periodic {g : ℝ} {x : ℝ → ℝ} {T : ℝ} (hg : 0 < g) (hx : Sol g x)
    (h0 : x 0 = 0) (h1 : 0 < deriv x 0) (hT : 0 < T) (hper : Function.Periodic x T) :
    ∃ s, 0 < s ∧ x s = 0 ∧ (∀ t ∈ Set.Ioo 0 s, 0 < x t) ∧ deriv x s = -deriv x 0 := by
  open L3471.symmetric_of_periodic in
  have hnext : ∀ t, x t = 0 → deriv x t ≠ 0 → ∃ s, 0 < s ∧ x (t + s) = 0 ∧
      (∀ u ∈ Set.Ioo 0 s, 0 < deriv x t * x (t + u)) ∧ deriv x t * deriv x (t + s) < 0 :=
    fun t hz hd => next_zero hg hx hT hper t hz hd
  choose! S hS using hnext
  set f : ℝ → ℝ := fun a => a + S a with hf
  set tt : ℕ → ℝ := fun k => f^[k] 0 with htt
  have htt0 : tt 0 = 0 := rfl
  have httS : ∀ k, tt (k + 1) = tt k + S (tt k) := fun k => by
    simp only [htt, Function.iterate_succ_apply', hf]
  have inv : ∀ k, x (tt k) = 0 ∧ deriv x (tt k) ≠ 0 := by
    intro k
    induction k with
    | zero => exact ⟨by rw [htt0, h0], by rw [htt0]; exact h1.ne'⟩
    | succ k ih =>
      obtain ⟨-, h2, -, h4⟩ := hS (tt k) ih.1 ih.2
      refine ⟨by rw [httS]; exact h2, ?_⟩
      rw [httS]
      intro h; rw [h, mul_zero] at h4; exact lt_irrefl _ h4
  have hSk : ∀ k, 0 < S (tt k) ∧ x (tt k + S (tt k)) = 0 ∧
      (∀ u ∈ Set.Ioo 0 (S (tt k)), 0 < deriv x (tt k) * x (tt k + u)) ∧
      deriv x (tt k) * deriv x (tt k + S (tt k)) < 0 := fun k => hS (tt k) (inv k).1 (inv k).2
  have hmono : StrictMono tt := strictMono_nat_of_lt_succ fun k => by
    rw [httS]; linarith [(hSk k).1]
  have hstep : ∀ j k, |deriv x (tt j)| < |deriv x (tt k)| →
      |deriv x (tt (j + 1))| < |deriv x (tt (k + 1))| := by
    intro j k hjk
    rw [httS, httS]
    obtain ⟨a1, a2, a3, a4⟩ := hSk j
    obtain ⟨b1, b2, b3, b4⟩ := hSk k
    exact L3471.symmetric_of_periodic.mono_pair hg hx (inv j).1 (inv j).2 a1 a2 a3 a4
      (inv k).1 b1 b2 b3 b4 hjk
  -- some zero equals T
  have hsol0 : Sol g (fun _ : ℝ => (0 : ℝ)) := L3471.symmetric_of_periodic.sol_zero
  have hcont := (sol_basic hg hx).1
  have hcontd := (sol_basic hg hx).2.1
  have hexk : ∃ k, T < tt k := by
    by_contra hcon
    have hcon : ∀ k, tt k ≤ T := fun k => not_lt.mp fun h => hcon ⟨k, h⟩
    have hlim := tendsto_atTop_ciSup hmono.monotone ⟨T, by
      rintro _ ⟨k, rfl⟩; exact hcon k⟩
    set L := ⨆ k, tt k
    have hxL : x L = 0 := by
      have h := (hcont.tendsto L).comp hlim
      have h' : Tendsto (x ∘ tt) atTop (nhds 0) := by
        have : x ∘ tt = fun _ => 0 := funext fun k => (inv k).1
        rw [this]; exact tendsto_const_nhds
      exact tendsto_nhds_unique h h'
    have hdL : deriv x L = 0 := by
      have h := (hcontd.tendsto L).comp hlim
      have h2 := (hcontd.tendsto L).comp (hlim.comp (tendsto_add_atTop_nat 1))
      have hp := h.mul h2
      have hle : deriv x L * deriv x L ≤ 0 := by
        refine le_of_tendsto' hp fun k => ?_
        have := (hSk k).2.2.2
        rw [← httS] at this
        simp only [Function.comp_apply]
        exact this.le
      nlinarith [mul_self_nonneg (deriv x L)]
    have heq := sol_unique hx hsol0 L hxL (by rw [hdL]; simp)
    have : deriv x 0 = 0 := by rw [heq]; simp
    linarith
  classical
  let n := Nat.find hexk
  have hn : T < tt n := Nat.find_spec hexk
  have hn0 : n ≠ 0 := by
    intro h; rw [h, htt0] at hn; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hmle : tt m ≤ T := by
    exact not_lt.mp (Nat.find_min hexk (show m < n by omega))
  have hmT : tt m = T := by
    rcases lt_or_eq_of_le hmle with h | h
    · exfalso
      have hn' : T < tt m + S (tt m) := by rw [← httS]; rw [hm] at hn; exact hn
      have := (hSk m).2.2.1 (T - tt m) ⟨by linarith, by linarith⟩
      rw [add_sub_cancel, show x T = 0 by rw [← zero_add T, hper, h0], mul_zero] at this
      exact lt_irrefl _ this
    · exact h
  have hm1 : m ≠ 0 := by
    intro h; rw [h, htt0] at hmT; linarith
  have hdT : deriv x T = deriv x 0 := by
    calc deriv x T = deriv x (0 + T) := by rw [zero_add]
      _ = deriv (fun u => x (u + T)) 0 := (deriv_comp_add_const x T 0).symm
      _ = deriv x 0 := by rw [show (fun u => x (u + T)) = x from funext hper]
  have hcm : |deriv x (tt m)| = |deriv x (tt 0)| := by rw [hmT, hdT, htt0]
  have h01 : |deriv x (tt 1)| = |deriv x (tt 0)| := by
    rcases lt_trichotomy |deriv x (tt 0)| |deriv x (tt 1)| with h | h | h
    · exfalso
      have hsm : StrictMono fun k => |deriv x (tt k)| := strictMono_nat_of_lt_succ fun k => by
        induction k with
        | zero => exact h
        | succ k ih => exact hstep _ _ ih
      have := hsm (show 0 < m by omega)
      simp only at this; linarith
    · exact h.symm
    · exfalso
      have hsa : StrictAnti fun k => |deriv x (tt k)| := strictAnti_nat_of_succ_lt fun k => by
        induction k with
        | zero => exact h
        | succ k ih => exact hstep _ _ ih
      have := hsa (show 0 < m by omega)
      simp only at this; linarith
  obtain ⟨a1, a2, a3, a4⟩ := hSk 0
  simp only [htt0, zero_add] at a1 a2 a3 a4
  have h1' : tt 1 = S 0 := by rw [httS, htt0, zero_add]
  rw [h1', htt0, abs_of_pos h1] at h01
  refine ⟨S 0, a1, a2, fun u hu => ?_, ?_⟩
  · have := a3 u hu
    exact pos_of_mul_pos_right this h1.le
  · have hneg : deriv x (S 0) < 0 := by nlinarith
    rw [abs_of_neg hneg] at h01
    linarith

/-- L06: structure of a cycle: symmetric half-turn, antiperiodic, minimal period `2 s`. -/
theorem cycle_structure {g : ℝ} {x : ℝ → ℝ} {T : ℝ} (hg : 0 < g)
    (hc : OMA.S_mo_3471.IsCycle g x T) :
    ∃ s, HalfTurn g x s ∧ T = 2 * s ∧ ∀ t, x (t + s) = -x t := by
  obtain ⟨hC2, h0, h1, hT, hper, hmin, hode⟩ := hc
  have hx : Sol g x := ⟨hC2, hode⟩
  obtain ⟨-, -, hxd, -, -, hsh, -⟩ := sol_basic hg hx
  obtain ⟨s, hs, hxs, hpos, hds⟩ := symmetric_of_periodic hg hx h0 h1 hT hper
  have hanti : ∀ t, x (t + s) = -x t := by
    have hz := (hsh s).2
    have hz0 : (fun t => -x (t + s)) 0 = x 0 := by simp [hxs, h0]
    have hzd : deriv (fun t => -x (t + s)) 0 = deriv x 0 := by
      have hd : HasDerivAt (fun t => -x (t + s)) (-deriv x (0 + s)) 0 :=
        ((hxd (0 + s)).comp_add_const 0 s).neg
      rw [hd.deriv, zero_add, hds, neg_neg]
    have heq := sol_unique hz hx 0 hz0 hzd
    intro t
    have : -x (t + s) = x t := congrFun heq t
    linarith
  refine ⟨s, ⟨hx, h0, h1, hs, hxs, hpos, hds⟩, ?_, hanti⟩
  have hper2 : Function.Periodic x (2 * s) := by
    intro t
    rw [show t + 2 * s = (t + s) + s by ring, hanti, hanti, neg_neg]
  have hle : T ≤ 2 * s := hmin _ (by linarith) hper2
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    have hxT : x T = 0 := by
      have := hper 0
      simpa [h0] using this
    rcases lt_trichotomy T s with h | h | h
    · have := hpos T ⟨hT, h⟩
      linarith
    · have hz : ∀ t, x t = 0 := by
        intro t
        have a1 := hper t
        have a2 := hanti t
        rw [h] at a1
        linarith
      have : deriv x 0 = 0 := by
        have : x = fun _ => 0 := funext hz
        rw [this]
        simp
      linarith
    · have := hpos (T - s) ⟨by linarith, by linarith⟩
      have h2 := hanti (T - s)
      rw [sub_add_cancel, hxT] at h2
      linarith
  · exact heq

/-! Part II: asymptotics of a half-turn (uniform in the solution) -/

/-- L07: once decreasing while positive, a solution keeps decreasing. -/
theorem deriv_stays_neg {g : ℝ} {y : ℝ → ℝ} (hg : 0 < g) (hy : Sol g y) {a b : ℝ}
    (hpos : ∀ t ∈ Set.Ico a b, 0 < y t) (ha : deriv y a < 0) :
    ∀ t ∈ Set.Ico a b, deriv y t < 0 := by
  obtain ⟨-, hdc, -, hdd, -, -, -⟩ := sol_basic hg hy
  intro t0 ht0
  by_contra hcon
  push_neg at hcon
  have hSc : IsClosed (Set.Icc a t0 ∩ {t | 0 ≤ deriv y t}) :=
    isClosed_Icc.inter (isClosed_le continuous_const hdc)
  have hSne : (Set.Icc a t0 ∩ {t | 0 ≤ deriv y t}).Nonempty := ⟨t0, ⟨⟨ht0.1, le_rfl⟩, hcon⟩⟩
  have hSb : BddBelow (Set.Icc a t0 ∩ {t | 0 ≤ deriv y t}) := ⟨a, fun t ht => ht.1.1⟩
  have hmem := hSc.csInf_mem hSne hSb
  obtain ⟨c, hc⟩ : ∃ c, c = sInf (Set.Icc a t0 ∩ {t | 0 ≤ deriv y t}) := ⟨_, rfl⟩
  rw [← hc] at hmem
  have hac : a ≤ c := hmem.1.1
  have hct0 : c ≤ t0 := hmem.1.2
  have hac' : a < c := by
    rcases hac.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hmem.2
      rw [← h] at this
      simp only [Set.mem_setOf_eq] at this
      linarith
  have hneg : ∀ t ∈ Set.Ico a c, deriv y t < 0 := by
    intro t ht
    by_contra h'
    push_neg at h'
    have : c ≤ t := by
      rw [hc]
      exact csInf_le hSb ⟨⟨ht.1, by linarith [ht.2]⟩, h'⟩
    linarith [ht.2]
  have hdc0 : deriv y c = 0 := by
    refine le_antisymm ?_ hmem.2
    have hlim : Tendsto (deriv y) (nhdsWithin c (Set.Iio c)) (nhds (deriv y c)) :=
      hdc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hac'] with t ht
    exact (hneg t ⟨ht.1.le, ht.2⟩).le
  have hyc0 : 0 < y c := hpos c ⟨hac, lt_of_le_of_lt hct0 ht0.2⟩
  have hdd0 : deriv (deriv y) c < 0 := by
    have := hy.2 c
    rw [hdc0] at this
    linarith
  have hsl := (hasDerivAt_iff_tendsto_slope_left_right.mp (hdd c)).1
  have hev1 : ∀ᶠ t in nhdsWithin c (Set.Iio c), slope (deriv y) c t ∈ Set.Iio 0 :=
    hsl.eventually (Iio_mem_nhds hdd0)
  have hev2 : ∀ᶠ t in nhdsWithin c (Set.Iio c), t ∈ Set.Ioo a c := Ioo_mem_nhdsLT hac'
  obtain ⟨t, h1, h2⟩ := (hev1.and hev2).exists
  rw [Set.mem_Iio, slope_def_field, hdc0] at h1
  have h3 : deriv y t < 0 := hneg t ⟨h2.1.le, h2.2⟩
  have h4 : t - c < 0 := by linarith [h2.2]
  have h5 : 0 < (deriv y t - 0) / (t - c) := div_pos_of_neg_of_neg (by linarith) h4
  linarith

/-- L08: energy + descent: the crossing value exceeds `2/3`. -/
theorem w0_gt {g : ℝ} {y : ℝ → ℝ} {s : ℝ} (hg : 0 < g) (h : HalfTurn g y s) :
    2 / 3 < deriv y 0 / g := by
  obtain ⟨hy, hy0, hd0, hs, hys, hpos, hds⟩ := h
  obtain ⟨hyc, -, hyd, -, hW, -, hanti⟩ := sol_basic hg hy
  have hex : ∃ tp ∈ Set.Ioo 0 s, 1 < y tp := by
    by_contra hno
    push_neg at hno
    have hVd : ∀ t, HasDerivAt (fun t => y t * y t / 2 + g ^ 2 * (W g y t * W g y t) / 2)
        (g * y t ^ 2 * (1 - y t ^ 2 / 3)) t := by
      intro t
      have h1 := ((hyd t).mul (hyd t)).div_const 2
      have h2 := (((hW t).mul (hW t)).const_mul (g ^ 2)).div_const 2
      refine (h1.add h2).congr_deriv ?_
      simp only [W, F]
      field_simp
      ring
    have hVc : Continuous (fun t => y t * y t / 2 + g ^ 2 * (W g y t * W g y t) / 2) :=
      continuous_iff_continuousAt.2 fun t => (hVd t).continuousAt
    have hmono : StrictMonoOn (fun t => y t * y t / 2 + g ^ 2 * (W g y t * W g y t) / 2) (Set.Icc 0 s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 s) hVc.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [(hVd t).deriv]
      have hp := hpos t ht
      have hl := hno t ht
      have hq : 0 < 1 - y t ^ 2 / 3 := by nlinarith
      exact mul_pos (mul_pos hg (pow_pos hp 2)) hq
    have hlt := hmono ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs
    have heq : (fun t => y t * y t / 2 + g ^ 2 * (W g y t * W g y t) / 2) 0 =
        (fun t => y t * y t / 2 + g ^ 2 * (W g y t * W g y t) / 2) s := by
      simp only [W, F, hy0, hys, hds]
      ring
    linarith
  obtain ⟨tp, htp, htp1⟩ := hex
  obtain ⟨tq, htq, hytq⟩ : ∃ tq ∈ Set.Icc tp s, y tq = 1 :=
    intermediate_value_Icc' htp.2.le hyc.continuousOn ⟨by rw [hys]; norm_num, htp1.le⟩
  have htq1 : tp < tq := lt_of_le_of_ne htq.1 (by rintro rfl; linarith)
  have htq2 : tq < s := lt_of_le_of_ne htq.2 (by rintro rfl; rw [hys] at hytq; norm_num at hytq)
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope y htq1 hyc.continuousOn
    (fun t _ => (hyd t).differentiableAt.differentiableWithinAt)
  have hcneg : deriv y c < 0 := by
    rw [hcd, hytq]
    apply div_neg_of_neg_of_pos <;> linarith
  have hq : deriv y tq < 0 :=
    deriv_stays_neg hg hy (a := c) (b := s)
      (fun t ht => hpos t ⟨by linarith [htp.1, hc.1, ht.1], ht.2⟩) hcneg tq ⟨hc.2.le, htq2⟩
  have hWq : W g y tq < -2 / 3 := by
    simp only [W, F, hytq]
    have : deriv y tq / g < 0 := div_neg_of_neg_of_pos hq hg
    linarith
  have hWs : W g y s < W g y tq :=
    hanti 0 s hpos ⟨by linarith [htp.1], htq2.le⟩ ⟨hs.le, le_rfl⟩ htq2
  have hWs' : W g y s = -(deriv y 0 / g) := by
    simp only [W, F, hys, hds]
    ring
  linarith

namespace w0rise

theorem incr_ge {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hd : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Set.Ioo a b, c ≤ f' t) : c * (b - a) ≤ f b - f a := by
  have hd' : ∀ t, HasDerivAt (fun u => f u - c * u) (f' t - c * 1) t := fun t =>
    (hd t).sub ((hasDerivAt_id' t).const_mul c)
  have hm : MonotoneOn (fun u => f u - c * u) (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := fun t => f' t - c * 1)
    · exact fun t _ => (hd' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd' t).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := h t ht
      simp only [mul_one]
      linarith
  have := hm ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  simp only at this
  linarith

theorem incr_le {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hd : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Set.Ioo a b, f' t ≤ c) : f b - f a ≤ c * (b - a) := by
  have := incr_ge (f := fun u => -f u) (f' := fun u => -f' u) (c := -c) hab
    (fun t => (hd t).neg) (fun t ht => by have := h t ht; linarith)
  linarith

theorem F_ge (u : ℝ) (hu : 0 ≤ u) : -(2 / 3) ≤ F u := by
  unfold F
  nlinarith [mul_nonneg (sq_nonneg (u - 1)) (by linarith : (0 : ℝ) ≤ u + 2)]

theorem F_le_rise {u η : ℝ} (hu : 0 ≤ u) (hub : u ≤ 2 - η) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    F u ≤ 2 / 3 - 2 * η := by
  unfold F
  set b := 2 - η with hb
  have hFb : b ^ 3 / 3 - b ≤ 2 / 3 - 2 * η := by
    rw [hb]; nlinarith [mul_pos hη hη, mul_pos (mul_pos hη hη) hη]
  by_cases hc : 3 ≤ u ^ 2 + u * b + b ^ 2
  · have : (u - b) * (u ^ 2 + u * b + b ^ 2 - 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith
  · push_neg at hc
    have hb0 : 0 ≤ b := by linarith
    have : u ^ 2 < 3 := by nlinarith [mul_nonneg hu hb0]
    nlinarith [mul_nonneg hu (by linarith : (0 : ℝ) ≤ 3 - u ^ 2)]

theorem nonneg_on {g : ℝ} {y : ℝ → ℝ} {s : ℝ} (h : HalfTurn g y s) :
    ∀ t ∈ Set.Icc 0 s, 0 ≤ y t := by
  obtain ⟨-, hy0, -, -, hys, hpos, -⟩ := h
  intro t ht
  rcases eq_or_lt_of_le ht.1 with e | h1
  · rw [← e, hy0]
  rcases eq_or_lt_of_le ht.2 with e | h2
  · rw [e, hys]
  exact (hpos t ⟨h1, h2⟩).le

end w0rise

/-- L09: upper bound on the crossing value and the amplitude bound `y ≤ 3`. -/
theorem w0_upper (δ : ℝ) (hδ : 0 < δ) : ∃ G : ℝ, 0 < G ∧ ∀ g : ℝ, G ≤ g →
    ∀ (y : ℝ → ℝ) (s : ℝ), HalfTurn g y s →
      deriv y 0 / g ≤ 2 / 3 + δ ∧ ∀ t ∈ Set.Icc 0 s, y t ≤ 3 := by
  set δ' := min δ 1 / 2 with hδ'
  have hm0 : 0 < min δ 1 := lt_min hδ one_pos
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := by have := min_le_right δ 1; linarith
  have hδ'δ : δ' ≤ δ / 2 := by have := min_le_left δ 1; linarith
  refine ⟨4 / δ', by positivity, ?_⟩
  intro g hG y s h
  have hg : 0 < g := lt_of_lt_of_le (by positivity) hG
  have hgd : 4 ≤ g * δ' := by rw [div_le_iff₀ hδ'0] at hG; linarith
  have hnn := w0rise.nonneg_on h
  obtain ⟨hyc, -, hyd, -, hWd, -, hanti⟩ := sol_basic hg h.1
  obtain ⟨-, hy0, hd0, hs, hys, hpos, hds⟩ := h
  have hA := hanti 0 s hpos
  have hWc : Continuous (W g y) := continuous_iff_continuousAt.2 fun t => (hWd t).continuousAt
  set w0 := deriv y 0 / g with hw0def
  have hw0pos : 0 < w0 := div_pos hd0 hg
  have hW0 : W g y 0 = w0 := by simp [W, F, hy0, hw0def]
  have hWs : W g y s = -w0 := by simp [W, F, hys, hds, hw0def, neg_div]
  obtain ⟨tm, htm, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hs.le) hyc.continuousOn
  set M := y tm with hMdef
  have hM : ∀ t ∈ Set.Icc 0 s, y t ≤ M := fun t ht => hmax ht
  have hMpos : 0 < M := lt_of_lt_of_le (hpos (s / 2) ⟨by linarith, by linarith⟩)
    (hM _ ⟨by linarith, by linarith⟩)
  have htm0 : tm ≠ 0 := fun e => by rw [hMdef, e, hy0] at hMpos; exact lt_irrefl _ hMpos
  have htms : tm ≠ s := fun e => by rw [hMdef, e, hys] at hMpos; exact lt_irrefl _ hMpos
  have htmI : tm ∈ Set.Ioo 0 s := ⟨lt_of_le_of_ne htm.1 (Ne.symm htm0), lt_of_le_of_ne htm.2 htms⟩
  have hloc : IsLocalMax y tm := hmax.isLocalMax (Icc_mem_nhds htmI.1 htmI.2)
  have hdtm : deriv y tm = 0 := hloc.deriv_eq_zero
  have hFM : F M ≤ w0 := by
    have h1 := hA.antitoneOn ⟨le_refl 0, hs.le⟩ ⟨htmI.1.le, htmI.2.le⟩ htmI.1.le
    have h2 : W g y tm = F M := by simp [W, hdtm, hMdef]
    linarith
  have hkey : (w0 - 2 / 3 - δ') * (g ^ 2 * δ') ≤ M ^ 2 := by
    by_cases hc : w0 ≤ 2 / 3 + δ'
    · have : 0 ≤ g ^ 2 * δ' := by positivity
      nlinarith [sq_nonneg M]
    · push_neg at hc
      obtain ⟨a, ha, hWa⟩ : ∃ a ∈ Set.Icc 0 s, W g y a = -2 / 3 - δ' :=
        intermediate_value_Icc' hs.le hWc.continuousOn
          ⟨by rw [hWs]; linarith, by rw [hW0]; linarith⟩
      have hder : ∀ t ∈ Set.Icc a s, deriv y t ≤ -(g * δ') := by
        intro t ht
        have h1 : W g y t ≤ W g y a :=
          hA.antitoneOn ⟨ha.1, ha.2⟩ ⟨ha.1.trans ht.1, ht.2⟩ ht.1
        have h2 : -(2 / 3) ≤ F (y t) := w0rise.F_ge _ (hnn t ⟨ha.1.trans ht.1, ht.2⟩)
        rw [hWa] at h1
        unfold W at h1
        have h3 : deriv y t / g ≤ -δ' := by linarith
        rw [div_le_iff₀ hg] at h3
        linarith
      have h1 : (g * δ') * (s - a) ≤ y a := by
        have := w0rise.incr_le (f := y) (c := -(g * δ')) ha.2 hyd
          (fun t ht => hder t ⟨ht.1.le, ht.2.le⟩)
        rw [hys] at this
        linarith
      have h2 : W g y a - W g y s ≤ M / g * (s - a) := by
        have := w0rise.incr_ge (f := W g y) (c := -(M / g)) ha.2 hWd (fun t ht => by
          have := hM t ⟨ha.1.trans ht.1.le, ht.2.le⟩
          rw [neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_right this hg.le))
        linarith
      rw [hWa, hWs] at h2
      have hyaM : y a ≤ M := hM a ha
      have e : M / g * (s - a) * (g ^ 2 * δ') = M * ((g * δ') * (s - a)) := by
        field_simp
      have hX : 0 ≤ s - a := by linarith [ha.2]
      have h3 : (w0 - 2 / 3 - δ') * (g ^ 2 * δ') ≤ M / g * (s - a) * (g ^ 2 * δ') :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [e] at h3
      nlinarith [mul_le_mul_of_nonneg_left (h1.trans hyaM) hMpos.le]
  have hM2 : M ^ 2 ≤ 9 + 3 * w0 / 2 := by
    by_cases hM3 : M ≤ 3
    · nlinarith
    · push_neg at hM3
      unfold F at hFM
      nlinarith [mul_nonneg (mul_nonneg hMpos.le (sub_pos.2 hM3).le)
        (by linarith : (0 : ℝ) ≤ M + 1)]
  have hAA : 16 ≤ g ^ 2 * δ' ^ 2 := by nlinarith [hgd]
  have hw0 : w0 ≤ 2 / 3 + 2 * δ' := by
    by_contra hc
    push_neg at hc
    have hAb : 32 ≤ g ^ 2 * δ' := by
      by_contra hc2
      push_neg at hc2
      nlinarith [mul_lt_mul_of_pos_right hc2 hδ'0]
    nlinarith [mul_pos (by linarith : 0 < w0 - 2 / 3 - 2 * δ') (by linarith : (0 : ℝ) < g ^ 2 * δ' - 3 / 2)]
  refine ⟨by linarith, fun t ht => ?_⟩
  have hM3 : M ≤ 3 := by
    by_contra hM3
    push_neg at hM3
    unfold F at hFM
    nlinarith [mul_nonneg (mul_nonneg hMpos.le (sub_pos.2 hM3).le)
        (by linarith : (0 : ℝ) ≤ M + 1)]
  exact (hM t ht).trans hM3

/-- L10: the fast rise from 0 to `2 - η` is short. -/
theorem rise_phase (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 4) : ∃ G : ℝ, 0 < G ∧
    ∀ g : ℝ, G ≤ g → ∀ (y : ℝ → ℝ) (s : ℝ), HalfTurn g y s →
      ∃ r ∈ Set.Ioo 0 s, y r = 2 - η ∧ r / g ≤ η ∧ ∀ t ∈ Set.Icc 0 r, 0 ≤ deriv y t := by
  refine ⟨2 / η, by positivity, ?_⟩
  intro g hG y s h
  have hg : 0 < g := lt_of_lt_of_le (by positivity) hG
  have hgη : 2 ≤ g * η := by rw [div_le_iff₀ hη] at hG; linarith
  have hw := w0_gt hg h
  have hnn := w0rise.nonneg_on h
  obtain ⟨hyc, -, hyd, -, hWd, -, -⟩ := sol_basic hg h.1
  obtain ⟨-, hy0, hd0, hs, hys, hpos, hds⟩ := h
  have hkey : ∀ t ∈ Set.Icc 0 s, t ≤ η * g / 2 → (∀ u ∈ Set.Icc 0 t, y u ≤ 2 - η) →
      g * η < deriv y t := by
    intro t ht htτ hle
    have h1 : W g y 0 - W g y t ≤ 2 / g * t := by
      have := w0rise.incr_ge (f := W g y) (c := -(2 / g)) ht.1 hWd (fun u hu => by
        have := hle u ⟨hu.1.le, hu.2.le⟩
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right (by linarith) hg.le))
      linarith
    have h2 : F (y t) ≤ 2 / 3 - 2 * η :=
      w0rise.F_le_rise (hnn t ht) (hle t ⟨ht.1, le_refl _⟩) hη hη'
    have h3 : 2 / g * t ≤ η := by
      have : 2 / g * t ≤ 2 / g * (η * g / 2) := mul_le_mul_of_nonneg_left htτ (by positivity)
      have e : 2 / g * (η * g / 2) = η := by field_simp
      linarith
    have hW0 : W g y 0 = deriv y 0 / g := by simp [W, F, hy0]
    have hWt : W g y t = deriv y t / g + F (y t) := rfl
    have h4 : η < deriv y t / g := by linarith
    rw [lt_div_iff₀ hg] at h4
    linarith
  set S := Set.Icc 0 s ∩ {t | 2 - η ≤ y t} with hS
  have hSne : S.Nonempty := by
    by_contra hne
    have hlt : ∀ t ∈ Set.Icc 0 s, y t < 2 - η := fun t ht => by
      by_contra hc
      push_neg at hc
      exact hne ⟨t, ht, hc⟩
    by_cases hsτ : s ≤ η * g / 2
    · have := hkey s ⟨hs.le, le_refl _⟩ hsτ (fun u hu => (hlt u ⟨hu.1, hu.2⟩).le)
      rw [hds] at this
      nlinarith
    · push_neg at hsτ
      have hτ0 : 0 ≤ η * g / 2 := by positivity
      have h1 := w0rise.incr_ge (f := y) (c := g * η) hτ0 hyd (fun t ht =>
        (hkey t ⟨ht.1.le, by linarith [ht.2]⟩ ht.2.le
          (fun u hu => (hlt u ⟨hu.1, by linarith [hu.2, ht.2]⟩).le)).le)
      have h2 := hlt (η * g / 2) ⟨hτ0, hsτ.le⟩
      rw [hy0] at h1
      nlinarith
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hyc)
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set r := sInf S with hrdef
  have hrS : r ∈ S := hSc.csInf_mem hSne hSb
  have hr_le : ∀ t ∈ S, r ≤ t := fun t ht => csInf_le hSb ht
  have hr0 : 0 ≤ r := hrS.1.1
  have hyr : y r = 2 - η := by
    obtain ⟨c, hc, hyc'⟩ := intermediate_value_Icc hr0 hyc.continuousOn
      ⟨by rw [hy0]; linarith, hrS.2⟩
    have h1 : r ≤ c := hr_le c ⟨⟨hc.1, hc.2.trans hrS.1.2⟩, hyc'.ge⟩
    have h2 : c = r := le_antisymm hc.2 h1
    rw [← h2]
    exact hyc'
  have hbelow : ∀ u ∈ Set.Icc 0 r, y u ≤ 2 - η := by
    intro u hu
    by_contra hc
    push_neg at hc
    have h1 := hr_le u ⟨⟨hu.1, hu.2.trans hrS.1.2⟩, hc.le⟩
    have h2 : u = r := le_antisymm hu.2 h1
    rw [h2, hyr] at hc
    exact lt_irrefl _ hc
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun e => by rw [← e, hy0] at hyr; linarith)
  have hr_lt : r < s := lt_of_le_of_ne hrS.1.2 (fun e => by rw [e, hys] at hyr; linarith)
  have hrτ : r ≤ η * g / 2 := by
    by_contra hc
    push_neg at hc
    have hτ0 : 0 ≤ η * g / 2 := by positivity
    have h1 := w0rise.incr_ge (f := y) (c := g * η) hτ0 hyd (fun t ht =>
      (hkey t ⟨ht.1.le, by linarith [ht.2]⟩ ht.2.le
        (fun u hu => hbelow u ⟨hu.1, by linarith [hu.2, ht.2]⟩)).le)
    have h2 := hbelow (η * g / 2) ⟨hτ0, hc.le⟩
    rw [hy0] at h1
    nlinarith
  have hder : ∀ t ∈ Set.Icc 0 r, g * η < deriv y t := fun t ht =>
    hkey t ⟨ht.1, ht.2.trans hr_lt.le⟩ (ht.2.trans hrτ)
      (fun u hu => hbelow u ⟨hu.1, hu.2.trans ht.2⟩)
  refine ⟨r, ⟨hr_pos, hr_lt⟩, hyr, ?_, fun t ht => le_of_lt (lt_trans (by positivity) (hder t ht))⟩
  have h1 := w0rise.incr_ge (f := y) (c := g * η) hr0 hyd
    (fun t ht => (hder t ⟨ht.1.le, ht.2.le⟩).le)
  rw [hyr, hy0] at h1
  rw [div_le_iff₀ hg]
  nlinarith

namespace track

/-- Antitone conclusion from a pointwise derivative on a closed interval. -/
theorem anti_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    f b ≤ f a := by
  have hA : AntitoneOn f (Set.Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact (hd x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · rw [interior_Icc]
      exact hn
  exact hA ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab

/-- Monotone conclusion from a pointwise derivative on a closed interval. -/
theorem mono_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  have h := anti_of_hasDerivAt (f := fun x => -f x) (f' := fun x => -f' x) hab
    (fun x hx => (hd x hx).neg) (fun x hx => by linarith [hn x hx])
  linarith

/-- Derivative of the slow clock where `y > 0`. -/
theorem K_hasDerivAt {g : ℝ} {y : ℝ → ℝ} (hg : 0 < g) (hy : Sol g y) {t : ℝ} (hyt : 0 < y t) :
    HasDerivAt (K g y) (1 / g + deriv y t ^ 2 / (g * y t ^ 2)) t := by
  obtain ⟨_, _, hyd, hydd, _⟩ := sol_basic hg hy
  have h1 : HasDerivAt (fun u => (4 - y u ^ 2) / 2) (-(y t * deriv y t)) t := by
    have h := (((hyd t).pow 2).const_sub 4).div_const 2
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have h2 : HasDerivAt (fun u => Real.log (y u / 2)) ((deriv y t / 2) / (y t / 2)) t :=
    ((hyd t).div_const 2).log (by positivity)
  have h3 : HasDerivAt (fun u => deriv y u / (g * y u))
      ((deriv (deriv y) t * (g * y t) - deriv y t * (g * deriv y t)) / (g * y t) ^ 2) t :=
    (hydd t).div ((hyd t).const_mul g) (by positivity)
  have h4 := (h1.add h2).sub h3
  have hK : K g y = fun u => ((4 - y u ^ 2) / 2 + Real.log (y u / 2)) - deriv y u / (g * y u) := by
    funext u
    simp [K, OMA.S_mo_3471.branchTime]
  rw [hK]
  refine h4.congr_deriv ?_
  have hode : deriv (deriv y) t = -y t + g * deriv y t * (1 - y t ^ 2) := by
    linarith [hy.2 t]
  rw [hode]
  field_simp
  ring

end track

/-- L11: tracking barrier on the attracting branch: `y' ≥ -2/(η g)` while `1+η ≤ y ≤ 3`. -/
theorem tracking {g : ℝ} {y : ℝ → ℝ} (hg : 0 < g) (hy : Sol g y) {η a b : ℝ} (hη : 0 < η)
    (hab : a ≤ b) (ha : 0 ≤ deriv y a)
    (hrange : ∀ t ∈ Set.Icc a b, 1 + η ≤ y t ∧ y t ≤ 3) :
    ∀ t ∈ Set.Icc a b, -(2 / (η * g)) ≤ deriv y t := by
  obtain ⟨_, hcd, _, hydd, _⟩ := sol_basic hg hy
  have hB : 0 < 2 / (η * g) := by positivity
  intro t ht
  have key := image_le_of_deriv_right_lt_deriv_boundary (f := fun u => -deriv y u)
    (f' := fun u => -deriv (deriv y) u) (a := a) (b := b)
    hcd.neg.continuousOn (fun x _ => (hydd x).neg.hasDerivWithinAt)
    (B := fun _ => 2 / (η * g)) (B' := fun _ => 0) (show -deriv y a ≤ 2 / (η * g) by linarith)
    (fun x => hasDerivAt_const x _) ?_ ht
  · linarith
  · intro x hx hfx
    obtain ⟨h1, h3⟩ := hrange x (Set.Ico_subset_Icc_self hx)
    have hv : deriv y x = -(2 / (η * g)) := by linarith
    have hode : deriv (deriv y) x = -y x + g * deriv y x * (1 - y x ^ 2) := by
      linarith [hy.2 x]
    have hgη : g * (-(2 / (η * g))) = -(2 / η) := by
      field_simp
    have hy1 : 0 < y x := by linarith
    have hsq : 2 * η ≤ y x ^ 2 - 1 := by nlinarith
    have h4 : 4 ≤ 2 / η * (y x ^ 2 - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith
    rw [hode, hv, hgη]
    nlinarith

/-- L12: increments of the slow clock `K`. -/
theorem K_increment {g : ℝ} {y : ℝ → ℝ} (hg : 0 < g) (hy : Sol g y) {a b m : ℝ} (hab : a ≤ b)
    (hpos : ∀ t ∈ Set.Icc a b, 0 < y t) (hm : ∀ t ∈ Set.Icc a b, |deriv y t| ≤ g * m)
    (hmono : (∀ t ∈ Set.Icc a b, 0 ≤ deriv y t) ∨ (∀ t ∈ Set.Icc a b, deriv y t ≤ 0)) :
    (b - a) / g ≤ K g y b - K g y a ∧
      K g y b - K g y a ≤ (b - a) / g + m * |1 / y a - 1 / y b| := by
  have hKd : ∀ t ∈ Set.Icc a b, HasDerivAt (K g y) (1 / g + deriv y t ^ 2 / (g * y t ^ 2)) t :=
    fun t ht => track.K_hasDerivAt hg hy (hpos t ht)
  obtain ⟨_, _, hyd, _, _⟩ := sol_basic hg hy
  have hm0 : 0 ≤ m := by
    have h1 := hm a ⟨le_refl a, hab⟩
    have h2 : 0 ≤ g * m := le_trans (abs_nonneg _) h1
    by_contra hcon
    have hcon' := not_le.mp hcon
    nlinarith
  have hya := hpos a ⟨le_refl a, hab⟩
  have hyb := hpos b ⟨hab, le_refl b⟩
  constructor
  · have := track.mono_of_hasDerivAt (f := fun t => K g y t - t / g)
      (f' := fun t => deriv y t ^ 2 / (g * y t ^ 2)) hab
      (fun t ht => ((hKd t ht).sub ((hasDerivAt_id' t).div_const g)).congr_deriv (by ring))
      (fun t ht => by
        have := hpos t (Set.Ioo_subset_Icc_self ht)
        positivity)
    have e : (b - a) / g = b / g - a / g := by ring
    linarith
  · rcases hmono with hp | hn
    · have := track.anti_of_hasDerivAt (f := fun t => K g y t - t / g + m * (y t)⁻¹)
        (f' := fun t => deriv y t * (deriv y t - g * m) / (g * y t ^ 2)) hab
        (fun t ht => by
          have hyt := hpos t ht
          refine (((hKd t ht).sub ((hasDerivAt_id' t).div_const g)).add
            (((hyd t).inv hyt.ne').const_mul m)).congr_deriv ?_
          field_simp
          ring)
        (fun t ht => by
          have htI := Set.Ioo_subset_Icc_self ht
          have hyt := hpos t htI
          have h1 := hp t htI
          have h2 : deriv y t ≤ g * m := le_trans (le_abs_self _) (hm t htI)
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith))
      have e : (b - a) / g = b / g - a / g := by ring
      have h3 : m * (1 / y a - 1 / y b) ≤ m * |1 / y a - 1 / y b| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hm0
      have h4 : m * (1 / y a - 1 / y b) = m * (y a)⁻¹ - m * (y b)⁻¹ := by
        rw [one_div, one_div]; ring
      linarith
    · have := track.anti_of_hasDerivAt (f := fun t => K g y t - t / g - m * (y t)⁻¹)
        (f' := fun t => deriv y t * (deriv y t + g * m) / (g * y t ^ 2)) hab
        (fun t ht => by
          have hyt := hpos t ht
          refine (((hKd t ht).sub ((hasDerivAt_id' t).div_const g)).sub
            (((hyd t).inv hyt.ne').const_mul m)).congr_deriv ?_
          field_simp
          ring)
        (fun t ht => by
          have htI := Set.Ioo_subset_Icc_self ht
          have hyt := hpos t htI
          have h1 := hn t htI
          have h2 : -deriv y t ≤ g * m := le_trans (neg_le_abs _) (hm t htI)
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          exact mul_nonpos_of_nonpos_of_nonneg h1 (by linarith))
      have e : (b - a) / g = b / g - a / g := by ring
      have h3 : m * (1 / y b - 1 / y a) ≤ m * |1 / y a - 1 / y b| := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hm0
      have h4 : m * (1 / y b - 1 / y a) = m * (y b)⁻¹ - m * (y a)⁻¹ := by
        rw [one_div, one_div]; ring
      linarith

/-- L13: the fold and the fast jump back to 0 take little slow time. -/
theorem fold_time {g : ℝ} {y : ℝ → ℝ} {s : ℝ} (hg : 0 < g) (h : HalfTurn g y s) {a : ℝ}
    (ha : a ∈ Set.Icc 0 s) (hda : deriv y a < 0) (hWa : W g y a ≤ -1 / 2) :
    (s - a) / g ≤ 4 * (W g y a - W g y s) + 1 / g ^ 2 := by
  obtain ⟨hsol, _, hyd0, _, hys, hpos, hyds⟩ := h
  obtain ⟨hc, _, hyd, _, hWd, _, hanti⟩ := sol_basic hg hsol
  have hWA : AntitoneOn (W g y) (Set.Icc 0 s) := (hanti 0 s hpos).antitoneOn
  obtain ⟨ha0, has⟩ := ha
  have ha0' : 0 < a := by
    rcases eq_or_lt_of_le ha0 with h | h
    · rw [← h] at hda; linarith
    · exact h
  have hneg : ∀ t ∈ Set.Icc a s, deriv y t ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hyds]; linarith
    · exact (deriv_stays_neg hg hsol (fun u hu => hpos u ⟨by linarith [hu.1], hu.2⟩) hda t
        ⟨ht.1, h⟩).le
  have hyanti : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ s → y v ≤ y u := by
    intro u v hu huv hv
    exact track.anti_of_hasDerivAt huv (fun x _ => hyd x)
      (fun x hx => hneg x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hWle : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ s → W g y v ≤ W g y u := by
    intro u v hu huv hv
    exact hWA ⟨hu, by linarith⟩ ⟨by linarith, hv⟩ huv
  -- phase 1: while `y ≥ 1/4`
  have claim1 : ∀ c : ℝ, a ≤ c → c ≤ s → (∀ t ∈ Set.Icc a c, 1 / 4 ≤ y t) →
      (c - a) / g ≤ 4 * (W g y a - W g y c) := by
    intro c hac hcs hc4
    have := track.anti_of_hasDerivAt (f := fun t => 4 * W g y t + t / g)
      (f' := fun t => 4 * (-(y t) / g) + 1 / g) hac
      (fun x _ => ((hWd x).const_mul 4).add ((hasDerivAt_id' x).div_const g))
      (fun x hx => by
        have := hc4 x (Set.Ioo_subset_Icc_self hx)
        rw [show 4 * (-(y x) / g) + 1 / g = (1 - 4 * y x) / g by ring]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)
    rw [sub_div]
    linarith
  -- phase 2: once `y ≤ 1/4`, fast jump
  have claim2 : ∀ c : ℝ, a ≤ c → c ≤ s → y c ≤ 1 / 4 → (s - c) / g ≤ 1 / g ^ 2 := by
    intro c hac hcs hc4
    have hder : ∀ t ∈ Set.Icc c s, deriv y t ≤ -(g / 4) := by
      intro t ht
      have hyt : y t ≤ 1 / 4 := le_trans (hyanti c t hac ht.1 ht.2) hc4
      have hyt0 : 0 ≤ y t := by
        rcases eq_or_lt_of_le ht.2 with h | h
        · rw [h, hys]
        · exact (hpos t ⟨by linarith [ht.1], h⟩).le
      have hWt : W g y t ≤ -1 / 2 := le_trans (hWle a t ha0 (by linarith [ht.1]) ht.2) hWa
      have hF : -(1 / 4) ≤ F (y t) := by
        unfold F
        have : 0 ≤ y t ^ 3 := by positivity
        linarith
      have hdy : deriv y t = g * (W g y t - F (y t)) := by
        unfold W
        field_simp
        ring
      rw [hdy]
      nlinarith
    have := track.anti_of_hasDerivAt (f := fun t => y t + g / 4 * t)
      (f' := fun t => deriv y t + g / 4 * 1) hcs
      (fun x _ => (hyd x).add ((hasDerivAt_id' x).const_mul (g / 4)))
      (fun x hx => by
        have := hder x (Set.Ioo_subset_Icc_self hx)
        linarith)
    rw [hys] at this
    have hsc : (s - c) * g ≤ 1 := by nlinarith
    rw [show (s - c) / g = (s - c) * g / g ^ 2 by field_simp]
    gcongr
  have hWas : W g y s ≤ W g y a := hWle a s ha0 has le_rfl
  by_cases hya : y a ≤ 1 / 4
  · have := claim2 a le_rfl has hya
    linarith
  · replace hya := not_le.mp hya
    have hmem : (1 / 4 : ℝ) ∈ Set.Icc (y s) (y a) := by
      rw [hys]; constructor <;> linarith
    obtain ⟨c, ⟨hac, hcs⟩, hyc⟩ := intermediate_value_Icc' has hc.continuousOn hmem
    have h1 := claim1 c hac hcs (fun t ht => by
      rw [← hyc]; exact hyanti t c ht.1 ht.2 hcs)
    have h2 := claim2 c hac hcs hyc.le
    have h3 : W g y s ≤ W g y c := hWle c s (by linarith) hcs le_rfl
    have e : (s - a) / g = (c - a) / g + (s - c) / g := by ring
    linarith

namespace descent_clock

theorem F_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : F a ≤ F b := by
  unfold F
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 ha), mul_nonneg (sub_nonneg.2 hab)
    (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 (le_trans ha hab))),
    mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 (le_trans ha hab))]

theorem F_two_sub {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : 2 / 3 - 3 * η ≤ F (2 - η) := by
  unfold F
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

theorem bt_two_sub {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 8) :
    |OMA.S_mo_3471.branchTime (2 - η)| ≤ 2 * η := by
  unfold OMA.S_mo_3471.branchTime
  have hx : 0 < (2 - η) / 2 := by linarith
  have hlog1 : Real.log ((2 - η) / 2) ≤ 0 := Real.log_nonpos hx.le (by linarith)
  have hlog2 := Real.one_sub_inv_le_log_of_pos hx
  have hinv : ((2 - η) / 2)⁻¹ = 2 / (2 - η) := by rw [inv_div]
  have hq : 2 / (2 - η) ≤ 1 + η := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [abs_le]
  constructor <;> nlinarith

theorem inv_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |1 / a - 1 / b| ≤ 1 := by
  have h1 : 0 < 1 / a := by positivity
  have h2 : 0 < 1 / b := by positivity
  have h3 : 1 / a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha
  have h4 : 1 / b ≤ 1 := by rw [div_le_one (by linarith)]; exact hb
  rw [abs_le]; constructor <;> linarith

theorem neg_right {f : ℝ → ℝ} {f' x t : ℝ} (hf : HasDerivAt f f' x) (h0 : f x = 0)
    (hneg : f' < 0) (hxt : x < t) : ∃ a ∈ Set.Ioo x t, f a < 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
    (nhdsWithin_mono x (fun z (hz : z ∈ Set.Ioi x) => ne_of_gt hz))
  have hev : ∀ᶠ z in nhdsWithin x (Set.Ioi x), slope f x z < 0 :=
    h.eventually (gt_mem_nhds hneg)
  have hev2 : ∀ᶠ z in nhdsWithin x (Set.Ioi x), z ∈ Set.Ioo x t := Ioo_mem_nhdsGT hxt
  obtain ⟨a, ha1, ha2⟩ := (hev.and hev2).exists
  refine ⟨a, ha2, ?_⟩
  rw [slope_def_field, h0, sub_zero] at ha1
  have hpos : 0 < a - x := by linarith [ha2.1]
  by_contra hc
  have : 0 ≤ f a / (a - x) := div_nonneg (not_lt.mp hc) hpos.le
  linarith

end descent_clock

/-- L14: on the descent the slow time is `branchTime y` up to `ε`. -/
theorem descent_clock (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 / 8 ∧
    ∃ G : ℝ, 0 < G ∧ ∀ g : ℝ, G ≤ g → ∀ (y : ℝ → ℝ) (s : ℝ), HalfTurn g y s →
      ∃ tm te : ℝ, 0 < tm ∧ tm < te ∧ te < s ∧ deriv y tm = 0 ∧ 2 - η ≤ y tm ∧
        y te = 1 + η ∧ (∀ t ∈ Set.Ioo tm s, deriv y t < 0) ∧
        ∀ t ∈ Set.Icc tm te, 1 + η ≤ y t ∧ y t ≤ 3 ∧
          |t / g - OMA.S_mo_3471.branchTime (y t)| ≤ ε ∧ |W g y t - F (y t)| ≤ ε * η := by
  classical
  set η : ℝ := min (ε / 12) (1 / 8) with hηdef
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε / 12 := min_le_left _ _
  have hη8 : η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨G9, hG9, h9⟩ := w0_upper η hη0
  obtain ⟨G10, hG10, h10⟩ := rise_phase η hη0 (by linarith)
  refine ⟨η, hη0, by linarith, hη8, max (max G9 G10) (max 1 (48 / (η ^ 2 * ε))),
    lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  intro g hg y s hH
  have hgG9 : G9 ≤ g := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hg
  have hgG10 : G10 ≤ g := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hg
  have hg1 : 1 ≤ g := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hg
  have hgbig : 48 / (η ^ 2 * ε) ≤ g := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hg
  have hg0 : 0 < g := by linarith
  obtain ⟨hw0, hy3⟩ := h9 g hgG9 y s hH
  obtain ⟨r, hr, hyr, hrg, hdr⟩ := h10 g hgG10 y s hH
  obtain ⟨hsol, hy0, hd0, hs, hys, hpos, hds⟩ := hH
  obtain ⟨hcy, hcd, hDy, hDd, hDW, -, hanti⟩ := sol_basic hg0 hsol
  -- the smallness of `m = 2 / (η g ^ 2)`
  have hmsmall : 2 / (η * g ^ 2) ≤ ε * η / 24 := by
    have h1 : 48 ≤ η ^ 2 * ε * g := by
      rw [div_le_iff₀ (by positivity)] at hgbig; linarith
    have h2 : η ^ 2 * ε * g ≤ η ^ 2 * ε * g ^ 2 := by
      have : g ≤ g ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : ε * η / 24 * (η * g ^ 2) = η ^ 2 * ε * g ^ 2 / 24 := by ring
    linarith
  -- the maximum point
  obtain ⟨tm, htmI, htmmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hs.le)
    hcy.continuousOn
  have hytm : 2 - η ≤ y tm := hyr ▸ htmmax (Set.Ioo_subset_Icc_self hr)
  have htm0 : 0 < tm := lt_of_le_of_ne htmI.1 (fun h => by rw [← h, hy0] at hytm; linarith)
  have htms : tm < s := lt_of_le_of_ne htmI.2 (fun h => by rw [h, hys] at hytm; linarith)
  have hdtm : deriv y tm = 0 :=
    (htmmax.isLocalMax (Icc_mem_nhds htm0 htms)).deriv_eq_zero
  have hddtm : deriv (deriv y) tm < 0 := by
    have := hsol.2 tm
    rw [hdtm] at this
    linarith
  have hneg : ∀ t ∈ Set.Ioo tm s, deriv y t < 0 := by
    intro t ht
    obtain ⟨a, ha, hya⟩ := L3471.descent_clock.neg_right (hDd tm) hdtm hddtm ht.1
    have := deriv_stays_neg hg0 hsol (a := a) (b := s)
      (fun u hu => hpos u ⟨by linarith [ha.1, hu.1], hu.2⟩) hya
    exact this t ⟨ha.2.le, ht.2⟩
  have hrtm : r ≤ tm := by
    by_contra h
    replace h := not_le.mp h
    have h1 := hneg r ⟨h, hr.2⟩
    have h2 := hdr r ⟨hr.1.le, le_rfl⟩
    linarith
  have hnonneg : ∀ t ∈ Set.Icc r tm, 0 ≤ deriv y t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hdtm]
    by_contra hc
    replace hc := not_le.mp hc
    have := deriv_stays_neg hg0 hsol (a := t) (b := s)
      (fun u hu => hpos u ⟨by linarith [hr.1, ht.1, hu.1], hu.2⟩) hc
    have := this tm ⟨h.le, htms⟩
    linarith
  have hWanti := (hanti 0 s hpos).antitoneOn
  have hW0 : W g y 0 = deriv y 0 / g := by simp [W, F, hy0]
  have hymono : MonotoneOn y (Set.Icc r tm) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r tm) hcy.continuousOn
      (fun x _ => (hDy x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact hnonneg x (Set.Ioo_subset_Icc_self hx)
  have hyanti : AntitoneOn y (Set.Icc tm s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc tm s) hcy.continuousOn
      (fun x _ => (hDy x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact (hneg x hx).le
  have hmem : 1 + η ∈ Set.Icc (y s) (y tm) := ⟨by rw [hys]; linarith, by linarith⟩
  obtain ⟨te, hteI, hyte⟩ := intermediate_value_Icc' htms.le hcy.continuousOn hmem
  have htmte : tm < te := lt_of_le_of_ne hteI.1 (fun h => by rw [← h] at hyte; linarith)
  have htes : te < s := lt_of_le_of_ne hteI.2 (fun h => by rw [h, hys] at hyte; linarith)
  refine ⟨tm, te, htm0, htmte, htes, hdtm, hytm, hyte, hneg, ?_⟩
  -- the rising part: `|K tm - tm / g| ≤ 11 η`
  have hrise : ∀ u ∈ Set.Icc r tm, |deriv y u| ≤ g * (4 * η) := by
    intro u hu
    have hd := hnonneg u hu
    have hyu : 2 - η ≤ y u := hyr ▸ hymono ⟨le_rfl, hrtm⟩ hu hu.1
    have hF : F (2 - η) ≤ F (y u) := L3471.descent_clock.F_mono (by linarith) hyu
    have hF2 := L3471.descent_clock.F_two_sub hη0.le (by linarith)
    have hWu : W g y u ≤ W g y 0 :=
      hWanti ⟨le_rfl, hs.le⟩ ⟨by linarith [hr.1, hu.1], by linarith [hu.2]⟩ (by linarith [hr.1, hu.1])
    have hWdef : W g y u = deriv y u / g + F (y u) := rfl
    have : deriv y u / g ≤ 4 * η := by rw [hW0] at hWu; linarith
    rw [abs_of_nonneg hd]
    rw [div_le_iff₀ hg0] at this
    linarith
  have hKr := K_increment hg0 hsol hrtm
    (fun u hu => by linarith [hymono ⟨le_rfl, hrtm⟩ hu hu.1]) hrise (Or.inl hnonneg)
  have hinv1 : |1 / y r - 1 / y tm| ≤ 1 :=
    L3471.descent_clock.inv_sub_le (by rw [hyr]; linarith) (by linarith)
  have hKrv : |K g y r| ≤ 6 * η := by
    have hbt := L3471.descent_clock.bt_two_sub hη0 hη8
    have hdr0 := hnonneg r ⟨le_rfl, hrtm⟩
    have hdr1 : deriv y r / g ≤ 4 * η := by
      have := hrise r ⟨le_rfl, hrtm⟩
      rw [abs_of_nonneg hdr0] at this
      rw [div_le_iff₀ hg0]; linarith
    have hq0 : 0 ≤ deriv y r / (g * y r) := div_nonneg hdr0 (mul_nonneg hg0.le (by linarith))
    have hq1 : deriv y r / (g * y r) ≤ deriv y r / g := by
      rw [hyr, ← div_div]
      exact div_le_self (div_nonneg hdr0 hg0.le) (by linarith)
    unfold K
    rw [abs_le] at hbt ⊢
    rw [hyr] at hq0 hq1 ⊢
    constructor <;> linarith [hbt.1, hbt.2]
  have hrg0 : 0 ≤ r / g := div_nonneg hr.1.le hg0.le
  have hKtm : |K g y tm - tm / g| ≤ 11 * η := by
    have hsplit : tm / g = r / g + (tm - r) / g := by ring
    rw [abs_le] at hKrv ⊢
    have h4 : 4 * η * |1 / y r - 1 / y tm| ≤ 4 * η :=
      mul_le_of_le_one_right (by linarith) hinv1
    have hK1 := hKr.1
    have hK2 := hKr.2
    rw [hsplit]
    constructor <;> linarith
  -- the descent
  intro t ht
  have htI : t ∈ Set.Icc tm s := ⟨ht.1, by linarith [ht.2]⟩
  have hyt1 : 1 + η ≤ y t := hyte ▸ hyanti htI ⟨hteI.1, hteI.2⟩ ht.2
  have hyt3 : y t ≤ 3 := hy3 t ⟨by linarith [ht.1], htI.2⟩
  have hrange : ∀ u ∈ Set.Icc tm t, 1 + η ≤ y u ∧ y u ≤ 3 := by
    intro u hu
    have huI : u ∈ Set.Icc tm s := ⟨hu.1, by linarith [hu.2, htI.2]⟩
    exact ⟨le_trans hyt1 (hyanti huI htI hu.2), hy3 u ⟨by linarith [hu.1], huI.2⟩⟩
  have htrack := tracking hg0 hsol hη0 ht.1 (by rw [hdtm]) hrange
  have hnp : ∀ u ∈ Set.Icc tm t, deriv y u ≤ 0 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, hdtm]
    · exact (hneg u ⟨h, by linarith [hu.2, htI.2, ht.2, htes]⟩).le
  have hgm : g * (2 / (η * g ^ 2)) = 2 / (η * g) := by field_simp
  have hm : ∀ u ∈ Set.Icc tm t, |deriv y u| ≤ g * (2 / (η * g ^ 2)) := by
    intro u hu
    rw [hgm, abs_of_nonpos (hnp u hu)]
    linarith [htrack u hu]
  have hKt := K_increment hg0 hsol ht.1 (fun u hu => by linarith [(hrange u hu).1]) hm
    (Or.inr hnp)
  have hinv2 : |1 / y tm - 1 / y t| ≤ 1 :=
    L3471.descent_clock.inv_sub_le (by linarith) (by linarith)
  have hdt : |deriv y t / g| ≤ 2 / (η * g ^ 2) := by
    have := hm t ⟨ht.1, le_rfl⟩
    rw [abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
    linarith
  have hdt2 : |deriv y t / (g * y t)| ≤ 2 / (η * g ^ 2) := by
    have hyt0 : 0 < y t := by linarith
    rw [← div_div, abs_div, abs_of_pos hyt0]
    exact le_trans (div_le_self (abs_nonneg _) (by linarith)) hdt
  have hm0 : 0 ≤ 2 / (η * g ^ 2) := by positivity
  refine ⟨hyt1, hyt3, ?_, ?_⟩
  · have hKdef : K g y t = OMA.S_mo_3471.branchTime (y t) - deriv y t / (g * y t) := rfl
    have hsplit : t / g = tm / g + (t - tm) / g := by ring
    have h4 : 2 / (η * g ^ 2) * |1 / y tm - 1 / y t| ≤ 2 / (η * g ^ 2) :=
      mul_le_of_le_one_right hm0 hinv2
    have hK1 := hKt.1
    have hK2 := hKt.2
    rw [abs_le] at hKtm hdt2 ⊢
    rw [hKdef] at hK1 hK2
    have hεη : ε * η ≤ ε * (1 / 8) := mul_le_mul_of_nonneg_left hη8 hε.le
    rw [hsplit]
    constructor <;> linarith
  · have hWdef : W g y t - F (y t) = deriv y t / g := by unfold W; ring
    rw [hWdef]
    have := mul_pos hε hη0
    linarith

namespace time_asymptotics

lemma F_diff (a b : ℝ) : F b - F a = (b - a) * ((a ^ 2 + a * b + b ^ 2) / 3 - 1) := by
  unfold F; ring

lemma F_gap {η a b : ℝ} (hη : 0 ≤ η) (ha : 1 + η ≤ a) (hab : a ≤ b) :
    2 * η * (b - a) ≤ F b - F a := by
  rw [F_diff]
  have h1 : 0 ≤ b - a := by linarith
  have e1 : (1 + η) ^ 2 ≤ a ^ 2 := by nlinarith
  have e2 : (1 + η) ^ 2 ≤ a * b := by nlinarith
  have e3 : (1 + η) ^ 2 ≤ b ^ 2 := by nlinarith
  have h2 : 2 * η ≤ (a ^ 2 + a * b + b ^ 2) / 3 - 1 := by nlinarith
  nlinarith

lemma F_abs_gap {η a b : ℝ} (hη : 0 ≤ η) (ha : 1 + η ≤ a) (hb : 1 + η ≤ b) :
    2 * η * |b - a| ≤ |F b - F a| := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
    have := F_gap hη ha hab
    exact this.trans (le_abs_self _)
  · rw [abs_sub_comm b a, abs_sub_comm (F b) (F a), abs_of_nonneg (by linarith : 0 ≤ a - b)]
    have := F_gap hη hb hab
    exact this.trans (le_abs_self _)

lemma log_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Real.log a - Real.log b ≤ |a - b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [← Real.log_div ha0.ne' hb0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
  rw [div_sub_one hb0.ne', div_le_iff₀ hb0]
  nlinarith [abs_nonneg (a - b), le_abs_self (a - b)]

lemma log_abs_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |Real.log a - Real.log b| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · have := log_sub_le hb ha
    rw [abs_sub_comm] at this
    linarith
  · exact log_sub_le ha hb

lemma bt_eq {a : ℝ} (ha : 0 < a) :
    OMA.S_mo_3471.branchTime a = (4 - a ^ 2) / 2 + (Real.log a - Real.log 2) := by
  unfold OMA.S_mo_3471.branchTime
  rw [Real.log_div ha.ne' (by norm_num)]

lemma bt_lip {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha3 : a ≤ 3) (hb3 : b ≤ 3) :
    |OMA.S_mo_3471.branchTime a - OMA.S_mo_3471.branchTime b| ≤ 4 * |a - b| := by
  rw [bt_eq (by linarith), bt_eq (by linarith)]
  have e : (4 - a ^ 2) / 2 + (Real.log a - Real.log 2) - ((4 - b ^ 2) / 2 + (Real.log b - Real.log 2))
      = (b - a) * ((a + b) / 2) + (Real.log a - Real.log b) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_sub_comm b a, abs_of_nonneg (by linarith : 0 ≤ (a + b) / 2)]
  have := log_abs_le ha hb
  nlinarith [abs_nonneg (a - b)]

lemma bt_one : OMA.S_mo_3471.branchTime 1 = OMA.S_mo_3471.halfSlowPeriod := by
  rw [bt_eq one_pos]
  unfold OMA.S_mo_3471.halfSlowPeriod
  simp
  ring

lemma W_zero_deriv {g : ℝ} {y : ℝ → ℝ} {t : ℝ} (h : deriv y t = 0) : W g y t = F (y t) := by
  unfold W; rw [h]; simp

lemma W_end {g : ℝ} {y : ℝ → ℝ} {s : ℝ} (h : HalfTurn g y s) : W g y s = -(deriv y 0 / g) := by
  unfold W
  rw [h.2.2.2.2.1, h.2.2.2.2.2.2]
  unfold F
  ring

end time_asymptotics

/-- L15: half-period and level-crossing times in slow time. -/
theorem time_asymptotics :
    (∀ ε : ℝ, 0 < ε → ∃ G : ℝ, 0 < G ∧ ∀ g : ℝ, G ≤ g → ∀ (y : ℝ → ℝ) (s : ℝ),
      HalfTurn g y s → |s / g - OMA.S_mo_3471.halfSlowPeriod| ≤ ε) ∧
    (∀ u ∈ Set.Ioo (1 : ℝ) 2, ∀ ε : ℝ, 0 < ε → ∃ G : ℝ, 0 < G ∧ ∀ g : ℝ, G ≤ g →
      ∀ (y : ℝ → ℝ) (s : ℝ), HalfTurn g y s → ∀ t ∈ Set.Icc 0 s, W g y t = F u →
        |t / g - OMA.S_mo_3471.branchTime u| ≤ ε) := by
  constructor
  · intro ε hε
    set e := min (ε / 22) 1 with he
    have he0 : 0 < e := lt_min (by positivity) one_pos
    have he1 : e ≤ 1 := min_le_right _ _
    have he2 : e ≤ ε / 22 := min_le_left _ _
    obtain ⟨η, hη0, hηe, hη8, G1, hG1, H1⟩ := descent_clock e he0
    obtain ⟨G2, hG2, H2⟩ := w0_upper e he0
    refine ⟨max (max G1 G2) (max 1 (22 / ε)), by positivity, ?_⟩
    intro g hgG y s h
    have hgG1 : G1 ≤ g := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hgG
    have hgG2 : G2 ≤ g := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hgG
    have hg1 : 1 ≤ g := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hgG
    have hg22 : 22 / ε ≤ g := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hgG
    have hg : 0 < g := by linarith
    obtain ⟨tm, te, htm0, htmte, htes, hdtm, hytm, hyte, hneg, hbig⟩ := H1 g hgG1 y s h
    obtain ⟨hw0, -⟩ := H2 g hgG2 y s h
    obtain ⟨-, -, hte1, hWte⟩ := hbig te ⟨htmte.le, le_rfl⟩
    rw [hyte] at hte1 hWte
    have hbtl := L3471.time_asymptotics.bt_lip (a := 1 + η) (b := 1) (by linarith) le_rfl (by linarith) (by norm_num)
    rw [L3471.time_asymptotics.bt_one, show 1 + η - 1 = η by ring, abs_of_pos hη0] at hbtl
    have hWs := L3471.time_asymptotics.W_end h
    have hF : F (1 + η) = -2 / 3 + η ^ 2 + η ^ 3 / 3 := by unfold F; ring
    rw [hF] at hWte
    have hWte' := (abs_le.mp hWte).2
    have hη2 : η ^ 2 ≤ η * (1 / 8) := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left hη8 hη0.le
    have hη3 : η ^ 3 ≤ η ^ 2 * (1 / 8) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left hη8 (by positivity)
    have hηe' : e * η ≤ e * (1 / 8) := mul_le_mul_of_nonneg_left hη8 he0.le
    have hWte2 : W g y te ≤ -1 / 2 := by linarith
    have hfold := fold_time hg h (a := te) ⟨(htm0.trans htmte).le, htes.le⟩
      (hneg te ⟨htmte, htes⟩) hWte2
    have hbt1 := abs_le.mp hbtl
    have hte1' := abs_le.mp hte1
    have hgsq : 1 / g ^ 2 ≤ ε / 22 := by
      have h22 : 22 ≤ ε * g := by
        have := (div_le_iff₀ hε).mp hg22
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : ε * g ≤ ε * g ^ 2 := by
        rw [pow_two]
        have := mul_le_mul_of_nonneg_left hg1 (le_of_lt (mul_pos hε hg))
        linarith
      linarith
    have hsplit : s / g = te / g + (s - te) / g := by ring
    have hlow : te / g < s / g := div_lt_div_of_pos_right htes hg
    rw [abs_le]
    constructor
    · linarith
    · linarith
  · intro u hu ε hε
    set e := min (ε / 3) (min ((u - 1) / 4) ((2 - u) / 2)) with he
    have hu1 : 0 < u - 1 := by linarith [hu.1]
    have hu2 : 0 < 2 - u := by linarith [hu.2]
    have he0 : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have heε : e ≤ ε / 3 := min_le_left _ _
    have heu1 : e ≤ (u - 1) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have heu2 : e ≤ (2 - u) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨η, hη0, hηe, hη8, G1, hG1, H1⟩ := descent_clock e he0
    refine ⟨G1, hG1, ?_⟩
    intro g hgG y s h t ht hWt
    have hg : 0 < g := by linarith
    obtain ⟨tm, te, htm0, htmte, htes, hdtm, hytm, hyte, hneg, hbig⟩ := H1 g hgG y s h
    have hanti := (sol_basic hg h.1).2.2.2.2.2.2 0 s h.2.2.2.2.2.1
    have htmI : tm ∈ Set.Icc 0 s := ⟨htm0.le, (htmte.trans htes).le⟩
    have hteI : te ∈ Set.Icc 0 s := ⟨(htm0.trans htmte).le, htes.le⟩
    obtain ⟨-, hytm3, -, -⟩ := hbig tm ⟨le_rfl, htmte.le⟩
    have hWtm := L3471.time_asymptotics.W_zero_deriv (g := g) hdtm
    have hFu : F u < F (y tm) := by
      have := L3471.time_asymptotics.F_gap (η := u - 1) hu1.le (by linarith) (by linarith : u ≤ y tm)
      have : 0 < 2 * (u - 1) * (y tm - u) := by
        have : 0 < y tm - u := by linarith
        positivity
      linarith
    have htm_le : tm ≤ t := by
      by_contra hc
      have := hanti ht htmI (lt_of_not_ge hc)
      linarith
    obtain ⟨-, -, -, hWte⟩ := hbig te ⟨htmte.le, le_rfl⟩
    rw [hyte] at hWte
    have hgap := L3471.time_asymptotics.F_gap (η := η) (a := 1 + η) (b := u) hη0.le le_rfl (by linarith)
    have hWte' := (abs_le.mp hWte).2
    have hte_lt : W g y te < F u := by
      have : e * η < 2 * η * (u - (1 + η)) := by nlinarith
      linarith
    have ht_le : t ≤ te := by
      by_contra hc
      have := hanti hteI ht (lt_of_not_ge hc)
      linarith
    obtain ⟨hyt1, hyt3, hbt, hWF⟩ := hbig t ⟨htm_le, ht_le⟩
    rw [hWt] at hWF
    have hg2 := L3471.time_asymptotics.F_abs_gap (η := η) hη0.le (by linarith : 1 + η ≤ y t) (by linarith : 1 + η ≤ u)
    have hdiff : |u - y t| ≤ e / 2 := by
      have : 2 * η * |u - y t| ≤ e * η := hg2.trans hWF
      nlinarith [abs_nonneg (u - y t)]
    have hl := L3471.time_asymptotics.bt_lip (a := u) (b := y t) (by linarith) (by linarith) (by linarith) hyt3
    have := abs_sub_le (t / g) (OMA.S_mo_3471.branchTime (y t)) (OMA.S_mo_3471.branchTime u)
    rw [abs_sub_comm (OMA.S_mo_3471.branchTime (y t))] at this
    linarith

/-! Part III: Fourier coefficients -/

/-- L16: antiperiodicity reduces the coefficient to a half period. -/
theorem coeff_halfturn {x : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hc : Continuous x)
    (hanti : ∀ t, x (t + s) = -x t) (n : ℤ) :
    OMA.S_mo_3471.coefficient x (2 * s) n =
      if Even n then 0 else (1 / (s : ℂ)) * ∫ t in (0 : ℝ)..s,
        (x t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s : ℂ)) := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set e : ℝ → ℂ := fun t => (x t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s : ℂ)) with he
  have hcont : Continuous e := by
    simp only [he]; fun_prop
  have hcoef : OMA.S_mo_3471.coefficient x (2 * s) n = (1 / (2 * (s : ℂ))) * ∫ t in (0:ℝ)..(2 * s), e t := by
    unfold OMA.S_mo_3471.coefficient
    push_cast
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [he]
    congr 2
    field_simp
  have hshift : ∀ t, e (t + s) = -((-1 : ℂ) ^ n) * e t := by
    intro t
    simp only [he]
    rw [hanti t]
    have : -Complex.I * (Real.pi : ℂ) * (n : ℂ) * ((t + s : ℝ) : ℂ) / (s : ℂ) =
        -Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s : ℂ) + (n : ℂ) * (-(Real.pi * Complex.I)) := by
      push_cast
      field_simp
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul, Complex.exp_neg_pi_mul_I]
    push_cast
    ring
  have hsplit : (∫ t in (0:ℝ)..(2 * s), e t) = (∫ t in (0:ℝ)..s, e t) + ∫ t in s..(2 * s), e t :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have hsecond : (∫ t in s..(2 * s), e t) = -((-1 : ℂ) ^ n) * ∫ t in (0:ℝ)..s, e t := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := s) e s
    rw [zero_add, show s + s = 2 * s by ring] at this
    rw [← this, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    exact hshift t
  rw [hcoef, hsplit, hsecond]
  rcases Int.even_or_odd n with hn | hn
  · rw [if_pos hn, hn.neg_one_zpow]
    ring
  · rw [if_neg (Int.not_even_iff_odd.2 hn), hn.neg_one_zpow]
    field_simp
    ring

/-- L17: change of variables `t ↦ W t` on a half-turn. -/
theorem w_substitution {g : ℝ} {y : ℝ → ℝ} {s : ℝ} (hg : 0 < g) (h : HalfTurn g y s) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc (W g y s) (W g y 0)) ∧
      (∀ v ∈ Set.Icc (W g y s) (W g y 0), θ v ∈ Set.Icc 0 s ∧ W g y (θ v) = v) ∧
      ∀ n : ℤ, (1 / (s : ℂ)) * ∫ t in (0 : ℝ)..s,
          (y t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s : ℂ)) =
        ((g / s : ℝ) : ℂ) * ∫ v in (W g y s)..(W g y 0),
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ v : ℂ) / (s : ℂ)) := by
  obtain ⟨hsol, -, -, hs, -, hpos, -⟩ := h
  obtain ⟨hyc, -, -, -, hW, -, hanti⟩ := sol_basic hg hsol
  have hWa : StrictAntiOn (W g y) (Set.Icc 0 s) := hanti 0 s hpos
  have hWc : Continuous (W g y) := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  set c : ℝ → ℝ := fun t => max 0 (min t s) with hc
  have hcI : ∀ t, c t ∈ Set.Icc 0 s := fun t =>
    ⟨le_max_left _ _, max_le hs.le (min_le_right _ _)⟩
  have hcid : ∀ t ∈ Set.Icc 0 s, c t = t := fun t ht => by
    simp only [hc, min_eq_left ht.2, max_eq_right ht.1]
  have hcc : Continuous c := by simp only [hc]; fun_prop
  have hcm : ∀ a b, a ≤ b → c a ≤ c b ∧ c b - c a ≤ b - a := by
    intro a b hab
    simp only [hc]
    constructor
    · exact max_le_max le_rfl (min_le_min_right _ hab)
    · rcases le_total a s with h1 | h1 <;> rcases le_total b s with h2 | h2 <;>
        rcases le_total 0 a with h3 | h3 <;> rcases le_total 0 b with h4 | h4 <;>
        simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, max_eq_right hs.le, *] <;> linarith
  set P : ℝ → ℝ := fun t => -(W g y (c t)) + (t - c t) with hP
  have hPc : Continuous P := by
    simp only [hP]
    exact (hWc.comp hcc).neg.add (continuous_id.sub hcc)
  have hPm : StrictMono P := by
    intro a b hab
    obtain ⟨h1, h2⟩ := hcm a b hab.le
    simp only [hP]
    rcases h1.lt_or_eq with h1 | h1
    · have := hWa (hcI a) (hcI b) h1
      linarith
    · rw [h1]
      linarith
  have hP0 : ∀ t, t ≤ 0 → P t = -(W g y 0) + t := by
    intro t ht
    have : c t = 0 := by simp only [hc]; exact max_eq_left (min_le_of_left_le ht)
    simp only [hP, this]; ring
  have hPs : ∀ t, s ≤ t → P t = -(W g y s) + (t - s) := by
    intro t ht
    have : c t = s := by simp only [hc]; rw [min_eq_right ht, max_eq_right hs.le]
    simp only [hP, this]
  have hPI : ∀ t ∈ Set.Icc 0 s, P t = -(W g y t) := by
    intro t ht
    simp only [hP, hcid t ht]; ring
  have hsurj : Function.Surjective P := by
    intro v
    have h1 := intermediate_value_univ (-(|v| + |W g y 0|) - 1) (s + |v| + |W g y s| + 1) hPc
    apply h1
    constructor
    · rw [hP0 _ (by linarith [abs_nonneg v, abs_nonneg (W g y 0)])]
      linarith [neg_abs_le v, neg_abs_le (W g y 0)]
    · rw [hPs _ (by linarith [abs_nonneg v, abs_nonneg (W g y s)])]
      linarith [le_abs_self v, le_abs_self (W g y s)]
  set e := StrictMono.orderIsoOfSurjective P hPm hsurj with he
  have heP : ∀ t, e t = P t := fun t => rfl
  set θ : ℝ → ℝ := fun v => e.symm (-v) with hθ
  have hθc : Continuous θ := e.symm.continuous.comp continuous_neg
  have hPθ : ∀ v, P (θ v) = -v := by
    intro v
    rw [← heP]
    exact e.apply_symm_apply (-v)
  have hθW : ∀ t ∈ Set.Icc 0 s, θ (W g y t) = t := by
    intro t ht
    simp only [hθ]
    rw [← hPI t ht, ← heP]
    exact e.symm_apply_apply t
  have hθI : ∀ v ∈ Set.Icc (W g y s) (W g y 0), θ v ∈ Set.Icc 0 s ∧ W g y (θ v) = v := by
    intro v hv
    have hmem : θ v ∈ Set.Icc 0 s := by
      constructor
      · by_contra hlt
        rw [not_le] at hlt
        have := hPθ v
        rw [hP0 _ hlt.le] at this
        linarith [hv.2]
      · by_contra hlt
        rw [not_le] at hlt
        have := hPθ v
        rw [hPs _ hlt.le] at this
        linarith [hv.1]
    refine ⟨hmem, ?_⟩
    have := hPθ v
    rw [hPI _ hmem] at this
    linarith
  refine ⟨θ, hθc.continuousOn, hθI, ?_⟩
  intro n
  set ψ : ℝ → ℂ := fun v =>
    Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ v : ℂ) / (s : ℂ)) with hψ
  have hψc : Continuous ψ := by simp only [hψ]; fun_prop
  have hsub := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := s)
    (f' := fun t => -(y t) / g) (fun t _ => hW t)
    (by fun_prop : Continuous fun t => -(y t) / g).continuousOn hψc
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hcongr : (∫ t in (0 : ℝ)..s,
      (y t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s : ℂ))) =
      ∫ t in (0 : ℝ)..s, (-(g : ℂ)) * ((-(y t) / g) • (ψ ∘ W g y) t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hs.le] at ht
    simp only [Function.comp, hψ, hθW t ht, Complex.real_smul]
    push_cast
    field_simp
  rw [hcongr, intervalIntegral.integral_const_mul, hsub,
    intervalIntegral.integral_symm (W g y s) (W g y 0)]
  push_cast
  field_simp

/-- L18: change of variables `v = F u` on the branch. -/
theorem F_substitution (φ : ℝ → ℂ) (hφ : ContinuousOn φ (Set.Icc (-(2 / 3)) (2 / 3))) :
    ∫ v in (-(2 / 3) : ℝ)..(2 / 3), φ v = ∫ u in (1 : ℝ)..2, ((u ^ 2 - 1 : ℝ) : ℂ) * φ (F u) := by
  have hF : ∀ x ∈ Set.uIcc (1:ℝ) 2, HasDerivAt F (x ^ 2 - 1) x := by
    intro x _
    show HasDerivAt (fun u : ℝ => u ^ 3 / 3 - u) _ x
    exact (((hasDerivAt_pow 3 x).div_const 3).sub (hasDerivAt_id' x)).congr_deriv
      (by norm_num)
  have himg : F '' Set.uIcc 1 2 ⊆ Set.Icc (-(2/3)) (2/3) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Set.uIcc_of_le (by norm_num)] at hu
    obtain ⟨h1, h2⟩ := hu
    unfold F
    constructor
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1))
        (by linarith : (0:ℝ) ≤ u + 2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (u + 1))]
  have key := intervalIntegral.integral_deriv_smul_comp' hF
    (by fun_prop : Continuous fun x : ℝ => x ^ 2 - 1).continuousOn (hφ.mono himg)
  have h1 : F 1 = -(2/3) := by unfold F; norm_num
  have h2 : F 2 = 2/3 := by unfold F; norm_num
  rw [h1, h2] at key
  rw [← key]
  apply intervalIntegral.integral_congr
  intro u _
  simp [Complex.real_smul]

/-- L19: dominated convergence on the branch. -/
theorem level_integral_tendsto (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (θ : ℝ → ℝ → ℝ)
    (hx : ∀ g, 0 < g → HalfTurn g (x g) (s g))
    (hθ : ∀ g, 0 < g → ∀ u ∈ Set.Ioo (1 : ℝ) 2,
      θ g (F u) ∈ Set.Icc 0 (s g) ∧ W g (x g) (θ g (F u)) = F u)
    (hcont : ∀ g, 0 < g → ContinuousOn (θ g) (Set.Icc (-(2 / 3)) (2 / 3))) (n : ℤ) :
    Tendsto (fun g => ∫ u in (1 : ℝ)..2, ((u ^ 2 - 1 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ g (F u) : ℂ) / (s g : ℂ)))
      atTop (nhds (∫ u in (1 : ℝ)..2, ((u ^ 2 - 1 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) *
          (OMA.S_mo_3471.branchTime u : ℂ) / (OMA.S_mo_3471.halfSlowPeriod : ℂ)))) := by
  have hta := time_asymptotics
  have hh : 0 < OMA.S_mo_3471.halfSlowPeriod := by
    unfold OMA.S_mo_3471.halfSlowPeriod
    have := Real.log_two_lt_d9
    linarith
  have hs_lim : Tendsto (fun g => s g / g) atTop (nhds OMA.S_mo_3471.halfSlowPeriod) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨G, hG, H⟩ := hta.1 (ε / 2) (by positivity)
    refine ⟨G, fun g hg => ?_⟩
    rw [Real.dist_eq]
    have := H g hg (x g) (s g) (hx g (by linarith))
    linarith
  have hθ_lim : ∀ u ∈ Set.Ioo (1 : ℝ) 2,
      Tendsto (fun g => θ g (F u) / g) atTop (nhds (OMA.S_mo_3471.branchTime u)) := by
    intro u hu
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨G, hG, H⟩ := hta.2 u hu (ε / 2) (by positivity)
    refine ⟨G, fun g hg => ?_⟩
    rw [Real.dist_eq]
    have hg0 : 0 < g := by linarith
    have := H g hg (x g) (s g) (hx g hg0) _ (hθ g hg0 u hu).1 (hθ g hg0 u hu).2
    linarith
  have hratio : ∀ u ∈ Set.Ioo (1 : ℝ) 2, Tendsto (fun g => θ g (F u) / s g) atTop
      (nhds (OMA.S_mo_3471.branchTime u / OMA.S_mo_3471.halfSlowPeriod)) := by
    intro u hu
    have := (hθ_lim u hu).div hs_lim hh.ne'
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    exact div_div_div_cancel_right₀ hg.ne' _ _
  have key : ∀ a b : ℝ, ∀ u : ℝ, ((u ^ 2 - 1 : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (a : ℂ) / (b : ℂ)) =
      ((u ^ 2 - 1 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * ((a / b : ℝ) : ℂ)) := by
    intro a b u
    rw [Complex.ofReal_div]
    ring_nf
  have hnorm : ∀ u r : ℝ, ‖((u ^ 2 - 1 : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (r : ℂ))‖ = |u ^ 2 - 1| := by
    intro u r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -Complex.I * (Real.pi : ℂ) * (n : ℂ) * (r : ℂ) = ((-(Real.pi * n * r) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmaps : Set.MapsTo F (Set.Icc 1 2) (Set.Icc (-(2 / 3)) (2 / 3)) := by
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    unfold F
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
  have hFc : Continuous F := by unfold F; fun_prop
  have hIoc : Set.uIoc (1 : ℝ) 2 = Set.Ioc 1 2 := Set.uIoc_of_le (by norm_num)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 3) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    have hc : ContinuousOn (fun u => θ g (F u)) (Set.Icc 1 2) :=
      (hcont g hg).comp hFc.continuousOn hmaps
    have hc2 : ContinuousOn (fun u => ((u ^ 2 - 1 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ g (F u) : ℂ) / (s g : ℂ)))
        (Set.Icc 1 2) := by
      have hc' : ContinuousOn (fun u => (θ g (F u) : ℂ)) (Set.Icc 1 2) :=
        Complex.continuous_ofReal.comp_continuousOn hc
      fun_prop
    refine hc2.mono ?_
    rw [hIoc]
    exact Set.Ioc_subset_Icc_self
  · refine Eventually.of_forall (fun g => MeasureTheory.ae_of_all _ (fun u hu => ?_))
    rw [key, hnorm]
    rw [hIoc] at hu
    obtain ⟨h1, h2⟩ := hu
    rw [abs_le]
    constructor <;> nlinarith
  · filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (2 : ℝ)] with u hu2 hu
    rw [hIoc] at hu
    have hu' : u ∈ Set.Ioo (1 : ℝ) 2 := ⟨hu.1, lt_of_le_of_ne hu.2 hu2⟩
    refine Tendsto.congr (fun g => (key _ _ u).symm) ?_
    rw [key]
    have hφ : Continuous (fun r : ℝ => ((u ^ 2 - 1 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (r : ℂ))) := by fun_prop
    exact (hφ.tendsto _).comp (hratio u hu')

namespace halfturn_limit

theorem norm_psi_le (θ s : ℝ) (n : ℤ) :
    ‖Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ : ℂ) / (s : ℂ))‖ ≤ 1 := by
  have h : -Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ : ℂ) / (s : ℂ) =
      ((-(Real.pi * n * θ / s) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem hsp_pos : 0 < OMA.S_mo_3471.halfSlowPeriod := by
  unfold OMA.S_mo_3471.halfSlowPeriod
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

theorem w0_tendsto (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (hx : ∀ g, 0 < g → HalfTurn g (x g) (s g)) :
    Tendsto (fun g => deriv (x g) 0 / g) atTop (nhds (2 / 3)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨G, hG, hGb⟩ := w0_upper (δ / 2) (by linarith)
  refine ⟨G, fun g hg => ?_⟩
  have hg0 : 0 < g := lt_of_lt_of_le hG hg
  have h1 := (hGb g hg (x g) (s g) (hx g hg0)).1
  have h2 := w0_gt hg0 (hx g hg0)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem ratio_tendsto (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (hx : ∀ g, 0 < g → HalfTurn g (x g) (s g)) :
    Tendsto (fun g => g / s g) atTop (nhds (1 / OMA.S_mo_3471.halfSlowPeriod)) := by
  have h1 : Tendsto (fun g => s g / g) atTop (nhds OMA.S_mo_3471.halfSlowPeriod) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨G, hG, hGb⟩ := time_asymptotics.1 (ε / 2) (by linarith)
    refine ⟨G, fun g hg => ?_⟩
    have := hGb g hg (x g) (s g) (hx g (lt_of_lt_of_le hG hg))
    rw [Real.dist_eq]
    linarith
  have h2 := h1.inv₀ (ne_of_gt hsp_pos)
  rw [one_div]
  refine h2.congr' (Eventually.of_forall fun g => ?_)
  simp only [inv_div]

theorem F_mem {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) : F u ∈ Set.Icc (-(2 / 3)) (2 / 3) := by
  obtain ⟨h1, h2⟩ := hu
  unfold F
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (u - 1)) (by linarith : (0 : ℝ) ≤ u + 2)]
  · nlinarith [mul_nonneg (sq_nonneg (u + 1)) (by linarith : (0 : ℝ) ≤ 2 - u)]

end halfturn_limit

/-- L20: the half-period integral converges to the branch integral. -/
theorem halfturn_limit (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (hx : ∀ g, 0 < g → HalfTurn g (x g) (s g))
    (n : ℤ) :
    Tendsto (fun g => (1 / (s g : ℂ)) * ∫ t in (0 : ℝ)..(s g),
        (x g t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s g : ℂ)))
      atTop (nhds ((1 / (OMA.S_mo_3471.halfSlowPeriod : ℂ)) * ∫ u : ℝ in (1 : ℝ)..2,
        ((u ^ 2 - 1 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) *
          (OMA.S_mo_3471.branchTime u : ℂ) / (OMA.S_mo_3471.halfSlowPeriod : ℂ)))) := by
  have hex : ∀ g : ℝ, 0 < g → ∃ θ : ℝ → ℝ,
      ContinuousOn θ (Set.Icc (W g (x g) (s g)) (W g (x g) 0)) ∧
      (∀ v ∈ Set.Icc (W g (x g) (s g)) (W g (x g) 0),
        θ v ∈ Set.Icc 0 (s g) ∧ W g (x g) (θ v) = v) ∧
      ∀ n : ℤ, (1 / (s g : ℂ)) * ∫ t in (0 : ℝ)..(s g),
          (x g t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s g : ℂ)) =
        ((g / s g : ℝ) : ℂ) * ∫ v in (W g (x g) (s g))..(W g (x g) 0),
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ v : ℂ) / (s g : ℂ)) :=
    fun g hg => w_substitution hg (hx g hg)
  choose! θ hθc hθW hθI using hex
  set w0 : ℝ → ℝ := fun g => deriv (x g) 0 / g with hw0def
  set ψ : ℝ → ℝ → ℂ := fun g v =>
    Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ g v : ℂ) / (s g : ℂ)) with hψdef
  have hW0 : ∀ g, 0 < g → W g (x g) 0 = w0 g := by
    intro g hg
    simp [W, w0, (hx g hg).2.1, F]
  have hWs : ∀ g, 0 < g → W g (x g) (s g) = -w0 g := by
    intro g hg
    obtain ⟨_, _, _, _, hys, _, hds⟩ := hx g hg
    simp [W, w0, hys, hds, F, neg_div]
  have hw0gt : ∀ g, 0 < g → 2 / 3 < w0 g := fun g hg => w0_gt hg (hx g hg)
  have hψc : ∀ g, 0 < g → ContinuousOn (ψ g) (Set.Icc (-w0 g) (w0 g)) := by
    intro g hg
    have h1 := hθc g hg
    rw [hW0 g hg, hWs g hg] at h1
    have h2 : ContinuousOn (fun v => (θ g v : ℂ)) (Set.Icc (-w0 g) (w0 g)) :=
      Complex.continuous_ofReal.comp_continuousOn h1
    exact ((continuousOn_const.mul h2).div_const (s g : ℂ)).cexp
  have hsub : ∀ g, 0 < g → Set.Icc (-(2 / 3) : ℝ) (2 / 3) ⊆ Set.Icc (-w0 g) (w0 g) := by
    intro g hg
    have := hw0gt g hg
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  -- pieces
  set A : ℝ → ℂ := fun g => ∫ v in (-w0 g)..(-(2 / 3) : ℝ), ψ g v with hAdef
  set B : ℝ → ℂ := fun g => ∫ v in (2 / 3 : ℝ)..(w0 g), ψ g v with hBdef
  set M : ℝ → ℂ := fun g => ∫ u in (1 : ℝ)..2, ((u ^ 2 - 1 : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (θ g (F u) : ℂ) / (s g : ℂ)) with hMdef
  have hsplit : ∀ g, 0 < g → (1 / (s g : ℂ)) * ∫ t in (0 : ℝ)..(s g),
      (x g t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s g : ℂ)) =
      ((g / s g : ℝ) : ℂ) * (A g + M g + B g) := by
    intro g hg
    rw [hθI g hg n, hW0 g hg, hWs g hg]
    congr 1
    have hw := hw0gt g hg
    have hc := hψc g hg
    have i1 : IntervalIntegrable (ψ g) MeasureTheory.volume (-w0 g) (-(2 / 3)) :=
      (hc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have i2 : IntervalIntegrable (ψ g) MeasureTheory.volume (-(2 / 3)) (2 / 3) :=
      (hc.mono (hsub g hg)).intervalIntegrable_of_Icc (by linarith)
    have i3 : IntervalIntegrable (ψ g) MeasureTheory.volume (2 / 3) (w0 g) :=
      (hc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have hM : ∫ v in (-(2 / 3) : ℝ)..(2 / 3), ψ g v = M g :=
      F_substitution (ψ g) (hc.mono (hsub g hg))
    show (∫ v in (-w0 g)..(w0 g), ψ g v) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
      ← intervalIntegral.integral_add_adjacent_intervals i2 i3, hM]
    ring
  have hA : Tendsto A atTop (nhds 0) := by
    have hw := L3471.halfturn_limit.w0_tendsto x s hx
    have h0 : Tendsto (fun g => w0 g - 2 / 3) atTop (nhds 0) := by
      have := hw.sub_const (2 / 3 : ℝ)
      simpa using this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -w0 g) (b := -(2 / 3)) (C := 1) (f := ψ g)
      (fun v _ => L3471.halfturn_limit.norm_psi_le (θ g v) (s g) n)
    have hw' := hw0gt g hg
    rw [abs_of_nonneg (by linarith)] at hb
    linarith
  have hB : Tendsto B atTop (nhds 0) := by
    have hw := L3471.halfturn_limit.w0_tendsto x s hx
    have h0 : Tendsto (fun g => w0 g - 2 / 3) atTop (nhds 0) := by
      have := hw.sub_const (2 / 3 : ℝ)
      simpa using this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 2 / 3) (b := w0 g) (C := 1) (f := ψ g)
      (fun v _ => L3471.halfturn_limit.norm_psi_le (θ g v) (s g) n)
    have hw' := hw0gt g hg
    rw [abs_of_nonneg (by linarith)] at hb
    linarith
  have hMt := level_integral_tendsto x s θ hx
    (fun g hg u hu => hθW g hg (F u) (by
      rw [hW0 g hg, hWs g hg]
      exact hsub g hg (L3471.halfturn_limit.F_mem (Set.Ioo_subset_Icc_self hu))))
    (fun g hg => by
      have h1 := hθc g hg
      rw [hW0 g hg, hWs g hg] at h1
      exact h1.mono (hsub g hg)) n
  have hR : Tendsto (fun g => ((g / s g : ℝ) : ℂ)) atTop
      (nhds ((1 / OMA.S_mo_3471.halfSlowPeriod : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (L3471.halfturn_limit.ratio_tendsto x s hx)
  have hall := hR.mul ((hA.add hMt).add hB)
  have hev : (fun g => ((g / s g : ℝ) : ℂ) * (A g + M g + B g)) =ᶠ[atTop]
      (fun g => (1 / (s g : ℂ)) * ∫ t in (0 : ℝ)..(s g),
        (x g t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) / (s g : ℂ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    exact (hsplit g hg).symm
  have hall' := hall.congr' hev
  convert hall' using 2
  push_cast
  ring

end

end L3471

theorem OMA.solution : type_of% @OMA.S_mo_3471.main := by
  intro x T hx n
  have hex : ∀ g : ℝ, 0 < g → ∃ s : ℝ, L3471.HalfTurn g (x g) s ∧ T g = 2 * s ∧
      ∀ t, x g (t + s) = -x g t := fun g hg => L3471.cycle_structure hg (hx g hg)
  choose! s hs using hex
  have hcoef : ∀ g : ℝ, 0 < g → OMA.S_mo_3471.coefficient (x g) (T g) n =
      if Even n then 0 else (1 / (s g : ℂ)) * ∫ t in (0 : ℝ)..(s g),
        (x g t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) /
          (s g : ℂ)) := by
    intro g hg
    obtain ⟨hH, hT, hanti⟩ := hs g hg
    rw [hT]
    exact L3471.coeff_halfturn hH.2.2.2.1 hH.1.1.continuous hanti n
  have hev : ∀ᶠ g in atTop, OMA.S_mo_3471.coefficient (x g) (T g) n =
      if Even n then 0 else (1 / (s g : ℂ)) * ∫ t in (0 : ℝ)..(s g),
        (x g t : ℂ) * Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) /
          (s g : ℂ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    exact hcoef g hg
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  unfold OMA.S_mo_3471.limitCoefficient
  by_cases hn : Even n
  · simp only [hn, if_true]
    exact tendsto_const_nhds
  · simp only [hn, if_false]
    exact L3471.halfturn_limit x s (fun g hg => (hs g hg).1) n
