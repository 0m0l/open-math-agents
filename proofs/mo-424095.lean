import OMAStatements.S_mo_424095
import Mathlib

open scoped ComplexConjugate

namespace OMA.X424095

open OMA.S_mo_424095

/-! ## Basic facts on the disc, the circle and the scale `k = √(1/2)` -/

theorem normDisc (x : Disc) : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2

theorem normCircle (x : Circle1) : ‖(x : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

theorem conj_mul_of_norm (z : ℂ) (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem mul_conj_of_norm (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_comm]; exact conj_mul_of_norm z h

/-- The scale factor `√(1/2)`. -/
noncomputable def k : ℝ := Real.sqrt (1 / 2)

theorem k_pos : 0 < k := Real.sqrt_pos.mpr (by norm_num)

theorem k_sq : k ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

/-- The radial profile `√(1 - t²/2)`. -/
noncomputable def prof (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2 / 2)

theorem prof_sq (t : ℝ) (ht : |t| ≤ 1) : prof t ^ 2 = 1 - t ^ 2 / 2 := by
  apply Real.sq_sqrt
  have : t ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg t]
  linarith

theorem prof_nonneg (t : ℝ) : 0 ≤ prof t := Real.sqrt_nonneg _

theorem prof_pos (t : ℝ) (ht : |t| ≤ 1) : 0 < prof t := by
  apply Real.sqrt_pos.mpr
  have : t ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg t]
  linarith

theorem prof_one : prof 1 = k := by
  unfold prof k; norm_num

theorem norm_ofReal_nonneg (r : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

/-! ## The two solid tori inside the round sphere -/

theorem memA (x : Disc × Circle1) :
    ‖(k : ℂ) * (x.1 : ℂ) * conj (x.2 : ℂ)‖ ^ 2 +
      ‖(prof ‖(x.1 : ℂ)‖ : ℂ) * (x.2 : ℂ)‖ ^ 2 = 1 := by
  have h1 := normDisc x.1
  have h2 := normCircle x.2
  rw [norm_mul, norm_mul, Complex.norm_conj, h2, norm_mul, h2,
    norm_ofReal_nonneg _ k_pos.le, norm_ofReal_nonneg _ (prof_nonneg _), mul_one, mul_one,
    mul_pow, k_sq, prof_sq _ (by rw [abs_norm]; exact h1)]
  ring

theorem memB (y : Circle1 × Disc) :
    ‖(prof ‖(y.2 : ℂ)‖ : ℂ) * (y.1 : ℂ)‖ ^ 2 +
      ‖(k : ℂ) * conj (y.1 : ℂ) * (y.2 : ℂ)‖ ^ 2 = 1 := by
  have h1 := normCircle y.1
  have h2 := normDisc y.2
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, h1,
    norm_ofReal_nonneg _ k_pos.le, norm_ofReal_nonneg _ (prof_nonneg _), mul_one, mul_one,
    mul_pow, k_sq, prof_sq _ (by rw [abs_norm]; exact h2)]
  ring

/-- The re-glued solid torus `B² × S¹`, placed as `|a|² ≤ 1/2`. -/
noncomputable def fA (x : Disc × Circle1) : RoundThreeSphere :=
  ⟨((k : ℂ) * (x.1 : ℂ) * conj (x.2 : ℂ), (prof ‖(x.1 : ℂ)‖ : ℂ) * (x.2 : ℂ)), memA x⟩

/-- The exterior `S¹ × B²`, placed as `|b|² ≤ 1/2`. -/
noncomputable def fB (y : Circle1 × Disc) : RoundThreeSphere :=
  ⟨((prof ‖(y.2 : ℂ)‖ : ℂ) * (y.1 : ℂ), (k : ℂ) * conj (y.1 : ℂ) * (y.2 : ℂ)), memB y⟩

noncomputable def F : TwoSolidTori → RoundThreeSphere := Sum.elim fA fB

theorem prof_cont : Continuous prof := by
  unfold prof; fun_prop

theorem F_cont : Continuous F := by
  apply Continuous.sumElim
  · apply Continuous.subtype_mk
    have : Continuous fun x : Disc × Circle1 => prof ‖(x.1 : ℂ)‖ :=
      prof_cont.comp (by fun_prop)
    fun_prop
  · apply Continuous.subtype_mk
    have : Continuous fun y : Circle1 × Disc => prof ‖(y.2 : ℂ)‖ :=
      prof_cont.comp (by fun_prop)
    fun_prop

/-! ## Injectivity on each solid torus -/

theorem injA (x x' : Disc × Circle1) (h : fA x = fA x') : x = x' := by
  obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := x
  obtain ⟨⟨z', hz'⟩, ⟨w', hw'⟩⟩ := x'
  have nz : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have nz' : ‖z'‖ ≤ 1 := mem_closedBall_zero_iff.mp hz'
  have nw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have nw' : ‖w'‖ = 1 := mem_sphere_zero_iff_norm.mp hw'
  simp only [fA, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := congrArg norm h1
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, nw, nw',
    norm_ofReal_nonneg _ k_pos.le] at e1
  have ezz : ‖z‖ = ‖z'‖ := by
    have := k_pos
    have : k * ‖z‖ = k * ‖z'‖ := by simpa using e1
    exact mul_left_cancel₀ k_pos.ne' this
  rw [ezz] at h2
  have pp : (prof ‖z'‖ : ℂ) ≠ 0 := by
    exact_mod_cast (prof_pos _ (by rw [abs_norm]; exact nz')).ne'
  have ew : w = w' := mul_left_cancel₀ pp h2
  subst ew
  have kk : (k : ℂ) ≠ 0 := by exact_mod_cast k_pos.ne'
  have ez : z = z' := by
    have := congrArg (· * w) h1
    simp only [mul_assoc, conj_mul_of_norm w nw, mul_one] at this
    exact mul_left_cancel₀ kk this
  subst ez
  rfl

theorem injB (y y' : Circle1 × Disc) (h : fB y = fB y') : y = y' := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := y
  obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := y'
  have nv : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have nv' : ‖v'‖ ≤ 1 := mem_closedBall_zero_iff.mp hv'
  have nu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have nu' : ‖u'‖ = 1 := mem_sphere_zero_iff_norm.mp hu'
  simp only [fB, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e2 := congrArg norm h2
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, nu, nu',
    norm_ofReal_nonneg _ k_pos.le] at e2
  have evv : ‖v‖ = ‖v'‖ := by
    have : k * ‖v‖ = k * ‖v'‖ := by simpa using e2
    exact mul_left_cancel₀ k_pos.ne' this
  rw [evv] at h1
  have pp : (prof ‖v'‖ : ℂ) ≠ 0 := by
    exact_mod_cast (prof_pos _ (by rw [abs_norm]; exact nv')).ne'
  have eu : u = u' := mul_left_cancel₀ pp h1
  subst eu
  have kk : (k : ℂ) ≠ 0 := by exact_mod_cast k_pos.ne'
  have ev : v = v' := by
    have : u * ((k : ℂ) * conj u * v) = u * ((k : ℂ) * conj u * v') := by rw [h2]
    rw [show u * ((k : ℂ) * conj u * v) = (k : ℂ) * (u * conj u) * v by ring,
      show u * ((k : ℂ) * conj u * v') = (k : ℂ) * (u * conj u) * v' by ring,
      mul_conj_of_norm u nu, mul_one] at this
    exact mul_left_cancel₀ kk this
  subst ev
  rfl

/-! ## The two tori meet exactly along the surgery identifications -/

theorem sq_eq_one_of (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a ^ 2 + b ^ 2 = 2) : a = 1 := by
  nlinarith

theorem glue_iff (x : Disc × Circle1) (y : Circle1 × Disc) :
    fA x = fB y ↔ SurgeryGlue (.inl x) (.inr y) := by
  obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := x
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := y
  have nz : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have nv : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have nw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have nu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have kk : (k : ℂ) ≠ 0 := by exact_mod_cast k_pos.ne'
  simp only [fA, fB, SurgeryGlue, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := congrArg norm h1
    have e2 := congrArg norm h2
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, nw, nu,
      norm_ofReal_nonneg _ k_pos.le, norm_ofReal_nonneg _ (prof_nonneg _), mul_one,
      mul_one] at e1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, nw, nu,
      norm_ofReal_nonneg _ k_pos.le, norm_ofReal_nonneg _ (prof_nonneg _), mul_one,
      mul_one] at e2
    have s1 : (k * ‖z‖) ^ 2 = prof ‖v‖ ^ 2 := by rw [e1]
    have s2 : prof ‖z‖ ^ 2 = (k * ‖v‖) ^ 2 := by rw [e2]
    rw [mul_pow, k_sq, prof_sq _ (by rw [abs_norm]; exact nv)] at s1
    rw [mul_pow, k_sq, prof_sq _ (by rw [abs_norm]; exact nz)] at s2
    have hsum : ‖z‖ ^ 2 + ‖v‖ ^ 2 = 2 := by linarith
    have hz1 : ‖z‖ = 1 := sq_eq_one_of _ _ (norm_nonneg _) (norm_nonneg _) nz nv hsum
    have hv1 : ‖v‖ = 1 := sq_eq_one_of _ _ (norm_nonneg _) (norm_nonneg _) nv nz
      (by linarith)
    rw [hv1, prof_one] at h1
    have hu' : u = z * conj w := by
      have := mul_left_cancel₀ kk (h1.symm.trans (mul_assoc _ _ _))
      exact this
    refine ⟨hz1, hu', ?_⟩
    rw [hz1, prof_one] at h2
    have hw' : w = conj u * v := by
      have := mul_left_cancel₀ kk (h2.trans (mul_assoc _ _ _))
      exact this
    have hv : v = u * w := by rw [hw', ← mul_assoc, mul_conj_of_norm u nu, one_mul]
    rw [hv, hu', mul_assoc, conj_mul_of_norm w nw, mul_one]
  · rintro ⟨hz1, hu', hv'⟩
    subst hu'
    subst v
    rw [hz1, prof_one]
    refine ⟨by ring, ?_⟩
    rw [map_mul, Complex.conj_conj,
      show (k : ℂ) * (conj z * w) * z = (k : ℂ) * (conj z * z) * w by ring,
      conj_mul_of_norm z hz1, mul_one]

/-! ## Surjectivity onto the round sphere -/

theorem F_surj : Function.Surjective F := by
  rintro ⟨⟨a, b⟩, hab⟩
  simp only at hab
  have kk : (k : ℂ) ≠ 0 := by exact_mod_cast k_pos.ne'
  -- `c = √2` with `k * c = 1`
  set c : ℝ := Real.sqrt 2 with hc
  have c_sq : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have c_nn : 0 ≤ c := Real.sqrt_nonneg _
  have kc : k * c = 1 := by
    have h0 : 0 ≤ k * c := mul_nonneg k_pos.le c_nn
    have : (k * c) ^ 2 = 1 := by rw [mul_pow, k_sq, c_sq]; norm_num
    nlinarith
  have kcC : (k : ℂ) * (c : ℂ) = 1 := by exact_mod_cast kc
  by_cases hA : ‖a‖ ^ 2 ≤ 1 / 2
  · have hb2 : 1 / 2 ≤ ‖b‖ ^ 2 := by linarith
    have hbpos : 0 < ‖b‖ := by
      rcases (norm_nonneg b).lt_or_eq with h | h
      · exact h
      · rw [← h] at hb2; norm_num at hb2
    have bne : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hbpos.ne'
    set w : ℂ := b / (‖b‖ : ℂ) with hwdef
    have nw : ‖w‖ = 1 := by
      rw [hwdef, norm_div, norm_ofReal_nonneg _ (norm_nonneg _), div_self hbpos.ne']
    set z : ℂ := (c : ℂ) * a * w with hzdef
    have nz2 : ‖z‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
      rw [hzdef, norm_mul, norm_mul, nw, norm_ofReal_nonneg _ c_nn, mul_one, mul_pow, c_sq]
    have nz : ‖z‖ ≤ 1 := by
      have : ‖z‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg z]
    refine ⟨.inl (⟨z, mem_closedBall_zero_iff.mpr nz⟩, ⟨w, mem_sphere_zero_iff_norm.mpr nw⟩),
      ?_⟩
    apply Subtype.ext
    simp only [F, Sum.elim_inl, fA, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · show (k : ℂ) * z * conj w = a
      rw [hzdef, show (k : ℂ) * ((c : ℂ) * a * w) * conj w
          = ((k : ℂ) * (c : ℂ)) * a * (w * conj w) by ring, kcC, mul_conj_of_norm w nw]
      ring
    · show (prof ‖z‖ : ℂ) * w = b
      have hp : prof ‖z‖ = ‖b‖ := by
        unfold prof
        rw [nz2, show 1 - 2 * ‖a‖ ^ 2 / 2 = ‖b‖ ^ 2 by linarith,
          Real.sqrt_sq (norm_nonneg _)]
      rw [hp, hwdef, mul_div_cancel₀ _ bne]
  · have hA' : 1 / 2 < ‖a‖ ^ 2 := lt_of_not_ge hA
    have hb2 : ‖b‖ ^ 2 ≤ 1 / 2 := by linarith
    have hapos : 0 < ‖a‖ := by
      rcases (norm_nonneg a).lt_or_eq with h | h
      · exact h
      · rw [← h] at hA'; norm_num at hA'
    have ane : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
    set u : ℂ := a / (‖a‖ : ℂ) with hudef
    have nu : ‖u‖ = 1 := by
      rw [hudef, norm_div, norm_ofReal_nonneg _ (norm_nonneg _), div_self hapos.ne']
    set v : ℂ := (c : ℂ) * u * b with hvdef
    have nv2 : ‖v‖ ^ 2 = 2 * ‖b‖ ^ 2 := by
      rw [hvdef, norm_mul, norm_mul, nu, norm_ofReal_nonneg _ c_nn, mul_one, mul_pow, c_sq]
    have nv : ‖v‖ ≤ 1 := by
      have : ‖v‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg v]
    refine ⟨.inr (⟨u, mem_sphere_zero_iff_norm.mpr nu⟩, ⟨v, mem_closedBall_zero_iff.mpr nv⟩),
      ?_⟩
    apply Subtype.ext
    simp only [F, Sum.elim_inr, fB, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · show (prof ‖v‖ : ℂ) * u = a
      have hp : prof ‖v‖ = ‖a‖ := by
        unfold prof
        rw [nv2, show 1 - 2 * ‖b‖ ^ 2 / 2 = ‖a‖ ^ 2 by linarith,
          Real.sqrt_sq (norm_nonneg _)]
      rw [hp, hudef, mul_div_cancel₀ _ ane]
    · show (k : ℂ) * conj u * v = b
      rw [hvdef, show (k : ℂ) * conj u * ((c : ℂ) * u * b)
          = ((k : ℂ) * (c : ℂ)) * (conj u * u) * b by ring, kcC, conj_mul_of_norm u nu]
      ring

/-! ## The induced map on the surgered manifold -/

theorem F_respects (x y : TwoSolidTori) (h : SurgeryGlue x y) : F x = F y := by
  rcases x with x | x <;> rcases y with y | y
  · exact absurd h (by simp [SurgeryGlue])
  · exact (glue_iff x y).mpr h
  · exact absurd h (by simp [SurgeryGlue])
  · exact absurd h (by simp [SurgeryGlue])

noncomputable def G : SurgeredManifold → RoundThreeSphere := Quot.lift F F_respects

theorem G_cont : Continuous G := continuous_quot_lift _ F_cont

theorem G_inj : Function.Injective G := by
  intro p q
  induction p using Quot.ind with
  | mk x =>
  induction q using Quot.ind with
  | mk y =>
  intro h
  change F x = F y at h
  rcases x with x | x <;> rcases y with y | y
  · rw [injA x y h]
  · exact Quot.sound ((glue_iff x y).mp h)
  · exact (Quot.sound ((glue_iff y x).mp h.symm)).symm
  · rw [injB x y h]

theorem G_surj : Function.Surjective G := by
  intro p
  obtain ⟨x, hx⟩ := F_surj p
  exact ⟨Quot.mk _ x, hx⟩

theorem sol : Nonempty (SurgeredManifold ≃ₜ RoundThreeSphere) :=
  ⟨G_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨G_inj, G_surj⟩)⟩

end OMA.X424095

theorem OMA.solution : type_of% @OMA.S_mo_424095.main := OMA.X424095.sol
