import OMAStatements.S_mo_319120

open OMA.S_mo_319120
open Complex
open scoped BigOperators

namespace OMA.P_mo_319120

noncomputable section

private abbrev V := Fin (3 + 3) → ℂ
private abbrev W := WedgeIndex 3 3 → ℂ
private abbrev Form (M : Type) [AddCommMonoid M] [Module ℂ M] :=
  M →ₗ[ℂ] M →ₗ[ℂ] ℂ

private theorem positive_transcendental : ∃ t : ℝ, 0 < t ∧ Transcendental ℚ t := by
  by_contra! h
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | IsAlgebraic ℚ x} := by
    intro x hx
    exact Classical.not_not.mp (h x hx.1)
  have hc := (Algebraic.countable ℚ ℝ).mono hs
  have hm := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have hk := Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [hm] at hk
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hk

private def hol (s : ℂ) : Submodule ℂ V where
  carrier := {x | ∀ i : Fin 3, x (Fin.natAdd 3 i) = s * x (Fin.castAdd 3 i)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    change x _ + y _ = s * (x _ + y _)
    rw [hx i, hy i, mul_add]
  smul_mem' := by
    intro c x hx i
    change c * x _ = s * (c * x _)
    rw [hx i]
    ring

private theorem mem_hol (s : ℂ) (x : V) :
    x ∈ hol s ↔ ∀ i : Fin 3, x (Fin.natAdd 3 i) = s * x (Fin.castAdd 3 i) := Iff.rfl

@[simp] private theorem star_period (t : ℝ) : star ((t : ℂ) * I) = -((t : ℂ) * I) := by
  simp

private theorem weightOne_hol (t : ℝ) (ht : 0 < t) :
    WeightOne (hol ((t : ℂ) * I)) := by
  let s : ℂ := (t : ℂ) * I
  have hs : s ≠ 0 := by
    dsimp [s]
    exact mul_ne_zero (ofReal_ne_zero.mpr ht.ne') I_ne_zero
  have hstar : star s = -s := star_period t
  constructor
  · intro x
    let a (i : Fin 3) := (x (Fin.castAdd 3 i) + x (Fin.natAdd 3 i) / s) / 2
    let b (i : Fin 3) := (x (Fin.castAdd 3 i) - x (Fin.natAdd 3 i) / s) / 2
    refine ⟨Fin.addCases a (fun i => s * a i), ?_,
      Fin.addCases (fun i => star (b i)) (fun i => s * star (b i)), ?_, ?_⟩
    · rw [mem_hol]
      intro i
      rw [Fin.addCases_right, Fin.addCases_left]
    · rw [mem_hol]
      intro i
      rw [Fin.addCases_right, Fin.addCases_left]
    · funext i
      induction i using Fin.addCases with
      | left i =>
        simp only [Pi.add_apply, conjugate, Fin.addCases_left, star_star, a, b]
        ring
      | right i =>
        simp only [Pi.add_apply, conjugate, Fin.addCases_right, star_mul, star_star, hstar, a, b]
        (field_simp [hs]; ring)
  · intro x hx hy
    have hl (i : Fin 3) : x (Fin.castAdd 3 i) = 0 := by
      have h := (mem_hol s _).mp hy i
      change star (x (Fin.natAdd 3 i)) = s * star (x (Fin.castAdd 3 i)) at h
      have h' := congrArg star h
      simp only [star_star, star_mul, hstar] at h'
      rw [(mem_hol s _).mp hx i] at h'
      have hz : (2 : ℂ) * (s * x (Fin.castAdd 3 i)) = 0 := by linear_combination h'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left hs
    funext i
    induction i using Fin.addCases with
    | left i => exact hl i
    | right i => rw [(mem_hol s _).mp hx i, hl i, mul_zero]; rfl

private noncomputable def standardForm : Form V :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (RingHom.id ℂ)
    (fun x y => ∑ i : Fin 3, (x (Fin.castAdd 3 i) * y (Fin.natAdd 3 i) -
      x (Fin.natAdd 3 i) * y (Fin.castAdd 3 i)))
    (by intros; simp only [Pi.add_apply, add_mul]; rw [← Finset.sum_add_distrib]; congr 1; ext; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]; congr 1; ext; ring)
    (by intros; simp only [Pi.add_apply, mul_add]; rw [← Finset.sum_add_distrib]; congr 1; ext; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]; congr 1; ext; ring)

private theorem standardForm_apply (x y : V) :
    standardForm x y = ∑ i : Fin 3, (x (Fin.castAdd 3 i) * y (Fin.natAdd 3 i) -
      x (Fin.natAdd 3 i) * y (Fin.castAdd 3 i)) := rfl

private theorem polarizable_hol (t : ℝ) (ht : 0 < t) :
    Polarizable (hol ((t : ℂ) * I)) := by
  let s : ℂ := (t : ℂ) * I
  refine ⟨standardForm, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [standardForm_apply, mul_comm]
  · intro x y
    refine ⟨∑ i : Fin 3, (x (Fin.castAdd 3 i) * y (Fin.natAdd 3 i) -
      x (Fin.natAdd 3 i) * y (Fin.castAdd 3 i)), ?_⟩
    simp [standardForm_apply]
  · intro x hx y hy
    rw [standardForm_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [(mem_hol s x).mp hx i, (mem_hol s y).mp hy i]
    ring
  · intro x hx hne
    rw [standardForm_apply, Finset.mul_sum]
    have he (i : Fin 3) :
        (I * (x (Fin.castAdd 3 i) * conjugate x (Fin.natAdd 3 i) -
          x (Fin.natAdd 3 i) * conjugate x (Fin.castAdd 3 i))).re =
          2 * t * normSq (x (Fin.castAdd 3 i)) := by
      simp only [conjugate, (mem_hol s x).mp hx i, star_mul, show star s = -s from star_period t]
      (simp [s, mul_re, mul_im, sub_im, normSq_apply]; ring)
    have hi : ∃ i : Fin 3, x (Fin.castAdd 3 i) ≠ 0 := by
      by_contra! hall
      apply hne
      funext j
      induction j using Fin.addCases with
      | left i => exact hall i
      | right i => rw [(mem_hol s x).mp hx i, hall i, mul_zero]; rfl
    rw [Complex.re_sum]
    simp only [he]
    obtain ⟨i, hi⟩ := hi
    exact Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (by norm_num) ht.le) (normSq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (mul_pos (by norm_num) ht) (normSq_pos.mpr hi)⟩

private def leftLeg (i : Fin 3) : Fin (3 + 3) → ℤ :=
  Fin.addCases (fun j => if j = i then 1 else 0) (fun _ => 0)

private def rightLeg (i : Fin 3) : Fin (3 + 3) → ℤ :=
  Fin.addCases (fun _ => 0) (fun j => if j = i then 1 else 0)

private def liftInt {ι : Type} (x : ι → ℤ) : ι → ℂ := fun i => x i

private def e (i : Fin 3) : V := liftInt (leftLeg i)
private def f (i : Fin 3) : V := liftInt (rightLeg i)

private noncomputable def w3 (x y z : V) : W := wedge ![x, y, z]

private theorem w3_formula (x y z : V) (a : WedgeIndex 3 3) :
    w3 x y z a =
      x (a.val 0) * y (a.val 1) * z (a.val 2) - x (a.val 0) * y (a.val 2) * z (a.val 1)
      - x (a.val 1) * y (a.val 0) * z (a.val 2) + x (a.val 1) * y (a.val 2) * z (a.val 0)
      + x (a.val 2) * y (a.val 0) * z (a.val 1) - x (a.val 2) * y (a.val 1) * z (a.val 0) := by
  simp [w3, wedge, Matrix.det_fin_three]

private def integralVector {ι : Type} (x : ι → ℂ) : Prop :=
  ∃ y : ι → ℤ, x = liftInt y

private theorem integral_add {ι : Type} {x y : ι → ℂ}
    (hx : integralVector x) (hy : integralVector y) : integralVector (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by funext i; simp [liftInt]⟩

private theorem integral_w3 (x y z : Fin (3 + 3) → ℤ) :
    integralVector (w3 (liftInt x) (liftInt y) (liftInt z)) := by
  refine ⟨fun a => (Matrix.of fun i j : Fin 3 => ![x,y,z] i (a.val j)).det, ?_⟩
  funext a
  unfold liftInt
  rw [Int.cast_det]
  unfold w3 wedge
  congr 1
  ext i j
  fin_cases i <;> rfl

/- The integral coefficients for wedges with zero, one, two, and three right legs. -/
private noncomputable def q0 : W := w3 (e 0) (e 1) (e 2)
private noncomputable def q1 : W := w3 (f 0) (e 1) (e 2) + w3 (e 0) (f 1) (e 2) + w3 (e 0) (e 1) (f 2)
private noncomputable def q2 : W := w3 (f 0) (f 1) (e 2) + w3 (f 0) (e 1) (f 2) + w3 (e 0) (f 1) (f 2)
private noncomputable def q3 : W := w3 (f 0) (f 1) (f 2)

private theorem integral_q0 : integralVector q0 := integral_w3 .. 
private theorem integral_q1 : integralVector q1 :=
  integral_add (integral_add (integral_w3 ..) (integral_w3 ..)) (integral_w3 ..)
private theorem integral_q2 : integralVector q2 :=
  integral_add (integral_add (integral_w3 ..) (integral_w3 ..)) (integral_w3 ..)
private theorem integral_q3 : integralVector q3 := integral_w3 ..

private def lin4 (c0 c1 c2 c3 : ℂ) : W :=
  c0 • q0 + c1 • q1 + c2 • q2 + c3 • q3

private def leg (s : ℂ) (i : Fin 3) : V := e i + s • f i

private theorem leg_mem (s : ℂ) (i : Fin 3) : leg s i ∈ hol s := by
  intro j
  simp only [leg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, f, liftInt, leftLeg, rightLeg,
    Fin.addCases_left, Fin.addCases_right]
  split_ifs <;> simp

private theorem w3_mem (s : ℂ) {x y z : V} (hx : x ∈ hol s) (hy : y ∈ hol s) :
    w3 x y z ∈ filtration 2 (hol s) := by
  apply Submodule.subset_span
  refine ⟨![x,y,z], ?_, rfl⟩
  intro i hi
  fin_cases i
  · simpa using hx
  · simpa using hy
  · exact False.elim ((by decide : ¬ (2 : ℕ) < 2) hi)

private theorem w3_swap01 (x y z : V) : w3 x y z = - w3 y x z := by
  funext a
  simp only [Pi.neg_apply, w3_formula]
  ring

private theorem w3_swap12 (x y z : V) : w3 x y z = - w3 x z y := by
  funext a
  simp only [Pi.neg_apply, w3_formula]
  ring

set_option maxHeartbeats 2000000 in
private theorem expansion (s : ℂ) :
    w3 (leg s 0) (leg s 1) (leg s 2) = lin4 1 s (s ^ 2) (s ^ 3) ∧
    w3 (leg (-s) 0) (leg s 1) (leg s 2) + w3 (leg s 0) (leg (-s) 1) (leg s 2) +
      w3 (leg s 0) (leg s 1) (leg (-s) 2) = lin4 3 s (-(s ^ 2)) (-3 * s ^ 3) := by
  constructor <;> funext a <;>
    simp only [lin4, q0, q1, q2, q3, leg, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      w3_formula] <;> ring

private theorem period_sq (t : ℝ) : ((t : ℂ) * I) ^ 2 = -(t : ℂ) ^ 2 := by
  rw [mul_pow, I_sq]
  ring

private theorem period_cube (t : ℝ) : ((t : ℂ) * I) ^ 3 = -((t : ℂ) ^ 3 * I) := by
  rw [pow_succ, period_sq]
  ring

private noncomputable def aVec (t : ℝ) : W :=
  lin4 1 ((t : ℂ) * I) (-(t : ℂ)^2) (-((t : ℂ)^3 * I))

private noncomputable def bVec (t : ℝ) : W :=
  lin4 3 ((t : ℂ) * I) ((t : ℂ)^2) (3 * (t : ℂ)^3 * I)

private theorem a_mem (t : ℝ) : aVec t ∈ filtration 2 (hol ((t : ℂ) * I)) := by
  unfold aVec
  rw [← period_sq, ← period_cube, ← (expansion _).1]
  exact w3_mem _ (leg_mem _ _) (leg_mem _ _)

private theorem b_mem (t : ℝ) : bVec t ∈ filtration 2 (hol ((t : ℂ) * I)) := by
  let s : ℂ := (t : ℂ) * I
  have h1 : w3 (leg (-s) 0) (leg s 1) (leg s 2) ∈ filtration 2 (hol s) := by
    rw [w3_swap01, w3_swap12 (leg s 1)]
    exact (filtration 2 (hol s)).neg_mem ((filtration 2 (hol s)).neg_mem
      (w3_mem s (leg_mem s 1) (leg_mem s 2)))
  have h2 : w3 (leg s 0) (leg (-s) 1) (leg s 2) ∈ filtration 2 (hol s) := by
    rw [w3_swap12]
    exact (filtration 2 (hol s)).neg_mem (w3_mem s (leg_mem s 0) (leg_mem s 2))
  have h3 := w3_mem s (z := leg (-s) 2) (leg_mem s 0) (leg_mem s 1)
  have hb := (filtration 2 (hol s)).add_mem ((filtration 2 (hol s)).add_mem h1 h2) h3
  rw [(expansion s).2] at hb
  dsimp [s] at hb
  rw [period_sq, period_cube, neg_neg] at hb
  have hc : (-3 : ℂ) * -((t : ℂ)^3 * I) = 3 * (t : ℂ)^3 * I := by ring
  rw [hc] at hb
  exact hb

private def leftIndex : WedgeIndex 3 3 :=
  ⟨Fin.castAdd 3, fun _ _ h => h⟩

private theorem lin4_left (c0 c1 c2 c3 : ℂ) : lin4 c0 c1 c2 c3 leftIndex = c0 := by
  have hl (i j : Fin 3) : e i (leftIndex.val j) = if j = i then 1 else 0 := by
    simp only [e, liftInt, leftLeg, leftIndex, Fin.addCases_left]
    split_ifs <;> norm_num
  have hr (i j : Fin 3) : f i (leftIndex.val j) = 0 := by
    simp only [f, liftInt, rightLeg, leftIndex, Fin.addCases_left, Int.cast_zero]
  simp only [lin4, q0, q1, q2, q3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w3_formula, hl, hr,
    zero_mul, mul_zero, sub_zero, zero_sub, neg_zero, add_zero, zero_add]
  norm_num [Fin.ext_iff]

private theorem integral_form {E : Form W}
    (h : ∀ x y : WedgeIndex 3 3 → ℤ, ∃ m : ℤ, E (liftInt x) (liftInt y) = m)
    {x y : W} (hx : integralVector x) (hy : integralVector y) : ∃ m : ℤ, E x y = m := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact h a b

private theorem star_integral {x : W} (hx : integralVector x) (j : WedgeIndex 3 3) :
    star (x j) = x j := by
  obtain ⟨a, rfl⟩ := hx
  simp [liftInt]

private theorem conjugate_lin4 (c0 c1 c2 c3 : ℂ) :
    conjugate (lin4 c0 c1 c2 c3) = lin4 (star c0) (star c1) (star c2) (star c3) := by
  funext j
  simp [conjugate, lin4, star_add, star_mul, star_integral integral_q0,
    star_integral integral_q1, star_integral integral_q2, star_integral integral_q3, mul_comm]

private theorem skew (E : Form W) (h : ∀ x, E x x = 0) (x y : W) :
    E y x = - E x y := by
  have he := h (x + y)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at he
  linear_combination he

private theorem lin4_form (E : Form W) (h : ∀ x, E x x = 0)
    (a b c d u v w z : ℂ) :
    E (lin4 a b c d) (lin4 u v w z) =
      (a*v-b*u) * E q0 q1 + (a*w-c*u) * E q0 q2 + (a*z-d*u) * E q0 q3 +
      (b*w-c*v) * E q1 q2 + (b*z-d*v) * E q1 q3 + (c*z-d*w) * E q2 q3 := by
  have h10 := skew E h q0 q1
  have h20 := skew E h q0 q2
  have h30 := skew E h q0 q3
  have h21 := skew E h q1 q2
  have h31 := skew E h q1 q3
  have h32 := skew E h q2 q3
  simp only [lin4, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, h, h10, h20, h30, h21, h31, h32, mul_zero, add_zero, zero_add]
  ring

/- Isotropy gives a rational polynomial in the period parameter. -/
private theorem extract_coefficients (t : ℝ) (ht : Transcendental ℚ t) (u v w r : ℤ)
    (h : -2 * (u : ℝ) * t + (6 * (v : ℝ) + 2 * (w : ℝ)) * t^3 -
      2 * (r : ℝ) * t^5 = 0) : u = 0 ∧ 3 * v + w = 0 ∧ r = 0 := by
  let p : Polynomial ℚ := Polynomial.monomial 1 (-2 * (u : ℚ)) +
    Polynomial.monomial 3 (6 * (v : ℚ) + 2 * (w : ℚ)) -
    Polynomial.monomial 5 (2 * (r : ℚ))
  have hp : Polynomial.aeval t p = 0 := by
    simpa [p, Polynomial.aeval_monomial, add_mul] using h
  have hz := (transcendental_iff.mp ht) p hp
  have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hz
  have h3 := congrArg (fun p : Polynomial ℚ => p.coeff 3) hz
  have h5 := congrArg (fun p : Polynomial ℚ => p.coeff 5) hz
  norm_num [p, Polynomial.coeff_monomial] at h1 h3 h5
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast h1
  · have hr : (3 : ℚ) * (v : ℚ) + (w : ℚ) = 0 := by linarith
    exact_mod_cast hr
  · exact_mod_cast h5

private theorem real_pow_re (t : ℝ) (k : ℕ) : ((t : ℂ)^k).re = t^k := by
  rw [← ofReal_pow, ofReal_re]

private theorem real_pow_im (t : ℝ) (k : ℕ) : ((t : ℂ)^k).im = 0 := by
  rw [← ofReal_pow, ofReal_im]

set_option maxHeartbeats 2000000 in
private theorem not_polarizable (t : ℝ) (htr : Transcendental ℚ t) :
    ¬ Polarizable (filtration 2 (hol ((t : ℂ) * I))) := by
  rintro ⟨E, halt, hint, hiso, hpos⟩
  obtain ⟨m01, h01⟩ := integral_form hint integral_q0 integral_q1
  obtain ⟨m02, h02⟩ := integral_form hint integral_q0 integral_q2
  obtain ⟨m03, h03⟩ := integral_form hint integral_q0 integral_q3
  obtain ⟨m12, h12⟩ := integral_form hint integral_q1 integral_q2
  obtain ⟨m13, h13⟩ := integral_form hint integral_q1 integral_q3
  obtain ⟨m23, h23⟩ := integral_form hint integral_q2 integral_q3
  have hlin := lin4_form E halt
  simp only [h01, h02, h03, h12, h13, h23] at hlin
  have hab := congrArg Complex.im (hiso _ (a_mem t) _ (b_mem t))
  rw [aVec, bVec, hlin] at hab
  have hab' : -2 * (m01 : ℝ) * t + (6 * (m03 : ℝ) + 2 * (m12 : ℝ)) * t^3 -
      2 * (m23 : ℝ) * t^5 = 0 := by
    norm_num [real_pow_re, real_pow_im] at hab
    linear_combination hab
  obtain ⟨hm01, hm12, hm23⟩ := extract_coefficients t htr m01 m03 m12 m23 hab'
  have hm12' : (3 : ℝ) * (m03 : ℝ) + (m12 : ℝ) = 0 := by exact_mod_cast hm12
  have ha : aVec t ≠ 0 := by
    intro hh
    have he := congrFun hh leftIndex
    rw [aVec, lin4_left] at he
    norm_num at he
  have hb : bVec t ≠ 0 := by
    intro hh
    have he := congrFun hh leftIndex
    rw [bVec, lin4_left] at he
    norm_num at he
  have hpa := hpos _ (a_mem t) ha
  have hpb := hpos _ (b_mem t) hb
  rw [aVec, conjugate_lin4, hlin] at hpa
  rw [bVec, conjugate_lin4, hlin] at hpb
  have hpa' : 0 < -8 * (m03 : ℝ) * t^3 := by
    norm_num [hm01, hm23, real_pow_re, real_pow_im] at hpa
    nlinarith [congrArg (fun x : ℝ => x * t^3) hm12']
  have hpb' : 0 < 24 * (m03 : ℝ) * t^3 := by
    norm_num [hm01, hm23, real_pow_re, real_pow_im] at hpb
    nlinarith [congrArg (fun x : ℝ => x * t^3) hm12']
  linarith

/-- The lattice model for the cube of the elliptic curve with periods `1` and
`t I`, where `t` is positive and transcendental. -/
theorem counterexample :
    ∃ U : Submodule ℂ V, WeightOne U ∧ Polarizable U ∧ ¬ Polarizable (filtration 2 U) := by
  obtain ⟨t, ht, htr⟩ := positive_transcendental
  exact ⟨hol ((t : ℂ) * I), weightOne_hol t ht, polarizable_hol t ht, not_polarizable t htr⟩

end
end OMA.P_mo_319120

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319120.main) := by
  intro h
  obtain ⟨U, hU, hP, hn⟩ := OMA.P_mo_319120.counterexample
  exact hn (h 3 U hU hP 2 (by decide) (by decide))
