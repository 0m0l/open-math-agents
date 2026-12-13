import OMAStatements.S_mo_345869
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Test the weak system against a free wave and its derivative to recover
the two stationary integral relations. For a constant barrier the same
test with the interior fundamental solutions gives the transfer matrix.
-/

namespace Stationary

open OMA.S_mo_345869 Set MeasureTheory

variable {m p l r : ℝ} {V : ℝ → ℝ} {ψ φ : ℝ → ℂ}

private lemma zsq (p : ℝ) : z p ^ 2 = -(p : ℂ)^2 := by
  rw [z, mul_pow, Complex.I_sq, neg_one_mul]

private lemma two_z (hp : 0 < p) : (2:ℂ)*z p ≠ 0 :=
  mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'))

private lemma inverse (k : ℂ) (x : ℝ) : wave k x * wave (-k) x = 1 := by
  rw [wave, wave, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

private lemma d_wave (k : ℂ) (x : ℝ) : HasDerivAt (wave k) (wave k x * k) x := by
  exact (((hasDerivAt_id' x).ofReal_comp.const_mul k).cexp).congr_deriv (by simp [wave])

/-- Both momentum channels follow from the same test. -/
private lemma jump (hs : Solves m p l r V ψ φ) (k : ℂ) (hk : k^2 = -(p : ℂ)^2)
    {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    wave k b * (φ b - k * ψ b) - wave k a * (φ a - k * ψ a) =
      ∫ x in a..b, source m k V ψ x := by
  have hc : Continuous (wave k) := continuous_iff_continuousAt.mpr
    (fun x => (d_wave k x).continuousAt)
  have hi := hs.2.2.2 a ha b hb (fun x => -k * wave k x) (wave k)
    (fun x => -k * (wave k x * k)) (fun x => wave k x * k)
    (continuous_const.fun_mul (hc.fun_mul continuous_const)) (hc.fun_mul continuous_const)
    (fun x => (d_wave k x).const_mul _) (d_wave k)
  refine Eq.trans ?_ (hi.trans ?_)
  · ring
  · apply intervalIntegral.integral_congr
    intro x _
    simp only [source, q]
    push_cast
    linear_combination -wave k x * ψ x * hk

private lemma waves_iff (hs : Solves m p l r V ψ φ) {a b : ℝ}
    (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (U : Pair) :
    Waves m p l r V ψ φ a b U ↔
      wave (-z p) a * (z p * ψ a + φ a) = 2*z p * U.1 ∧
      wave (z p) b * (z p * ψ b - φ b) = 2*z p * U.2 := by
  constructor
  · intro h
    exact ⟨by simpa using (h a ha).1, by simpa using (h b hb).2⟩
  · rintro ⟨h1,h2⟩ x hx
    constructor
    · rw [← h1, ← jump hs (-z p) (by rw [neg_sq, zsq]) ha hx]
      ring
    · rw [← h2, ← jump hs (z p) (zsq p) hb hx]
      ring

private lemma free_iff (hp : 0 < p) (x : ℝ) (u v : ℂ) :
    FreeAt p x ψ φ u v ↔
      wave (-z p) x * (z p * ψ x + φ x) = 2*z p * u ∧
      wave (z p) x * (z p * ψ x - φ x) = 2*z p * v := by
  constructor
  · rintro ⟨hv,hd⟩
    rw [hv, hd]
    constructor
    · linear_combination 2*z p*u * inverse (z p) x
    · linear_combination 2*z p*v * inverse (z p) x
  · rintro ⟨h₁,h₂⟩
    have hm : wave (-z p) x * wave (z p) x = 1 := by rw [mul_comm, inverse]
    have ha : z p * ψ x + φ x = wave (z p) x * (2*z p*u) := by
      rw [← h₁, ← mul_assoc, inverse, one_mul]
    have hb : z p * ψ x - φ x = wave (-z p) x * (2*z p*v) := by
      rw [← h₂, ← mul_assoc, hm, one_mul]
    constructor
    · apply mul_left_cancel₀ (two_z hp)
      linear_combination ha + hb
    · apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
      linear_combination ha - hb

private lemma equivalence (hp : 0 < p) (hlr : l < r) (hs : Solves m p l r V ψ φ)
    (U A : Pair) :
    (Waves m p l r V ψ φ l r U ∧ Waves m p l r V ψ φ r l A) ↔ Matched p l r ψ φ U A := by
  have hl := left_mem_Icc.mpr hlr.le
  have hr := right_mem_Icc.mpr hlr.le
  rw [waves_iff hs hl hr, waves_iff hs hr hl, Matched, free_iff hp, free_iff hp]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1,h.1.2⟩⟩

private lemma amplitudes (hp : 0 < p) (hlr : l < r) (hs : Solves m p l r V ψ φ)
    {U A : Pair} (hm : Matched p l r ψ φ U A) :
    A.1 = U.1 + (∫ y in l..r, source m (-z p) V ψ y) / (2*z p) ∧
    A.2 = U.2 + (∫ y in l..r, source m (z p) V ψ y) / (2*z p) := by
  obtain ⟨hin, hout⟩ := (equivalence hp hlr hs U A).mpr hm
  have hl := left_mem_Icc.mpr hlr.le
  have hr := right_mem_Icc.mpr hlr.le
  obtain ⟨ho1,ho2⟩ := (waves_iff hs hr hl A).mp hout
  constructor
  · have h := ho1.symm.trans (hin r hr).1
    apply mul_left_cancel₀ (two_z hp)
    rw [mul_add, mul_div_cancel₀ _ (two_z hp), h]
  · have h := ho2.symm.trans (hin l hl).2
    rw [intervalIntegral.integral_symm, sub_neg_eq_add] at h
    apply mul_left_cancel₀ (two_z hp)
    rw [mul_add, mul_div_cancel₀ _ (two_z hp), h]

private lemma initial (d : ℝ) : C d 0 = 1 ∧ S d 0 = 0 := by
  simp [C, S]

private lemma fundamental (d x : ℝ) :
    HasDerivAt (C d) (-d * S d x) x ∧ HasDerivAt (S d) (C d x) x ∧
      C d x ^ 2 + d * S d x ^ 2 = 1 := by
  by_cases h : d < 0
  · let k := Real.sqrt (-d)
    have hk : 0 < k := Real.sqrt_pos_of_pos (neg_pos.mpr h)
    have hk2 : -d = k^2 := (Real.sq_sqrt (neg_nonneg.mpr h.le)).symm
    have hc : C d = fun y => Real.cosh (k*y) := by funext y; simp [C, h, k]
    have hs : S d = fun y => Real.sinh (k*y)/k := by funext y; simp [S, h, k]
    have hd : HasDerivAt (fun y => k*y) k x :=
      ((hasDerivAt_id' x).const_mul k).congr_deriv (mul_one _)
    rw [hc, hs]
    refine ⟨hd.cosh.congr_deriv ?_, (hd.sinh.div_const _).congr_deriv ?_, ?_⟩
    · rw [hk2]
      field_simp
    · exact mul_div_cancel_right₀ _ hk.ne'
    · rw [show d = -(k^2) by linarith, div_pow]
      calc
        _ = Real.cosh (k*x)^2 - Real.sinh (k*x)^2 := by field_simp; ring
        _ = 1 := Real.cosh_sq_sub_sinh_sq _
  · by_cases he : d = 0
    · subst d
      have hc : C 0 = fun _ => 1 := by funext y; simp [C]
      have hs : S 0 = fun y => y := by funext y; simp [S]
      rw [hc, hs]
      simp only [neg_zero, zero_mul, add_zero, one_pow]
      exact ⟨hasDerivAt_const _ _, hasDerivAt_id' _, trivial⟩
    · let k := Real.sqrt d
      have hdpos := lt_of_le_of_ne (not_lt.mp h) (Ne.symm he)
      have hk : 0 < k := Real.sqrt_pos_of_pos hdpos
      have hk2 : d = k^2 := (Real.sq_sqrt hdpos.le).symm
      have hc : C d = fun y => Real.cos (k*y) := by funext y; simp [C, h, k]
      have hs : S d = fun y => Real.sin (k*y)/k := by funext y; simp [S, h, he, k]
      have hd : HasDerivAt (fun y => k*y) k x :=
        ((hasDerivAt_id' x).const_mul k).congr_deriv (mul_one _)
      rw [hc, hs]
      refine ⟨hd.cos.congr_deriv ?_, (hd.sin.div_const _).congr_deriv ?_, ?_⟩
      · rw [hk2]
        field_simp
      · exact mul_div_cancel_right₀ _ hk.ne'
      · rw [hk2, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hk.ne')]
        exact Real.cos_sq_add_sin_sq _

private lemma nonzero {p : ℝ} (hp : 0 < p) (d a : ℝ) : denominator p d a ≠ 0 := by
  intro he
  rw [denominator, zsq, z] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re, Complex.mul_im, sq] at hr hi
  have hc : C d a = 0 := hi.resolve_left hp.ne'
  have hf := (fundamental d a).2.2
  rw [hc] at hf
  rcases hr with h | h
  · nlinarith [congrArg (fun x => x * S d a ^ 2) h, sq_nonneg (p * S d a)]
  · rw [h] at hf
    norm_num at hf

private noncomputable def c (d x : ℝ) : ℂ := C d x
private noncomputable def s (d x : ℝ) : ℂ := S d x

private lemma dc (d x : ℝ) : HasDerivAt (c d) (-(d:ℂ)*s d x) x := by
  exact (fundamental d x).1.ofReal_comp.congr_deriv (by simp [s])

private lemma ds (d x : ℝ) : HasDerivAt (s d) (c d x) x :=
  (fundamental d x).2.1.ofReal_comp

private lemma det_one (d x : ℝ) : c d x ^ 2 + d * s d x ^ 2 = 1 := by
  unfold c s
  exact_mod_cast (fundamental d x).2.2

private lemma fundamental_cont (d : ℝ) : Continuous (c d) ∧ Continuous (s d) :=
  ⟨continuous_iff_continuousAt.mpr (fun x => (dc d x).continuousAt),
    continuous_iff_continuousAt.mpr (fun x => (ds d x).continuousAt)⟩

private lemma classical_solution {v : ℝ} (hd : ∀ x, HasDerivAt ψ (φ x) x)
    (he : ∀ x, HasDerivAt φ (-(q m p v : ℂ)*ψ x) x) :
    Solves m p l r (fun _ => v) ψ φ := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hc' := continuous_iff_continuousAt.mpr (fun x => (he x).continuousAt)
  refine ⟨continuous_const.intervalIntegrable _ _, hc.continuousOn, hc'.continuousOn, ?_⟩
  intro a _ b _ f g df dg hdf hdg hf hg
  have hfc := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hgc := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => f x*ψ x + g x*φ x)
  · intro x _
    refine (((hf x).fun_mul (hd x)).fun_add ((hg x).fun_mul (he x))).congr_deriv ?_
    ring
  · exact (((hdf.fun_sub (hgc.fun_mul continuous_const)).fun_mul hc).fun_add
      ((hdg.fun_add hfc).fun_mul hc')).intervalIntegrable _ _

private lemma construct (m p v a : ℝ) (b e : ℂ) :
    ∃ ψ φ, Solves m p 0 a (fun _ => v) ψ φ ∧ ψ 0 = b ∧ φ 0 = e := by
  let d := q m p v
  let ψ := fun x => c d x*b + s d x*e
  let φ := fun x => -(d:ℂ)*s d x*b + c d x*e
  have hc : c d 0 = 1 := by simp [c, (initial d).1]
  have hs : s d 0 = 0 := by simp [s, (initial d).2]
  refine ⟨ψ, φ, classical_solution ?_ ?_, by simp [ψ,hc,hs], by simp [φ,hc,hs]⟩
  · intro x
    exact ((dc d x).mul_const b).fun_add ((ds d x).mul_const e)
  · intro x
    refine ((((ds d x).const_mul (-(d:ℂ))).mul_const b).fun_add
      ((dc d x).mul_const e)).congr_deriv ?_
    change _ = -(d:ℂ) * (c d x*b + s d x*e)
    ring

private lemma constant_test {v a : ℝ} (ha : 0 < a)
    (hs : Solves m p 0 a (fun _ => v) ψ φ) (f g : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (g x * (q m p v : ℂ)) x)
    (hg : ∀ x, HasDerivAt g (-f x) x) :
    f a * ψ a + g a * φ a = f 0 * ψ 0 + g 0 * φ 0 := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hd := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  have hi := hs.2.2.2 0 (left_mem_Icc.mpr ha.le) a (right_mem_Icc.mpr ha.le) f g
    (fun x => g x * (q m p v : ℂ)) (fun x => -f x)
    (hd.fun_mul continuous_const) hc.neg hf hg
  simpa only [sub_self, neg_add_cancel, zero_mul, add_zero, intervalIntegral.integral_zero,
    sub_eq_zero] using hi

private lemma transfer {v a : ℝ} (ha : 0 < a)
    (hs : Solves m p 0 a (fun _ => v) ψ φ) :
    let d := q m p v
    ψ a = c d a*ψ 0 + s d a*φ 0 ∧
    φ a = -(d:ℂ)*s d a*ψ 0 + c d a*φ 0 := by
  let d := q m p v
  have h₁ := constant_test ha hs (c d) (fun x => -s d x)
    (fun x => (dc d x).congr_deriv (by change _ = -s d x * (d : ℂ); ring))
    (fun x => (ds d x).neg)
  have h₂ := constant_test ha hs (fun x => (d:ℂ)*s d x) (c d)
    (fun x => ((ds d x).const_mul (d:ℂ)).congr_deriv
      (by change _ = c d x * (d : ℂ); ring))
    (fun x => (dc d x).congr_deriv (by ring))
  have hc : c d 0 = 1 := by simp [c, (initial d).1]
  have hs0 : s d 0 = 0 := by simp [s, (initial d).2]
  rw [hc, hs0] at h₁ h₂
  have h := det_one d a
  change ψ a = c d a * ψ 0 + s d a * φ 0 ∧ φ a = -(d:ℂ)*s d a*ψ 0 + c d a*φ 0
  constructor
  · linear_combination c d a * h₁ + s d a * h₂ - ψ a * h
  · linear_combination -(d:ℂ) * s d a * h₁ + c d a * h₂ - φ a * h

/-- The two linear matching equations, in coordinates with the right
endpoint phase already absorbed into the amplitudes X and V. -/
private lemma solve_rows (Z d C S U V X B : ℂ) (h : C^2 + d*S^2 = 1)
    (hd : 2*Z*C + (d-Z^2)*S ≠ 0) :
    (X+V = C*(U+B)+S*(Z*(U-B)) ∧
      Z*(X-V) = -d*S*(U+B)+C*(Z*(U-B))) ↔
      (X = (2*Z*U + (-(d+Z^2)*S)*V) / (2*Z*C+(d-Z^2)*S) ∧
       B = ((-(d+Z^2)*S)*U + 2*Z*V) / (2*Z*C+(d-Z^2)*S)) := by
  rw [eq_div_iff hd, eq_div_iff hd]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hb : B*(2*Z*C+(d-Z^2)*S) = (-(d+Z^2)*S)*U + 2*Z*V := by
      linear_combination h₂ - Z * h₁
    refine ⟨?_,hb⟩
    linear_combination (2*Z*C+(d-Z^2)*S) * h₁ + (C-S*Z) * hb + 2*Z*U * h
  · rintro ⟨hx,hb⟩
    have h₁ : X+V = C*(U+B)+S*(Z*(U-B)) := by
      apply mul_left_cancel₀ hd
      linear_combination hx - (C-S*Z) * hb - 2*Z*U * h
    refine ⟨h₁, ?_⟩
    linear_combination hb + Z * h₁

private lemma phase (k : ℂ) (a : ℝ) (u v : ℂ) :
    wave k a * u = v ↔ u = wave (-k) a * v := by
  constructor
  · intro h
    rw [← h, ← mul_assoc, mul_comm (wave (-k) a), inverse, one_mul]
  · intro h
    rw [h, ← mul_assoc, inverse, one_mul]

private lemma right_match {v a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hs : Solves m p 0 a (fun _ => v) ψ φ) (U A : Pair)
    (hl : FreeAt p 0 ψ φ U.1 A.2) :
    FreeAt p a ψ φ A.1 U.2 ↔ A = barrier p (q m p v) a U := by
  let d := q m p v
  have hw (k : ℂ) : wave k 0 = 1 := by simp [wave]
  simp only [FreeAt, hw, one_mul] at hl
  obtain ⟨hv,hd⟩ := transfer ha hs
  rw [FreeAt, hv, hd, hl.1, hl.2]
  refine (and_congr eq_comm eq_comm).trans ?_
  have he := solve_rows (z p) d (c d a) (s d a) U.1 (wave (-z p) a * U.2)
    (wave (z p) a * A.1) A.2 (det_one d a) (nonzero hp d a)
  rw [he, phase, Prod.ext_iff]
  rfl

private lemma rectangular (m p v a : ℝ) (hp : 0 < p) (ha : 0 < a) (U A : Pair) :
    Scatters m p 0 a (fun _ => v) U A ↔ A = barrier p (q m p v) a U := by
  constructor
  · rintro ⟨ψ,φ,hs,hw⟩
    obtain ⟨hl,hr⟩ := (equivalence hp ha hs U A).mp hw
    exact (right_match hp ha hs U A hl).mp hr
  · intro he
    obtain ⟨ψ,φ,hs,hv,hd⟩ := construct m p v a (U.1+A.2) (z p*(U.1-A.2))
    have hl : FreeAt p 0 ψ φ U.1 A.2 := by simpa [FreeAt, wave] using And.intro hv hd
    exact ⟨ψ,φ,hs,(equivalence hp ha hs U A).mpr ⟨hl,(right_match hp ha hs U A hl).mpr he⟩⟩

end Stationary

open Stationary in
theorem OMA.solution : type_of% @OMA.S_mo_345869.main := by
  constructor
  · intro m p l r _ hp hlr V ψ φ U A hs
    exact ⟨equivalence hp hlr hs U A, amplitudes hp hlr hs⟩
  · intro m p v a _ hp _ ha
    exact ⟨nonzero hp _ _, rectangular m p v a hp ha⟩
