import OMAStatements.S_mo_394413

namespace OMA.S_mo_394413

open Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section

private theorem monoIcc {f g : ℝ → ℝ} {r t : ℝ}
    (h : ∀ x ∈ Icc r t, HasDerivAt f (g x) x) (hg : ∀ x ∈ Icc r t, 0 ≤ g x) :
    MonotoneOn f (Icc r t) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (HasDerivAt.continuousOn h) (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))

private theorem zero_time : (0 : ℝ) ∈ timeInterval := ⟨le_rfl, Real.pi_pos.le⟩

private def energy {a : ℝ → ℝ} {n : ℕ} (Y : Oscillator a n) (t : ℝ) : ℝ :=
  Y.v t ^ 2 + (1 + (n : ℝ)^2) * a t * Y.y t ^ 2

set_option maxHeartbeats 1200000 in
private theorem energy_comparison {a a' : ℝ → ℝ}
    (ha : ∀ t ∈ timeInterval, HasDerivAt a (a' t) t)
    (hp : ∀ t ∈ timeInterval, 1 ≤ a t)
    {A B : ℝ} (hA : ∀ t ∈ timeInterval, a t ≤ A) (hB : ∀ t ∈ timeInterval, |a' t| ≤ B)
    (hK : 0 ≤ A + B) {n : ℕ} (Y : Oscillator a n)
    {s t : ℝ} (hs : s ∈ timeInterval) (ht : t ∈ timeInterval) (hst : s ≤ t) :
    energy Y t ≤ Real.exp ((A+B)*Real.pi) * energy Y s ∧
    energy Y s ≤ Real.exp ((A+B)*Real.pi) * energy Y t := by
  let K := A + B
  let e := energy Y
  -- The extra position term also controls the mode of frequency zero.
  let d := fun x => (1 + (n : ℝ)^2) * a' x * Y.y x ^ 2 + 2 * a x * Y.y x * Y.v x
  have e₀ (x) (hx : x ∈ timeInterval) : 0 ≤ e x := by
    have hx' := hp x hx
    dsimp [e, energy]
    positivity
  have ed (x) (hx : x ∈ timeInterval) : HasDerivAt e (d x) x := by
    have h := ((Y.dv x hx).pow 2).add
      (((ha x hx).const_mul (1 + (n : ℝ)^2)).mul ((Y.dy x hx).pow 2))
    exact h.congr_deriv (by dsimp [d]; ring)
  have db (x) (hx : x ∈ timeInterval) : |d x| ≤ K * e x := by
    have ap : 0 ≤ a x := (by linarith [hp x hx])
    have aa : |a x| = a x := abs_of_nonneg ap
    have h1 : (1+(n : ℝ)^2) * Y.y x ^ 2 ≤ e x := by
      dsimp [e, energy]
      have := mul_nonneg (show 0 ≤ (1+(n : ℝ)^2) * Y.y x ^ 2 by positivity)
        (sub_nonneg.mpr (hp x hx))
      nlinarith [sq_nonneg (Y.v x)]
    have h2 : |Y.y x| ^ 2 + |Y.v x| ^ 2 ≤ e x := by
      rw [sq_abs, sq_abs]
      dsimp [e, energy]
      have := mul_nonneg (sq_nonneg (Y.y x))
        (sub_nonneg.mpr (show 1 ≤ (1+(n : ℝ)^2) * a x by nlinarith [hp x hx]))
      nlinarith
    calc
      |d x| ≤ (1+(n : ℝ)^2) * |a' x| * Y.y x ^ 2 + a x * (2 * (|Y.y x| * |Y.v x|)) := by
        dsimp [d]
        refine (abs_add_le ..).trans_eq ?_
        rw [abs_mul, abs_mul, abs_pow, sq_abs, abs_of_nonneg (by positivity : 0 ≤ 1+(n : ℝ)^2)]
        rw [abs_mul, abs_mul, abs_mul, aa, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ B * e x + A * e x := by
        apply add_le_add
        · calc
            _ ≤ (1+(n : ℝ)^2) * B * Y.y x ^ 2 := by gcongr; exact hB x hx
            _ = B * ((1+(n : ℝ)^2) * Y.y x ^ 2) := by ring
            _ ≤ B * e x := mul_le_mul_of_nonneg_left (h1) ((abs_nonneg _).trans (hB x hx))
        · have hyy : 2 * (|Y.y x| * |Y.v x|) ≤ e x :=
            (show 2 * (|Y.y x| * |Y.v x|) ≤ |Y.y x|^2 + |Y.v x|^2 by
              nlinarith [sq_nonneg (|Y.y x| - |Y.v x|)]).trans h2
          exact mul_le_mul (hA x hx) hyy (by positivity) (ap.trans (hA x hx))
      _ = K * e x := by dsimp [K]; ring
  have subI : Icc s t ⊆ timeInterval := fun _ hx => ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
  have plus (x) (hx : x ∈ Icc s t) : HasDerivAt (fun z => Real.exp (K*z) * e z)
      (Real.exp (K*x) * (d x + K * e x)) x := by
    exact (((hasDerivAt_id x).const_mul K).exp.mul (ed x (subI hx))).congr_deriv
      (by simp only [id_eq, mul_one]; ring)
  have minus (x) (hx : x ∈ Icc s t) : HasDerivAt (fun z => -(Real.exp (-K*z) * e z))
      (Real.exp (-K*x) * (K * e x - d x)) x := by
    exact ((((hasDerivAt_id x).const_mul (-K)).exp.mul (ed x (subI hx))).neg).congr_deriv
      (by simp only [id_eq, mul_one]; ring)
  have hm := monoIcc minus (fun x hx =>
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((le_abs_self _).trans (db x (subI hx)))))
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hpl := monoIcc plus (fun x hx =>
    mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (db x (subI hx))).1]))
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hexp : Real.exp (K*t) ≤ Real.exp (K*Real.pi) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)
  constructor
  · have H := mul_le_mul_of_nonneg_left (neg_le_neg hm) (Real.exp_pos (K*t)).le
    simp only [neg_neg] at H
    calc
      e t = Real.exp (K*t) * (Real.exp (-K*t) * e t) := by
        rw [← mul_assoc, ← Real.exp_add, show K*t + -K*t = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (K*t) * (Real.exp (-K*s) * e s) := H
      _ ≤ Real.exp (K*Real.pi) * e s := by
        apply mul_le_mul hexp _ (mul_nonneg (Real.exp_pos _).le (e₀ s hs)) (Real.exp_pos _).le
        exact mul_le_of_le_one_left (e₀ s hs)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) hs.1))
  · calc
      e s ≤ Real.exp (K*s) * e s :=
        le_mul_of_one_le_left (e₀ s hs) (Real.one_le_exp_iff.mpr (mul_nonneg hK hs.1))
      _ ≤ Real.exp (K*t) * e t := hpl
      _ ≤ Real.exp (K*Real.pi) * e t := mul_le_mul_of_nonneg_right hexp (e₀ t ht)

private def Oscillator.combine {a : ℝ → ℝ} {n : ℕ} (Y Z : Oscillator a n)
    (r s : ℝ) : Oscillator a n where
  y t := Y.y t * r - Z.y t * s
  v t := Y.v t * r - Z.v t * s
  dy t ht := ((Y.dy t ht).mul_const r).sub ((Z.dy t ht).mul_const s)
  dv t ht := by
    exact (((Y.dv t ht).mul_const r).sub ((Z.dv t ht).mul_const s)).congr_deriv (by ring)

private def Y {a : ℝ → ℝ} {n : ℕ} (F : Fundamental a n) (s : ℝ) : Oscillator a n :=
  F.u.combine F.w (F.w.y s) (F.u.y s)

private def Z {a : ℝ → ℝ} {n : ℕ} (F : Fundamental a n) (s : ℝ) : Oscillator a n :=
  F.u.combine F.w (F.w.v s) (F.u.v s)

private theorem wronskian {a : ℝ → ℝ} {n : ℕ} (F : Fundamental a n) (s : ℝ)
    (hs : s ∈ timeInterval) : F.u.v s * F.w.y s - F.w.v s * F.u.y s = 1 := by
  let w := fun t => F.u.v t * F.w.y t - F.w.v t * F.u.y t
  have hd (t) (ht : t ∈ timeInterval) : HasDerivAt w 0 t := by
    exact (((F.u.dv t ht).mul (F.w.dy t ht)).sub ((F.w.dv t ht).mul (F.u.dy t ht))).congr_deriv
      (by ring)
  have hs' : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.1⟩
  have hsub : Icc 0 s ⊆ timeInterval := fun _ h => ⟨h.1, h.2.trans hs.2⟩
  have h₁ := monoIcc (fun t ht => hd t (hsub ht)) (fun _ _ => le_rfl) h0 hs' hs.1
  have h₂ := monoIcc (fun t ht => (hd t (hsub ht)).neg) (fun _ _ => by simp) h0 hs' hs.1
  have hw : w 0 = 1 := by simp [w, F.u0, F.u1, F.w0, F.w1]
  change w 0 ≤ w s at h₁
  change -w 0 ≤ -w s at h₂
  change w s = 1
  linarith

private theorem Y_init {a : ℝ → ℝ} {n : ℕ} (F : Fundamental a n)
    (s : ℝ) (hs : s ∈ timeInterval) :
    (Y F s).y s = 0 ∧ (Y F s).v s = 1 := by
  exact ⟨by dsimp [Y, Oscillator.combine]; ring, wronskian F s hs⟩

private theorem Z_init {a : ℝ → ℝ} {n : ℕ} (F : Fundamental a n)
    (s : ℝ) (hs : s ∈ timeInterval) :
    (Z F s).y s = -1 ∧ (Z F s).v s = 0 := by
  refine ⟨?_, by dsimp [Z, Oscillator.combine]; ring⟩
  dsimp [Z, Oscillator.combine]
  linarith [wronskian F s hs, mul_comm (F.u.y s) (F.w.v s), mul_comm (F.w.y s) (F.u.v s)]

private theorem timeInterior_sub : timeInterior ⊆ triangle := by
  intro p h
  exact ⟨⟨(h.1.trans h.2.1).le, h.2.2.le⟩,
    ⟨h.1.le, (h.2.1.trans h.2.2).le⟩, h.2.1.le⟩

set_option maxHeartbeats 1200000 in
private theorem energy_bounds {a a' : ℝ → ℝ}
    (ha : ∀ t ∈ timeInterval, HasDerivAt a (a' t) t)
    (hp : ∀ t ∈ timeInterval, 1 ≤ a t)
    {A B : ℝ} (hA : ∀ t ∈ timeInterval, a t ≤ A) (hB : ∀ t ∈ timeInterval, |a' t| ≤ B)
    (hA₁ : 1 ≤ A) (hK : 0 ≤ A + B) {n : ℕ} (F : Fundamental a n)
    {p : Time} (hx : p ∈ triangle) :
    let G := Real.exp ((A+B)*Real.pi)
    let u := Y F p.2
    let z := Z F p.2
    1 ≤ G * energy u p.1 ∧ |u.y p.1| ≤ G ∧ |u.v p.1| ≤ G ∧
      (n : ℝ) * |u.y p.1| ≤ G ∧ |z.y p.1| ≤ G*A ∧ |z.v p.1| ≤ G*A*((n : ℝ)+1) := by
  dsimp only
  let G := Real.exp ((A+B)*Real.pi)
  let u := Y F p.2
  let z := Z F p.2
  let m : ℝ := n
  have m₀ : 0 ≤ m := Nat.cast_nonneg _
  have hG : 1 ≤ G := Real.one_le_exp_iff.mpr (mul_nonneg hK Real.pi_pos.le)
  have g0 : 0 ≤ G := by linarith
  have a0 : 0 ≤ a p.1 := by linarith [hp p.1 hx.1]
  have a2 : 1 ≤ a p.1 := hp _ hx.1
  have eu : energy u p.2 = 1 := by
    obtain ⟨h1, h2⟩ := Y_init F p.2 hx.2.1
    simp [energy, u, h1, h2]
  have ez : energy z p.2 = (1+m^2)*a p.2 := by
    obtain ⟨h1, h2⟩ := Z_init F p.2 hx.2.1
    simp [energy, z, m, h1, h2]
  have hu := energy_comparison ha hp hA hB hK u hx.2.1 hx.1 hx.2.2
  rw [eu, mul_one] at hu
  have hz := (energy_comparison ha hp hA hB hK z hx.2.1 hx.1 hx.2.2).1
  rw [ez] at hz
  change energy z p.1 ≤ G * ((1+m^2)*a p.2) at hz
  have hz' : energy z p.1 ≤ (1+m^2)*(G*A) :=
    hz.trans (by rw [mul_left_comm]; gcongr; exact hA p.2 hx.2.1)
  have Eparts (W : Oscillator a n) :
      W.v p.1 ^ 2 ≤ energy W p.1 ∧ (1+m^2)*W.y p.1^2 ≤ energy W p.1 := by
    have h := mul_nonneg (show 0 ≤ (1+m^2)*W.y p.1^2 by positivity) (sub_nonneg.mpr a2)
    dsimp [energy, m] at *
    constructor
    · have hh : 0 ≤ (1+(n : ℝ)^2) * a p.1 * W.y p.1 ^ 2 := by positivity
      linarith
    · nlinarith [sq_nonneg (W.v p.1)]
  have u2 := (Eparts u).2.trans hu.1
  have uv2 := (Eparts u).1.trans hu.1
  have GG : G ≤ G^2 := by nlinarith
  have GA : 1 ≤ G*A := one_le_mul_of_one_le_of_one_le hG hA₁
  have z2 := (Eparts z).2.trans hz'
  have z2' : z.y p.1 ^ 2 ≤ G*A :=
    le_of_mul_le_mul_left z2 (by positivity : 0 < 1+m^2)
  have zv2 := (Eparts z).1.trans hz'
  have zVbound : (1+m^2)*(G*A) ≤ (G*A*(m+1))^2 := calc
    _ ≤ (m+1)^2*(G*A) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ (G*A*(m+1))^2 := by
      rw [mul_pow, mul_comm ((G*A)^2)]
      gcongr
      nlinarith
  refine ⟨hu.2, ?_, ?_, ?_, ?_, ?_⟩
  · have h := mul_nonneg (sq_nonneg m) (sq_nonneg (u.y p.1))
    nlinarith [sq_abs (u.y p.1), abs_nonneg (u.y p.1)]
  · nlinarith [sq_abs (u.v p.1), abs_nonneg (u.v p.1)]
  · have hsq : (m * |u.y p.1|)^2 ≤ G^2 := by
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (u.y p.1)]
    nlinarith [mul_nonneg m₀ (abs_nonneg (u.y p.1))]
  · nlinarith [sq_abs (z.y p.1), abs_nonneg (z.y p.1)]
  · have h := zv2.trans zVbound
    have : 0 ≤ G*A*(m+1) := by positivity
    nlinarith [sq_abs (z.v p.1), abs_nonneg (z.v p.1)]

private def kt {a : ℝ → ℝ} (F : ∀ n, Fundamental a n) (n : ℕ) (p : Time) : ℝ :=
  (Y (F n) p.2).v p.1

private def ks {a : ℝ → ℝ} (F : ∀ n, Fundamental a n) (n : ℕ) (p : Time) : ℝ :=
  (Z (F n) p.2).y p.1

private def kts {a : ℝ → ℝ} (F : ∀ n, Fundamental a n) (n : ℕ) (p : Time) : ℝ :=
  (Z (F n) p.2).v p.1

private def ktt {a : ℝ → ℝ} (F : ∀ n, Fundamental a n) (n : ℕ) (p : Time) : ℝ :=
  -(n : ℝ)^2 * a p.1 * kernel F n p

private def kss {a : ℝ → ℝ} (F : ∀ n, Fundamental a n) (n : ℕ) (p : Time) : ℝ :=
  -(n : ℝ)^2 * a p.2 * kernel F n p

private theorem kRules {a : ℝ → ℝ} (F : ∀ n, Fundamental a n) (n : ℕ) :
    Dt (kernel F n) (kt F n) ∧ Ds (kernel F n) (ks F n) ∧
    Dt (kt F n) (ktt F n) ∧ Ds (kt F n) (kts F n) ∧
    Dt (ks F n) (kts F n) ∧ Ds (ks F n) (kss F n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (Y (F n) p.2).dy p.1 (timeInterior_sub hp).1
  · intro p hp
    have h := (timeInterior_sub hp).2.1
    exact (((F n).w.dy p.2 h).const_mul ((F n).u.y p.1)).sub
      (((F n).u.dy p.2 h).const_mul ((F n).w.y p.1))
  · intro p hp
    exact (Y (F n) p.2).dv p.1 (timeInterior_sub hp).1
  · intro p hp
    have h := (timeInterior_sub hp).2.1
    exact (((F n).w.dy p.2 h).const_mul ((F n).u.v p.1)).sub
      (((F n).u.dy p.2 h).const_mul ((F n).w.v p.1))
  · intro p hp
    exact (Z (F n) p.2).dy p.1 (timeInterior_sub hp).1
  · intro p hp
    have h := (timeInterior_sub hp).2.1
    exact ((((F n).w.dv p.2 h).const_mul ((F n).u.y p.1)).sub
      (((F n).u.dv p.2 h).const_mul ((F n).w.y p.1))).congr_deriv (by
        dsimp [kss, kernel]
        ring)

private theorem continuousKernels {a : ℝ → ℝ} (F : ∀ n, Fundamental a n)
    (ha : ContinuousOn a timeInterval) (n : ℕ) :
    ContinuousOn (kernel F n) triangle ∧ ContinuousOn (kt F n) triangle ∧
    ContinuousOn (ks F n) triangle ∧ ContinuousOn (kts F n) triangle ∧
    ContinuousOn (ktt F n) triangle ∧ ContinuousOn (kss F n) triangle := by
  let fst : Time → ℝ := Prod.fst
  let snd : Time → ℝ := Prod.snd
  have h1 : MapsTo fst triangle timeInterval := fun _ hp => hp.1
  have h2 : MapsTo snd triangle timeInterval := fun _ hp => hp.2.1
  have C (g : ℝ → ℝ) (hg : ContinuousOn g timeInterval) :
      ContinuousOn (fun p => g p.1) triangle ∧ ContinuousOn (fun p => g p.2) triangle :=
    ⟨hg.comp continuous_fst.continuousOn h1, hg.comp continuous_snd.continuousOn h2⟩
  obtain ⟨uy1, uy2⟩ := C _ (HasDerivAt.continuousOn (F n).u.dy)
  obtain ⟨uv1, uv2⟩ := C _ (HasDerivAt.continuousOn (F n).u.dv)
  obtain ⟨wy1, wy2⟩ := C _ (HasDerivAt.continuousOn (F n).w.dy)
  obtain ⟨wv1, wv2⟩ := C _ (HasDerivAt.continuousOn (F n).w.dv)
  have h : ContinuousOn (kernel F n) triangle := (uy1.mul wy2).sub (wy1.mul uy2)
  exact ⟨h, (uv1.mul wy2).sub (wv1.mul uy2), (uy1.mul wv2).sub (wy1.mul uv2),
    (uv1.mul wv2).sub (wv1.mul uv2), (continuousOn_const.mul (C a ha).1).mul h,
    (continuousOn_const.mul (C a ha).2).mul h⟩

private theorem openInterior : IsOpen timeInterior := by
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))

section Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev finiteSum (k : ℕ → Time → ℝ) (c : Coeff E) (s : Finset ℕ) (p : Time) :=
  ∑ n ∈ s, lp.single 2 n (k n p • c n)

private theorem series {c : Coeff E} {k : ℕ → Time → ℝ} {w : Coeff ℝ}
    (h : ∀ p ∈ triangle, ∀ n, ‖k n p • c n‖ ≤ ‖w n‖) :
    (∀ p ∈ triangle, HasSum (fun n => lp.single 2 n (k n p • c n)) (spectralSum k c p)) ∧
    (∀ p ∈ triangle, ∀ n, spectralSum k c p n = k n p • c n) ∧
    TendstoUniformlyOn (finiteSum k c) (spectralSum k c) atTop triangle := by
  let z (p : Time) (hp : p ∈ triangle) : Coeff E :=
    ⟨fun n => k n p • c n, (lp.memℓp w).mono' (h p hp)⟩
  have hz (p : Time) (hp : p ∈ triangle) :
      HasSum (fun n => lp.single 2 n (k n p • c n)) (z p hp) :=
    lp.hasSum_single (by norm_num) _
  have hEq (p : Time) (hp : p ∈ triangle) : spectralSum k c p = z p hp :=
    (hz p hp).tsum_eq
  refine ⟨fun p hp => (hEq p hp).symm ▸ hz p hp, fun p hp n => ?_, ?_⟩
  · rw [hEq p hp]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hw : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, lp.single 2 n (w n)) atTop (𝓝 w) :=
    lp.hasSum_single (by norm_num) w
  filter_upwards [Metric.tendsto_nhds.mp hw ε hε] with s hs p hp
  have hb : ‖z p hp - finiteSum k c s p‖ ≤ ‖w - ∑ n ∈ s, lp.single 2 n (w n)‖ := by
    -- The same square-summable tail bounds every parameter value.
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
      Finset.sum_pi_single]
    change ‖k n p • c n - (if n ∈ s then k n p • c n else 0)‖ ≤
        ‖w n - (if n ∈ s then w n else 0)‖
    by_cases hn : n ∈ s
    · simp [hn]
    · simpa [hn] using h p hp n
  rw [dist_comm, dist_eq_norm] at hs
  rw [dist_eq_norm, hEq p hp]
  exact hb.trans_lt hs

private theorem series_cont {c : Coeff E} {k : ℕ → Time → ℝ}
    (hc : ∀ n, ContinuousOn (k n) triangle)
    (hu : TendstoUniformlyOn (finiteSum k c) (spectralSum k c) atTop triangle) :
    ContinuousOn (spectralSum k c) triangle := by
  apply hu.continuousOn
  apply Frequently.of_forall
  intro s
  apply continuousOn_finsetSum
  intro n _
  exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => E) 2 n).continuous.comp_continuousOn
    ((hc n).smul continuousOn_const)

private theorem series_deriv {c : Coeff E} {k d : ℕ → Time → ℝ}
    (hf : TendstoUniformlyOn (finiteSum k c) (spectralSum k c) atTop triangle)
    (hd : TendstoUniformlyOn (finiteSum d c) (spectralSum d c) atTop triangle)
    {line : ℝ → Time} {x : ℝ} (hl : Continuous line) (hx : line x ∈ timeInterior)
    (hder : ∀ n r, line r ∈ timeInterior → HasDerivAt (fun q => k n (line q)) (d n (line r)) r) :
    HasDerivAt (fun q => spectralSum k c (line q)) (spectralSum d c (line x)) x := by
  let T := line ⁻¹' timeInterior
  have hU : TendstoUniformlyOn (fun s q => finiteSum d c s (line q))
      (fun q => spectralSum d c (line q)) atTop T :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (Metric.tendstoUniformlyOn_iff.mp hd ε hε).mono
        (fun s hs q hq => hs (line q) (timeInterior_sub hq))
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun s q => finiteSum k c s (line q))
    (openInterior.preimage hl) hU ?_ ?_ hx
  · apply Eventually.of_forall
    intro s r hr
    apply HasDerivAt.fun_sum
    intro n hn
    have h := (hder n r hr).smul_const (c n)
    exact ((lp.singleContinuousLinearMap ℝ (fun _ : ℕ => E) 2 n).hasFDerivAt.comp_hasDerivAt r h)
  · intro r hr
    exact hf.tendsto_at (timeInterior_sub hr)

private theorem dt_coordinates {c : Coeff E} {f g : Time → Coeff E} {k d : ℕ → Time → ℝ}
    (hf : ∀ p ∈ timeInterior, ∀ n, f p n = k n p • c n)
    (hd : ∀ n, Dt (k n) (d n)) (hg : Dt f g) :
    ∀ p ∈ timeInterior, ∀ n, g p n = d n p • c n := by
  intro p hp n
  let L := lp.evalCLM ℝ (fun _ : ℕ => E) 2 n
  have h := L.hasFDerivAt.comp_hasDerivAt p.1 (hg p hp)
  have hm : ∀ᶠ q in 𝓝 p.1, (q, p.2) ∈ timeInterior :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (openInterior.mem_nhds hp)
  have he : (fun q => k n (q, p.2) • c n) =ᶠ[𝓝 p.1] (fun q => L (f (q, p.2))) := by
    filter_upwards [hm] with q hq
    exact (hf (q,p.2) hq n).symm
  exact (h.congr_of_eventuallyEq he).unique ((hd n p hp).smul_const (c n))

omit [NormedSpace ℝ E] in
private theorem finiteSquares (c : Coeff E) (s : Finset ℕ) :
    ∑ n ∈ s, ‖c n‖^2 ≤ ‖c‖^2 := by
  have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa only [ht, Real.rpow_two] using
    lp.sum_rpow_le_norm_rpow (by rw [ht]; norm_num) c s

omit [NormedSpace ℝ E] in
private theorem weight_mem (c : Coeff E) (h : Summable (fun n : ℕ => (n : ℝ)^2 * ‖c n‖^2)) :
    Memℓp (fun n : ℕ => ((n : ℝ)+1) * ‖c n‖) 2 := by
  have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h' : Memℓp (fun n : ℕ => (n : ℝ) * ‖c n‖) 2 := by
    rw [memℓp_gen_iff (by rw [ht]; norm_num)]
    simpa only [ht, Real.rpow_two, Real.norm_eq_abs, abs_mul, sq_abs, mul_pow] using h
  convert h'.add (lp.memℓp c).norm using 1
  ext n
  change ((n : ℝ)+1) * ‖c n‖ = (n : ℝ) * ‖c n‖ + ‖c n‖
  ring

end Series

private theorem frequency_inequality (n : ℕ) (a : ℝ) (ha : 1 ≤ a) :
    (n : ℝ)^2 * (1 + 2*(n : ℝ)^2) * a ≤ 3 * ((n : ℝ)^2 * a)^2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : 1 ≤ (n : ℝ)^2 := by nlinarith
  have h3 : (n : ℝ)^2 ≤ (n : ℝ)^2*a := le_mul_of_one_le_right (sq_nonneg _) ha
  calc
    _ ≤ (n : ℝ)^2 * (3*(n : ℝ)^2) * a := by gcongr; linarith
    _ ≤ 3 * ((n : ℝ)^2 * a)^2 := by
      calc
        _ = (3 * ((n : ℝ)^2*a)) * (n : ℝ)^2 := by ring
        _ ≤ (3 * ((n : ℝ)^2*a)) * ((n : ℝ)^2*a) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring

set_option maxHeartbeats 1200000 in
private theorem necessary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a a' : ℝ → ℝ} (ha : ∀ t ∈ timeInterval, HasDerivAt a (a' t) t)
    (hp : ∀ t ∈ timeInterval, 1 ≤ a t)
    {A B : ℝ} (hA : ∀ t ∈ timeInterval, a t ≤ A) (hB : ∀ t ∈ timeInterval, |a' t| ≤ B)
    (hA₁ : 1 ≤ A) (hK : 0 ≤ A + B) (F : ∀ n, Fundamental a n) (c : Coeff E)
    (fTT : Time → Coeff E) (hcont : ContinuousOn fTT triangle)
    (hTT : ∀ p ∈ timeInterior, ∀ n, fTT p n = ktt F n p • c n) :
    Summable (fun n : ℕ => (n : ℝ)^2 * ‖c n‖^2) := by
  let G := Real.exp ((A+B)*Real.pi)
  have gpos : 0 < G := Real.exp_pos _
  let s := Real.pi/4
  let l := Real.pi/2
  let r := 3*Real.pi/4
  have hπ := Real.pi_pos
  have hlr : l < r := by dsimp [l,r]; linarith
  have hin (x) (hx : x ∈ Icc l r) : (x,s) ∈ timeInterior := by
    change 0 < s ∧ s < x ∧ x < Real.pi
    rcases hx with ⟨hx1,hx2⟩
    dsimp [s,l,r] at *
    exact ⟨by linarith, by linarith, by linarith⟩
  have hc : ContinuousOn (fun x => fTT (x,s)) (Icc l r) :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => timeInterior_sub (hin x hx))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : l ∈ Icc l r := ⟨le_rfl,hlr.le⟩
  have hr : r ∈ Icc l r := ⟨hlr.le,le_rfl⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM l hl)
  let U (n : ℕ) := Y (F n) s
  let w (n : ℕ) := ‖c n‖^2
  let D (n : ℕ) (x : ℝ) := ‖fTT (x,s) n‖^2
  have hD (n x) (hx : x ∈ Icc l r) :
      D n x = ((n : ℝ)^2*a x)^2 * (U n).y x^2 * w n := by
    change ‖fTT (x,s) n‖^2 = _
    rw [hTT _ (hin x hx), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    change ((-(n : ℝ)^2 * a x * (U n).y x)^2) * w n = _
    ring
  let C := M^2 + G^2*‖c‖^2
  let delta := r-l
  have delpos : 0 < delta := sub_pos.mpr hlr
  apply summable_of_sum_le (c := G*(3*M^2 + 2*C/delta)) (fun _ => by positivity)
  intro S
  let W := ∑ n ∈ S, (n : ℝ)^2 * w n
  -- The derivative of the position-velocity product recovers the energy,
  -- up to a term bounded by the second time derivative.
  let P (x : ℝ) := ∑ n ∈ S, (n : ℝ)^2 * (U n).y x * (U n).v x * w n
  let dP (n : ℕ) (x : ℝ) :=
    ((n : ℝ)^2 * energy (U n) x -
      (n : ℝ)^2 * (1+2*(n : ℝ)^2) * a x * (U n).y x^2) * w n
  have ddy (x) (hx : x ∈ Icc l r) :
      HasDerivAt P (∑ n ∈ S, dP n x) x := by
    apply HasDerivAt.fun_sum
    intro n _
    have hx' : x ∈ timeInterval := (timeInterior_sub (hin x hx)).1
    exact (((((U n).dy x hx').const_mul ((n : ℝ)^2)).mul ((U n).dv x hx')).mul_const
      (w n)).congr_deriv (by dsimp [dP, energy]; ring)
  have Dsum (x) (hx : x ∈ Icc l r) : ∑ n ∈ S, D n x ≤ M^2 :=
    (finiteSquares (fTT (x,s)) S).trans (by gcongr; exact hM x hx)
  have Hlow (x) (hx : x ∈ Icc l r) : W/G - 3*M^2 ≤ ∑ n ∈ S, dP n x := by
    have h := timeInterior_sub (hin x hx)
    have hn (n : ℕ) :
        (n : ℝ)^2 * w n / G - 3 * D n x ≤ dP n x := by
      have E0 := (energy_bounds ha hp hA hB hA₁ hK (F n) h).1
      change 1 ≤ G * energy (U n) x at E0
      have hE : 1/G ≤ energy (U n) x := (div_le_iff₀ gpos).2 (by linarith)
      have h₁ := mul_le_mul_of_nonneg_left hE (show 0 ≤ (n : ℝ)^2 * w n by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (frequency_inequality n (a x) (hp x h.1))
        (show 0 ≤ (U n).y x^2 * w n by positivity)
      rw [hD n x hx]
      dsimp [dP]
      linarith only [h₁, h₂, show (n : ℝ)^2 * w n / G =
        (n : ℝ)^2 * w n * (1/G) by ring]
    have HS := Finset.sum_le_sum fun n (_ : n ∈ S) => hn n
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at HS
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (Dsum x hx) (by norm_num)) _).trans HS
  have Habs (x) (hx : x ∈ Icc l r) : |P x| ≤ C := by
    have h := timeInterior_sub (hin x hx)
    have hterm (n : ℕ) : |(n : ℝ)^2 * (U n).y x * (U n).v x * w n| ≤ D n x + G^2*w n := by
      have hv := (energy_bounds ha hp hA hB hA₁ hK (F n) h).2.2.1
      change |(U n).v x| ≤ G at hv
      have a0 : 0 ≤ a x := by linarith [hp x h.1]
      have hr' : (n : ℝ)^2 * |(U n).y x| ≤ (n : ℝ)^2 * a x * |(U n).y x| := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (sq_nonneg _) (hp x h.1)) (abs_nonneg _)
      have B1 : (n : ℝ)^2 * |(U n).y x| * |(U n).v x| ≤
          ((n : ℝ)^2 * a x * |(U n).y x|) * G :=
        mul_le_mul hr' hv (abs_nonneg _) (by positivity)
      have B2 := sq_nonneg (((n : ℝ)^2 * a x * |(U n).y x|) - G)
      have B3 : ((n : ℝ)^2 * a x * |(U n).y x|)^2 =
          ((n : ℝ)^2 * a x)^2 * (U n).y x^2 := by rw [mul_pow, sq_abs]
      have B4 : (n : ℝ)^2 * |(U n).y x| * |(U n).v x| ≤
          ((n : ℝ)^2 * a x)^2 * (U n).y x^2 + G^2 := by
        have hsq := add_nonneg (sq_nonneg ((n : ℝ)^2 * a x * |(U n).y x|)) (sq_nonneg G)
        nlinarith only [B1, B2, B3, hsq]
      have w0 : 0 ≤ w n := by dsimp [w]; positivity
      rw [hD n x hx, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ)),
        abs_of_nonneg w0, ← add_mul]
      exact mul_le_mul_of_nonneg_right B4 w0
    calc
      |P x| ≤ ∑ n ∈ S, |(n : ℝ)^2 * (U n).y x * (U n).v x * w n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S, (D n x + G^2*w n) := Finset.sum_le_sum fun n _ => hterm n
      _ ≤ C := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (Dsum x hx) (mul_le_mul_of_nonneg_left (finiteSquares c S) (sq_nonneg _))
  let L := W/G - 3*M^2
  have hmono : MonotoneOn (fun x => P x - x*L) (Icc l r) := by
    apply monoIcc (g := fun x => (∑ n ∈ S, dP n x)-L)
    · intro x hx
      exact ((ddy x hx).sub ((hasDerivAt_id x).mul_const L)).congr_deriv (by simp)
    · exact fun x hx => sub_nonneg.mpr (Hlow x hx)
  have he := hmono hl hr hlr.le
  have hle : L*delta ≤ 2*C := by
    dsimp [delta]
    change P l - l*L ≤ P r - r*L at he
    linarith only [he, (le_abs_self _).trans (Habs r hr), (neg_le_abs _).trans (Habs l hl)]
  have h3 : W/G ≤ 3*M^2 + 2*C/delta := by
    have := (le_div_iff₀ delpos).2 hle
    dsimp [L] at this
    linarith
  have h4 := (div_le_iff₀ gpos).1 h3
  simpa only [W, w, mul_comm (3*M^2 + 2*C/delta)] using h4

set_option maxHeartbeats 1200000 in
private theorem solve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a a' : ℝ → ℝ) (ha : ∀ t ∈ timeInterval, HasDerivAt a (a' t) t)
    (hca : ContinuousOn a' timeInterval) (hp : ∀ t ∈ timeInterval, 1 ≤ a t)
    (F : ∀ n, Fundamental a n) (c : Coeff E) :
    (∀ p ∈ triangle, HasSum (fun n => lp.single 2 n (kernel F n p • c n))
      (spectralSum (kernel F) c p)) ∧
    (TwiceOnTriangle (spectralSum (kernel F) c) ↔
      Summable (fun n : ℕ => (n : ℝ)^2 * ‖c n‖^2)) := by
  have hac := HasDerivAt.continuousOn ha
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hca
  have hA' (t) (ht : t ∈ timeInterval) : a t ≤ A := (Real.le_norm_self _).trans (hA t ht)
  have hB' (t) (ht : t ∈ timeInterval) : |a' t| ≤ B := hB t ht
  have hA₁ := (hp 0 zero_time).trans (hA' 0 zero_time)
  have B0 := (abs_nonneg _).trans (hB' 0 zero_time)
  have hK : 0 ≤ A+B := by linarith
  let G := Real.exp ((A+B)*Real.pi)
  have hG : 1 ≤ G := Real.one_le_exp_iff.mpr (mul_nonneg hK Real.pi_pos.le)
  have G0 : 0 ≤ G := by linarith
  have A0 : 0 ≤ A := by linarith
  let w : Coeff ℝ := ⟨fun n => G*‖c n‖, (lp.memℓp c).norm.const_smul G⟩
  have hb (p) (hx : p ∈ triangle) (n : ℕ) : ‖kernel F n p • c n‖ ≤ ‖w n‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    change |kernel F n p| * ‖c n‖ ≤ |G*‖c n‖|
    rw [abs_of_nonneg (mul_nonneg G0 (norm_nonneg (c n)))]
    exact mul_le_mul_of_nonneg_right (energy_bounds ha hp hA' hB' hA₁ hK (F n) hx).2.1
      (norm_nonneg _)
  obtain ⟨hsum,hcoord,hu⟩ := series hb
  refine ⟨hsum, ?_, ?_⟩
  · rintro ⟨ft, fs, ftt, fts, fst, fss, hc, hct, hcs, hctt, hcts, hcst, hcss,
      ht, hs, htt, hts, hst, hss⟩
    have ftc := dt_coordinates (fun p h => hcoord p (timeInterior_sub h))
      (fun n => (kRules F n).1) ht
    have fttc := dt_coordinates ftc (fun n => (kRules F n).2.2.1) htt
    exact necessary ha hp hA' hB' hA₁ hK F c ftt hctt fttc
  · intro H
    let W : Coeff ℝ := ⟨fun n => (G*A)*(((n : ℝ)+1)*‖c n‖),
      (weight_mem c H).const_smul (G*A)⟩
    have C1 : G ≤ G*A := le_mul_of_one_le_right G0 hA₁
    have C0 : 0 ≤ G*A := mul_nonneg G0 A0
    have N1 (n : ℕ) : 1 ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have bound (k : ℕ → Time → ℝ) (hk : ∀ p ∈ triangle, ∀ n,
        |k n p| ≤ G*A*((n : ℝ)+1)) :
        ∀ p ∈ triangle, ∀ n, ‖k n p • c n‖ ≤ ‖W n‖ := by
      intro p hx n
      rw [norm_smul, Real.norm_eq_abs]
      change |k n p| * ‖c n‖ ≤ |(G*A)*(((n : ℝ)+1)*‖c n‖)|
      rw [abs_of_nonneg (mul_nonneg C0 (mul_nonneg (zero_le_one.trans (N1 n)) (norm_nonneg (c n)))),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk p hx n) (norm_nonneg _)
    have hTT (p) (hx : p ∈ triangle) (n : ℕ) (x : ℝ) (hx' : x ∈ timeInterval) :
        |-(n : ℝ)^2 * a x * kernel F n p| ≤ G*A*((n : ℝ)+1) := by
      have h := (energy_bounds ha hp hA' hB' hA₁ hK (F n) hx).2.2.2.1
      have a0 : 0 ≤ a x := by linarith [hp x hx']
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (n : ℝ)), abs_of_nonneg a0]
      calc
        _ = ((n : ℝ) * |kernel F n p|) * a x * (n : ℝ) := by ring
        _ ≤ G*A*((n : ℝ)+1) := by
          gcongr
          · exact h
          · exact hA' x hx'
          · linarith
    have htU := (series (bound (kt F) fun p hx n =>
      (energy_bounds ha hp hA' hB' hA₁ hK (F n) hx).2.2.1.trans
        (C1.trans (le_mul_of_one_le_right C0 (N1 n))))).2.2
    have hsU := (series (bound (ks F) fun p hx n =>
      (energy_bounds ha hp hA' hB' hA₁ hK (F n) hx).2.2.2.2.1.trans
        (le_mul_of_one_le_right C0 (N1 n)))).2.2
    have htsU := (series (bound (kts F) fun p hx n =>
      (energy_bounds ha hp hA' hB' hA₁ hK (F n) hx).2.2.2.2.2)).2.2
    have httU := (series (bound (ktt F) fun p hx n => hTT p hx n p.1 hx.1)).2.2
    have hssU := (series (bound (kss F) fun p hx n => hTT p hx n p.2 hx.2.1)).2.2
    have T (k d : ℕ → Time → ℝ)
        (hk : TendstoUniformlyOn (finiteSum k c) (spectralSum k c) atTop triangle)
        (hd : TendstoUniformlyOn (finiteSum d c) (spectralSum d c) atTop triangle)
        (hr : ∀ n, Dt (k n) (d n)) : Dt (spectralSum k c) (spectralSum d c) := by
      intro p hx
      exact series_deriv hk hd (continuous_id.prodMk continuous_const) hx
        (fun n r hm => hr n (r,p.2) hm)
    have S (k d : ℕ → Time → ℝ)
        (hk : TendstoUniformlyOn (finiteSum k c) (spectralSum k c) atTop triangle)
        (hd : TendstoUniformlyOn (finiteSum d c) (spectralSum d c) atTop triangle)
        (hr : ∀ n, Ds (k n) (d n)) : Ds (spectralSum k c) (spectralSum d c) := by
      intro p hx
      exact series_deriv hk hd (continuous_const.prodMk continuous_id) hx
        (fun n r hm => hr n (p.1,r) hm)
    have CC := continuousKernels F hac
    have KD := kRules F
    exact ⟨spectralSum (kt F) c, spectralSum (ks F) c, spectralSum (ktt F) c,
      spectralSum (kts F) c, spectralSum (kts F) c, spectralSum (kss F) c,
      series_cont (fun n => (CC n).1) hu,
      series_cont (fun n => (CC n).2.1) htU, series_cont (fun n => (CC n).2.2.1) hsU,
      series_cont (fun n => (CC n).2.2.2.2.1) httU,
      series_cont (fun n => (CC n).2.2.2.1) htsU,
      series_cont (fun n => (CC n).2.2.2.1) htsU,
      series_cont (fun n => (CC n).2.2.2.2.2) hssU,
      T _ _ hu htU (fun n => (KD n).1), S _ _ hu hsU (fun n => (KD n).2.1),
      T _ _ htU httU (fun n => (KD n).2.2.1), S _ _ htU htsU (fun n => (KD n).2.2.2.1),
      T _ _ hsU htsU (fun n => (KD n).2.2.2.2.1), S _ _ hsU hssU (fun n => (KD n).2.2.2.2.2)⟩

end

end OMA.S_mo_394413

theorem OMA.solution : type_of% @OMA.S_mo_394413.main := @OMA.S_mo_394413.solve
