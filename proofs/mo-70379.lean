import OMAStatements.S_mo_70379

noncomputable section

open scoped Interval Topology
open Set Filter MeasureTheory
open OMA.S_mo_70379

namespace OMA

private theorem mo_deriv_exp (k x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (k * t)) (k * Real.exp (k * x)) x := by
  convert ((hasDerivAt_id x).const_mul k).exp using 1 <;> simp [mul_comm]

private theorem mo_sub (a b c : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    linOp a b c (fun t => f t - g t) x = linOp a b c f x - linOp a b c g x := by
  have hd : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t := by
    funext t
    exact ((hf.differentiable (by norm_num) t).hasDerivAt.sub
      (hg.differentiable (by norm_num) t).hasDerivAt).deriv
  simp only [linOp, hd]
  have hdd : HasDerivAt (fun t => deriv f t - deriv g t)
      (deriv (deriv f) x - deriv (deriv g) x) x :=
    (hf.differentiable_deriv_two x).hasDerivAt.sub (hg.differentiable_deriv_two x).hasDerivAt
  rw [hdd.deriv]
  ring

private theorem mo_cont_op (a b c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (linOp a b c f) := by
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact ((continuous_const.mul hf.continuous).sub
    (continuous_const.mul hd.continuous)).sub (continuous_const.mul hd.continuous_deriv_one)

private theorem mo_roots (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    let r := rootPlus a b c
    let s := rootMinus a b c
    s < r ∧ a * r ^ 2 + b * r - c = 0 ∧ a * s ^ 2 + b * s - c = 0 := by
  have hD : 0 < b ^ 2 + 4 * a * c := by positivity
  have hP := Real.sqrt_pos.2 hD
  have hS := Real.sq_sqrt hD.le
  dsimp [rootPlus, rootMinus]
  refine ⟨(div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith), ?_, ?_⟩ <;>
    generalize Real.sqrt (b ^ 2 + 4 * a * c) = z at hS ⊢ <;>
    field_simp [ha.ne'] <;> linear_combination hS

private def mo_mode (q : ℝ → ℝ) (k B d x : ℝ) : ℝ :=
  Real.exp (k * x) * (B + d * ∫ t in (0 : ℝ)..x, Real.exp (-k * t) * q t)

private theorem mo_mode_deriv {q : ℝ → ℝ} (hq : Continuous q) (k B d x : ℝ) :
    HasDerivAt (mo_mode q k B d) (k * mo_mode q k B d x + d * q x) x := by
  have hi : Continuous (fun t : ℝ => Real.exp (-k * t) * q t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hq
  have h := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 x)
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  have H : HasDerivAt (mo_mode q k B d) _ x :=
    (mo_deriv_exp k x).mul ((h.const_mul d).const_add B)
  convert H using 1
  have he : Real.exp (k * x) * Real.exp (-k * x) = 1 := by
    rw [← Real.exp_add, show k * x + -k * x = 0 by ring, Real.exp_zero]
  dsimp [mo_mode]
  linear_combination -(d * q x) * he

private theorem mo_quad {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {q : ℝ → ℝ} (hq : Continuous q) (A B : ℝ) :
    let f := continuation a b c q A B
    ContDiff ℝ 2 f ∧ linOp a b c f = q ∧
      f 0 = A + B ∧ deriv f 0 = rootPlus a b c * A + rootMinus a b c * B := by
  let r := rootPlus a b c
  let s := rootMinus a b c
  obtain ⟨hrs, hr, hs⟩ := mo_roots a b c ha hc
  change s < r at hrs
  change a * r ^ 2 + b * r - c = 0 at hr
  change a * s ^ 2 + b * s - c = 0 at hs
  let D := a * (r - s)
  have hD : D ≠ 0 := mul_ne_zero ha.ne' (sub_ne_zero.mpr hrs.ne')
  let u := mo_mode q r A (-1 / D)
  let v := mo_mode q s B (1 / D)
  have hf : continuation a b c q A B = fun x => u x + v x := by
    funext x
    dsimp [continuation, mo_mode, u, v, D, r, s]
    ring
  have hu := mo_mode_deriv hq r A (-1 / D)
  have hv := mo_mode_deriv hq s B (1 / D)
  have hd (x : ℝ) : HasDerivAt (fun t => u t + v t) (r * u x + s * v x) x := by
    have hh : HasDerivAt (fun t => u t + v t)
        ((r * u x + (-1 / D) * q x) + (s * v x + (1 / D) * q x)) x :=
      (hu x).add (hv x)
    convert hh using 1
    ring
  have he : deriv (fun t => u t + v t) = fun t => r * u t + s * v t :=
    funext fun x => (hd x).deriv
  have hdd (x : ℝ) : HasDerivAt (fun t => r * u t + s * v t)
      (r * (r * u x + (-1 / D) * q x) + s * (s * v x + (1 / D) * q x)) x :=
    ((hu x).const_mul r).add ((hv x).const_mul s)
  have hCu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hCv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  dsimp only
  rw [hf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [he, contDiff_one_iff_deriv]
    refine ⟨fun x => (hdd x).differentiableAt, ?_⟩
    simp_rw [(funext fun x => (hdd x).deriv : deriv (fun t => r * u t + s * v t) = _)]
    fun_prop
  · funext x
    simp only [linOp, he, (hdd x).deriv]
    have hqterm : a * (r - s) * (1 / D) = 1 := by
      change D * (1 / D) = 1
      field_simp
    linear_combination -(u x) * hr - (v x) * hs + q x * hqterm
  · simp [u, v, mo_mode]
  · rw [he]
    simp [u, v, mo_mode, r, s]

private theorem mo_first_order {S : Set ℝ} (ho : IsOpen S) (hp : IsPreconnected S)
    {y : ℝ → ℝ} (hy : Differentiable ℝ y) (k : ℝ)
    (hy' : ∀ x ∈ S, deriv y x = k * y x) {z : ℝ} (hz : z ∈ S) (hzero : y z = 0) :
    ∀ x ∈ S, y x = 0 := by
  let v : ℝ → ℝ := fun x => Real.exp (-k * x) * y x
  have hv (x : ℝ) : HasDerivAt v
      (-k * Real.exp (-k * x) * y x + Real.exp (-k * x) * deriv y x) x :=
    (mo_deriv_exp (-k) x).mul (hy x).hasDerivAt
  have hd : S.EqOn (deriv v) 0 := by
    intro x hx
    change deriv v x = 0
    rw [(hv x).deriv, hy' x hx]
    ring
  intro x hx
  have he := ho.is_const_of_deriv_eq_zero hp
    (fun t _ => (hv t).differentiableAt.differentiableWithinAt) hd hx hz
  change Real.exp (-k * x) * y x = Real.exp (-k * z) * y z at he
  rw [hzero, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne'

private theorem mo_unique {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {S : Set ℝ} (ho : IsOpen S) (hp : IsPreconnected S)
    {h : ℝ → ℝ} (hC : ContDiff ℝ 2 h)
    (hode : ∀ x ∈ S, linOp a b c h x = 0)
    {z : ℝ} (hz : z ∈ S) (hz₀ : h z = 0) (hz₁ : deriv h z = 0) :
    ∀ x ∈ S, h x = 0 := by
  let r := rootPlus a b c
  let s := rootMinus a b c
  obtain ⟨(hrs : s < r), (hr : a * r ^ 2 + b * r - c = 0),
    (hs : a * s ^ 2 + b * s - c = 0)⟩ := mo_roots a b c ha hc
  have hsum : a * (r + s) + b = 0 := by
    have hh : (r - s) * (a * (r + s) + b) = 0 := by linear_combination hr - hs
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hrs.ne')
  have hprod : a * r * s + c = 0 := by linear_combination s * hsum - hs
  let y : ℝ → ℝ := fun x => deriv h x - s * h x
  have hhd := hC.differentiable (by norm_num)
  have hyd (x : ℝ) : HasDerivAt y (deriv (deriv h) x - s * deriv h x) x :=
    (hC.differentiable_deriv_two x).hasDerivAt.sub
    ((hhd x).hasDerivAt.const_mul s)
  have hy : ∀ x ∈ S, y x = 0 := by
    refine mo_first_order ho hp (fun x => (hyd x).differentiableAt) r ?_ hz ?_
    · intro x hx
      rw [(hyd x).deriv]
      apply (mul_left_cancel₀ ha.ne')
      have hox := hode x hx
      unfold linOp at hox
      dsimp [y]
      linear_combination -hox - deriv h x * hsum + h x * hprod
    · simp [y, hz₀, hz₁]
  exact mo_first_order ho hp hhd s (fun x hx => sub_eq_zero.mp (hy x hx)) hz hz₀

private theorem mo_linear {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {q : ℝ → ℝ} (hq : Continuous q) (f : ℝ → ℝ) :
    (ContDiff ℝ 2 f ∧ linOp a b c f = q) ↔
      ∃ A B, f = continuation a b c q A B := by
  constructor
  · rintro ⟨hf, hfq⟩
    let r := rootPlus a b c
    let s := rootMinus a b c
    have hrs : r - s ≠ 0 := sub_ne_zero.mpr (mo_roots a b c ha hc).1.ne'
    let A := (deriv f 0 - s * f 0) / (r - s)
    let B := f 0 - A
    refine ⟨A, B, ?_⟩
    let g := continuation a b c q A B
    obtain ⟨hg, hgq, hg₀, hg₁⟩ := mo_quad ha hc hq A B
    change g 0 = A + B at hg₀
    change deriv g 0 = r * A + s * B at hg₁
    change ContDiff ℝ 2 g at hg
    have he := mo_unique ha hc (S := univ) isOpen_univ isPreconnected_univ (hf.sub hg)
      (fun x _ => by rw [mo_sub a b c hf hg, congrFun hfq x, congrFun hgq x, sub_self])
      (z := 0) (mem_univ _) (by change f 0 - g 0 = 0; rw [hg₀]; dsimp [B]; ring) (by
        have hd : HasDerivAt (fun x => f x - g x) (deriv f 0 - deriv g 0) 0 :=
          (hf.differentiable (by norm_num) 0).hasDerivAt.sub
            (hg.differentiable (by norm_num) 0).hasDerivAt
        rw [hd.deriv, hg₁]
        dsimp [A, B]
        field_simp
        ring)
    exact funext fun x => sub_eq_zero.mp (he x (mem_univ _))
  · rintro ⟨A, B, rfl⟩
    exact ⟨(mo_quad ha hc hq A B).1, (mo_quad ha hc hq A B).2.1⟩

private theorem mo_kernel (a b c : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (A B x : ℝ) :
    let r := rootPlus a b c
    let s := rootMinus a b c
    continuation a b c q A B x =
      A * Real.exp (r * x) + B * Real.exp (s * x) -
        (∫ t in (0 : ℝ)..x, q (x - t) * (Real.exp (r * t) - Real.exp (s * t))) /
          (a * (r - s)) := by
  have hk (k : ℝ) :
      (∫ t in (0 : ℝ)..x, q (x - t) * Real.exp (k * t)) =
        Real.exp (k * x) * ∫ t in (0 : ℝ)..x, Real.exp (-k * t) * q t := by
    calc
      _ = ∫ t in (0 : ℝ)..x, q t * Real.exp (k * (x - t)) := by
        simpa using
          (intervalIntegral.integral_comp_sub_left (f := fun t => q t *
            Real.exp (k * (x - t))) (a := 0) (b := x) x)
      _ = ∫ t in (0 : ℝ)..x, Real.exp (k * x) * (Real.exp (-k * t) * q t) := by
        congr 1
        funext t
        rw [show k * (x - t) = k * x + -k * t by ring, Real.exp_add]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hi (k : ℝ) : IntervalIntegrable (fun t => q (x - t) * Real.exp (k * t))
      volume 0 x := by
    apply Continuous.intervalIntegrable
    fun_prop
  dsimp [continuation]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (hi _) (hi _), hk, hk]

private theorem mo_barrier (p : Parameters) (D x : ℝ) :
    linOp (diffusion p) (drift p) (discount p) (fun t => Real.exp t * D) x =
      (discount p - p.mu) * (Real.exp x * D) := by
  have hd : deriv (fun t => Real.exp t * D) = fun t => Real.exp t * D :=
    funext fun t => ((Real.hasDerivAt_exp t).mul_const D).deriv
  simp only [linOp, hd, drift]
  ring

private theorem mo_local_op (a b c : ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) : linOp a b c f x = linOp a b c g x := by
  simp only [linOp, h.eq_of_nhds, h.deriv_eq, h.deriv.deriv_eq]

private theorem mo_closed_region {R e : ℝ → ℝ}
    (hR : Continuous R) (he : Continuous e) (h : ∀ x, 0 < R x → R x = e x) :
    AllowedRegion {x | 0 < R x} e := by
  refine ⟨fun x hx => h x hx ▸ hx, isOpen_lt continuous_const hR, ?_⟩
  have hs : {x | 0 < R x} ∪ {x | e x ≤ 0} =
      {x | R x = e x} ∪ {x | e x ≤ 0} := by
    ext x
    change ((0 < R x) ∨ e x ≤ 0) ↔ (R x = e x ∨ e x ≤ 0)
    by_cases hx : e x ≤ 0
    · simp [hx]
    · simpa only [hx, or_false] using
        (show (0 < R x) ↔ R x = e x from ⟨h x, fun hh => hh ▸ lt_of_not_ge hx⟩)
  rw [hs]
  exact (isClosed_eq hR he).union (isClosed_le he continuous_const)

private theorem mo_restrict_cont {S : Set ℝ} {e : ℝ → ℝ}
    (he : Continuous e) (hS : AllowedRegion S e) : Continuous (restricted S e) := by
  classical
  unfold restricted
  apply Continuous.if _ he continuous_const
  intro x hx
  change x ∈ frontier S at hx
  rw [frontier, hS.2.1.interior_eq] at hx
  have h₁ : x ∈ S ∪ {t | e t ≤ 0} :=
    closure_minimal subset_union_left hS.2.2 hx.1
  have h₂ : x ∈ {t | 0 ≤ e t} :=
    closure_minimal (fun t ht => (hS.1 t ht).le) (isClosed_le continuous_const he) hx.1
  exact le_antisymm (h₁.resolve_left hx.2) h₂

private theorem mo_restrict_nonneg {S : Set ℝ} {e : ℝ → ℝ}
    (hS : AllowedRegion S e) (x : ℝ) : 0 ≤ restricted S e x := by
  classical
  by_cases hx : x ∈ S
  · simpa [restricted, hx] using (hS.1 x hx).le
  · simp [restricted, hx]

private theorem mo_forcing_cont (p : Parameters) {g e : ℝ → ℝ} {S : Set ℝ}
    (hg : Continuous g) (he : Continuous e) (hS : AllowedRegion S e) :
    Continuous (forcing p g S e) :=
  (continuous_const.mul hg).add (mo_restrict_cont he hS)

private theorem mo_excess_cont (p : Parameters) {g₁ g₂ : ℝ → ℝ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    Continuous (upperExcess p g₁ g₂) ∧ Continuous (lowerExcess p g₁ g₂) := by
  unfold upperExcess lowerExcess upper lower
  constructor <;> fun_prop

private theorem mo_classify (p : Parameters) (g₁ g₂ : ℝ → ℝ)
    (hp : Admissible p) (hg : Data g₁ g₂) (f₁ f₂ : ℝ → ℝ) :
    Solution p g₁ g₂ f₁ f₂ ↔
      ∃ U L A B C E, Certificate p g₁ g₂ U L A B ∧
        f₁ = firstCandidate p g₁ g₂ U C E ∧
        f₂ = fun x => f₁ x + gapCandidate p g₁ g₂ U L A B x := by
  classical
  have ha : 0 < diffusion p := by
    have := hp.1
    unfold diffusion
    positivity
  have hc : 0 < discount p :=
    hp.2.1.trans (hp.2.2.1.trans hp.2.2.2.1)
  have hbounds (x : ℝ) : lower p x < upper p x :=
    mul_lt_mul_of_pos_left hp.2.2.2.2.2 (Real.exp_pos x)
  obtain ⟨heU, heL⟩ := mo_excess_cont p hg.1.continuous hg.2.1.continuous
  let op := linOp (diffusion p) (drift p) (discount p)
  let eU := upperExcess p g₁ g₂
  let eL := lowerExcess p g₁ g₂
  constructor
  · rintro ⟨hf₁, hf₂, hmin⟩
    let w : ℝ → ℝ := fun x => f₂ x - f₁ x
    let R₁ := S_mo_70379.residual p g₁ f₁
    let R₂ := S_mo_70379.residual p g₂ f₂
    let U : Set ℝ := {x | 0 < R₁ x}
    let L : Set ℝ := {x | 0 < R₂ x}
    have hR₁ : Continuous R₁ := (mo_cont_op _ _ _ hf₁).sub
      (continuous_const.mul hg.1.continuous)
    have hR₂ : Continuous R₂ := (mo_cont_op _ _ _ hf₂).sub
      (continuous_const.mul hg.2.1.continuous)
    have hn₁ (x : ℝ) : 0 ≤ R₁ x := (hmin x).1.symm.trans_le (min_le_left _ _)
    have hn₂ (x : ℝ) : 0 ≤ R₂ x := (hmin x).2.symm.trans_le (min_le_left _ _)
    have hw₁ (x : ℝ) : w x ≤ upper p x := by
      have hh := (hmin x).1.symm.trans_le (min_le_right _ _)
      dsimp [w, upper]
      linarith
    have hw₂ (x : ℝ) : lower p x ≤ w x := by
      have hh := (hmin x).2.symm.trans_le (min_le_right _ _)
      dsimp [w, lower]
      linarith
    have hU (x : ℝ) (hx : x ∈ U) : w x = upper p x := by
      change 0 < R₁ x at hx
      apply le_antisymm (hw₁ x)
      by_contra! h
      have hh : 0 < min (R₁ x) (f₁ x - f₂ x + Real.exp x * p.D1) :=
        lt_min hx (by dsimp [w, upper] at h; linarith)
      exact hh.ne' (hmin x).1
    have hL (x : ℝ) (hx : x ∈ L) : w x = lower p x := by
      change 0 < R₂ x at hx
      apply le_antisymm _ (hw₂ x)
      by_contra! h
      have hh : 0 < min (R₂ x) (f₂ x - f₁ x - Real.exp x * p.D2) :=
        lt_min hx (by dsimp [w, lower] at h; linarith)
      exact hh.ne' (hmin x).2
    have hop (x : ℝ) : op w x =
        R₂ x - R₁ x + p.lambda * (g₂ x - g₁ x) := by
      change linOp (diffusion p) (drift p) (discount p) (fun t => f₂ t - f₁ t) x = _
      rw [mo_sub _ _ _ hf₂ hf₁]
      dsimp [R₁, R₂, S_mo_70379.residual, op]
      ring
    have hRU (x : ℝ) (hx : x ∈ U) : R₁ x = eU x := by
      have hn : U ∈ 𝓝 x := (isOpen_lt continuous_const hR₁).mem_nhds hx
      have heq : w =ᶠ[𝓝 x] upper p := mem_of_superset hn fun y hy => hU y hy
      have hh : R₂ x = 0 := by
        by_contra hh
        have hxL : x ∈ L := lt_of_le_of_ne (hn₂ x) (Ne.symm hh)
        exact (hbounds x).ne ((hL x hxL).symm.trans (hU x hx))
      have hop' := hop x
      dsimp only [op] at hop'
      rw [hh, mo_local_op _ _ _ heq] at hop'
      change linOp (diffusion p) (drift p) (discount p)
        (fun t => Real.exp t * p.D1) x = _ at hop'
      rw [mo_barrier] at hop'
      dsimp [eU, upperExcess, upper]
      linarith
    have hRL (x : ℝ) (hx : x ∈ L) : R₂ x = eL x := by
      have hn : L ∈ 𝓝 x := (isOpen_lt continuous_const hR₂).mem_nhds hx
      have heq : w =ᶠ[𝓝 x] lower p := mem_of_superset hn fun y hy => hL y hy
      have hh : R₁ x = 0 := by
        by_contra hh
        have hxU : x ∈ U := lt_of_le_of_ne (hn₁ x) (Ne.symm hh)
        exact (hbounds x).ne ((hL x hx).symm.trans (hU x hxU))
      have hop' := hop x
      dsimp only [op] at hop'
      rw [hh, mo_local_op _ _ _ heq] at hop'
      change linOp (diffusion p) (drift p) (discount p)
        (fun t => Real.exp t * p.D2) x = _ at hop'
      rw [mo_barrier] at hop'
      dsimp [eL, lowerExcess, lower]
      linarith
    have hAU := mo_closed_region hR₁ heU hRU
    have hAL := mo_closed_region hR₂ heL hRL
    have hF {R e : ℝ → ℝ} {S : Set ℝ} (hS : S = {x | 0 < R x})
        (hn : ∀ x, 0 ≤ R x) (hE : ∀ x ∈ S, R x = e x) (x : ℝ) :
        R x = restricted S e x := by
      by_cases hx : x ∈ S
      · simpa [restricted, hx] using hE x hx
      · have hh : ¬ 0 < R x := by rwa [hS] at hx
        rw [restricted, if_neg hx]
        exact le_antisymm (le_of_not_gt hh) (hn x)
    have hF₁ := mo_forcing_cont p hg.1.continuous heU hAU
    have hF₂ := mo_forcing_cont p hg.2.1.continuous heL hAL
    have hfq : op f₁ = forcing p g₁ U eU := by
      funext x
      have hh := hF rfl hn₁ hRU x
      unfold forcing
      change op f₁ x - p.lambda * g₁ x = restricted U eU x at hh
      linarith
    have hwq : op w = fun x => forcing p g₂ L eL x - forcing p g₁ U eU x := by
      funext x
      rw [hop, hF rfl hn₁ hRU x, hF rfl hn₂ hRL x]
      unfold forcing
      ring
    obtain ⟨C, E, hce⟩ := (mo_linear ha hc hF₁ f₁).mp ⟨hf₁, hfq⟩
    obtain ⟨A, B, hab⟩ := (mo_linear ha hc (hF₂.sub hF₁) w).mp ⟨hf₂.sub hf₁, hwq⟩
    change w = gapCandidate p g₁ g₂ U L A B at hab
    refine ⟨U, L, A, B, C, E, ⟨hAU, hAL, ?_⟩, hce, ?_⟩
    · intro x
      rw [← hab]
      exact ⟨hw₂ x, hw₁ x, hU x, hL x⟩
    · rw [← hab]
      funext x
      dsimp [w]
      ring
  · rintro ⟨U, L, A, B, C, E, ⟨hU, hL, hw⟩, h₁, h₂⟩
    let w := gapCandidate p g₁ g₂ U L A B
    have hF₁ := mo_forcing_cont p hg.1.continuous heU hU
    have hF₂ := mo_forcing_cont p hg.2.1.continuous heL hL
    have ⟨hf₁, hfq⟩ := (mo_linear ha hc hF₁ f₁).mpr ⟨C, E, h₁⟩
    have ⟨hwd, hwq⟩ := (mo_linear ha hc (hF₂.sub hF₁) w).mpr ⟨A, B, rfl⟩
    change op f₁ = forcing p g₁ U eU at hfq
    change op w = (fun x => forcing p g₂ L eL x - forcing p g₁ U eU x) at hwq
    have hf₂ : ContDiff ℝ 2 f₂ := h₂ ▸ hf₁.add hwd
    have hdiff : (fun t => f₂ t - f₁ t) = w := by
      rw [h₂]
      funext x
      change f₁ x + w x - f₁ x = w x
      ring
    have hfq₂ : op f₂ = forcing p g₂ L eL := by
      funext x
      have hh := mo_sub (diffusion p) (drift p) (discount p) hf₂ hf₁ x
      rw [hdiff] at hh
      change op w x = op f₂ x - op f₁ x at hh
      rw [congrFun hwq x, congrFun hfq x] at hh
      linarith
    have hR₁ (x : ℝ) : S_mo_70379.residual p g₁ f₁ x = restricted U eU x := by
      change op f₁ x - p.lambda * g₁ x = _
      rw [congrFun hfq x]
      unfold forcing
      ring
    have hR₂ (x : ℝ) : S_mo_70379.residual p g₂ f₂ x = restricted L eL x := by
      change op f₂ x - p.lambda * g₂ x = _
      rw [congrFun hfq₂ x]
      unfold forcing
      ring
    refine ⟨hf₁, hf₂, fun x => ?_⟩
    obtain ⟨hlo, hup, hxU, hxL⟩ := hw x
    have hx : f₂ x - f₁ x = w x := congrFun hdiff x
    change lower p x ≤ w x at hlo
    change w x ≤ upper p x at hup
    have hs₁ : 0 ≤ f₁ x - f₂ x + Real.exp x * p.D1 := by
      unfold upper at hup
      linarith
    have hs₂ : 0 ≤ f₂ x - f₁ x - Real.exp x * p.D2 := by
      unfold lower at hlo
      linarith
    rw [hR₁, hR₂]
    constructor
    · by_cases hm : x ∈ U
      · have he := hxU hm
        change w x = Real.exp x * p.D1 at he
        rw [show f₁ x - f₂ x + Real.exp x * p.D1 = 0 by linarith,
          min_eq_right (mo_restrict_nonneg hU x)]
      · rw [restricted, if_neg hm, min_eq_left hs₁]
    · by_cases hm : x ∈ L
      · have he := hxL hm
        change w x = Real.exp x * p.D2 at he
        rw [show f₂ x - f₁ x - Real.exp x * p.D2 = 0 by linarith,
          min_eq_right (mo_restrict_nonneg hL x)]
      · rw [restricted, if_neg hm, min_eq_left hs₂]

private theorem mo_existence (p : Parameters) (g₁ g₂ : ℝ → ℝ)
    (hp : Admissible p) (hg : Data g₁ g₂) :
    (∃ f₁ f₂, Solution p g₁ g₂ f₁ f₂) ↔ ∃ U L A B, Certificate p g₁ g₂ U L A B := by
  constructor
  · rintro ⟨f₁, f₂, hf⟩
    obtain ⟨U, L, A, B, _, _, h, _, _⟩ := (mo_classify p g₁ g₂ hp hg f₁ f₂).mp hf
    exact ⟨U, L, A, B, h⟩
  · rintro ⟨U, L, A, B, h⟩
    let f₁ := firstCandidate p g₁ g₂ U 0 0
    let f₂ := fun x => f₁ x + gapCandidate p g₁ g₂ U L A B x
    exact ⟨f₁, f₂, (mo_classify p g₁ g₂ hp hg f₁ f₂).mpr ⟨U, L, A, B, 0, 0, h, rfl, rfl⟩⟩

private theorem mo_ex_params :
    diffusion exampleParameters = 1 ∧ drift exampleParameters = 1 ∧
      discount exampleParameters = 3 := by
  norm_num [diffusion, drift, discount, exampleParameters, Real.sq_sqrt]

private theorem mo_ex_admissible : Admissible exampleParameters := by
  norm_num [Admissible, exampleParameters, Real.sqrt_pos]

private theorem mo_ex_data : Data (fun _ => 3 / 2) (fun x => 2 * Real.exp x) := by
  refine ⟨contDiff_const, by fun_prop, 3 / 2, 2, by norm_num, by norm_num, fun x => ?_⟩
  have := Real.exp_pos x
  constructor <;> constructor <;> linarith

private theorem mo_ex_left {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hb : ∀ t, Real.exp t ≤ w t ∧ w t ≤ 2 * Real.exp t)
    (ho : ∀ t ≤ -3, linOp 1 1 3 w t = 4 * Real.exp t - 3) : False := by
  have he3 : Real.exp (-3) < 1 / 4 := by
    have hh := Real.add_one_lt_exp (x := 3) (by norm_num)
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have he (t : ℝ) (ht : t ≤ -3) : Real.exp t < 1 / 4 :=
    (Real.exp_le_exp.mpr ht).trans_lt he3
  have hbw (t : ℝ) (ht : t ≤ -3) : 0 ≤ w t ∧ w t ≤ 1 / 2 := by
    have h := hb t
    have hp := Real.exp_pos t
    have hh := he t ht
    constructor <;> linarith
  have hwd := hw.differentiable (by norm_num)
  have hsec {a b : ℝ} (hab : a < b) :
      ∃ c ∈ Ioo a b, deriv w c = (w b - w a) / (b - a) :=
    exists_deriv_eq_slope w hab hw.continuous.continuousOn hwd.differentiableOn
  obtain ⟨x, ⟨hx₁, hx₂⟩, hdx⟩ := hsec (show (-6 : ℝ) < -5 by norm_num)
  obtain ⟨y, ⟨hy₁, hy₂⟩, hdy⟩ := hsec (show (-4 : ℝ) < -3 by norm_num)
  change (-6 : ℝ) < x at hx₁
  change x < -5 at hx₂
  change (-4 : ℝ) < y at hy₁
  change y < -3 at hy₂
  let F : ℝ → ℝ := fun t => deriv w t + w t
  have hF (t : ℝ) : HasDerivAt F (deriv (deriv w) t + deriv w t) t :=
    (hw.differentiable_deriv_two t).hasDerivAt.add (hwd t).hasDerivAt
  have hFd : Differentiable ℝ F := fun t => (hF t).differentiableAt
  obtain ⟨z, ⟨hz₁, hz₂⟩, hdz⟩ := exists_deriv_eq_slope F
    (show x < y by linarith) hFd.continuous.continuousOn hFd.differentiableOn
  have hz : z ≤ -3 := by
    change z < y at hz₂
    linarith
  have hFx : -1 / 2 ≤ F x := by
    dsimp [F]
    rw [hdx]
    norm_num
    linarith [hbw (-5) (by norm_num), hbw (-6) (by norm_num), hbw x (by linarith)]
  have hFy : F y ≤ 1 := by
    dsimp [F]
    rw [hdy]
    norm_num
    linarith [hbw (-3) (by norm_num), hbw (-4) (by norm_num), hbw y (by linarith)]
  have hFz : 2 < deriv F z := by
    rw [(hF z).deriv]
    have hh := ho z hz
    unfold linOp at hh
    linarith [he z hz, (hbw z hz).1]
  rw [hdz, lt_div_iff₀ (show 0 < y - x by linarith)] at hFz
  linarith

private theorem mo_ex_certificate :
    ¬ ∃ U L A B, Certificate exampleParameters (fun _ => 3 / 2)
      (fun x => 2 * Real.exp x) U L A B := by
  classical
  rintro ⟨U, L, A, B, hU, hL, hcert⟩
  let p := exampleParameters
  let g₁ : ℝ → ℝ := fun _ => 3 / 2
  let g₂ : ℝ → ℝ := fun x => 2 * Real.exp x
  let eU := upperExcess p g₁ g₂
  let eL := lowerExcess p g₁ g₂
  let w := gapCandidate p g₁ g₂ U L A B
  obtain ⟨ha, hb, hc⟩ := mo_ex_params
  change diffusion p = 1 at ha
  change drift p = 1 at hb
  change discount p = 3 at hc
  have eUeq (x : ℝ) : eU x = 2 * Real.exp x - 3 := by
    norm_num [eU, upperExcess, upper, discount, g₁, g₂, p, exampleParameters]
    ring
  have eLeq (x : ℝ) : eL x = 3 - 3 * Real.exp x := by
    norm_num [eL, lowerExcess, lower, discount, g₁, g₂, p, exampleParameters]
    ring
  change AllowedRegion U eU at hU
  change AllowedRegion L eL at hL
  have hUb (x : ℝ) (hx : x ∈ U) : 3 / 2 < Real.exp x := by
    have h := hU.1 x hx
    rw [eUeq] at h
    linarith
  have hLb (x : ℝ) (hx : x ∈ L) : x < 0 := by
    have h := hL.1 x hx
    rw [eLeq] at h
    exact Real.exp_lt_one_iff.mp (by linarith)
  have hwB (x : ℝ) : Real.exp x ≤ w x ∧ w x ≤ 2 * Real.exp x := by
    simpa [w, p, lower, upper, exampleParameters, mul_comm] using
      (And.intro (hcert x).1 (hcert x).2.1)
  have hwL (x : ℝ) (hx : x ∈ L) : w x = Real.exp x := by
    simpa [w, p, lower, exampleParameters] using (hcert x).2.2.2 hx
  obtain ⟨hEgU, hEgL⟩ := mo_excess_cont p mo_ex_data.1.continuous
    mo_ex_data.2.1.continuous
  have hF₁ := mo_forcing_cont p mo_ex_data.1.continuous hEgU hU
  have hF₂ := mo_forcing_cont p mo_ex_data.2.1.continuous hEgL hL
  have hwode := (mo_quad (b := drift p) (show 0 < diffusion p by rw [ha]; norm_num)
    (show 0 < discount p by rw [hc]; norm_num) (hF₂.sub hF₁) A B)
  change ContDiff ℝ 2 w ∧ linOp (diffusion p) (drift p) (discount p) w =
      (fun x => forcing p g₂ L eL x - forcing p g₁ U eU x) ∧ _ at hwode
  obtain ⟨hw, hwode, _, _⟩ := hwode
  rw [ha, hb, hc] at hwode
  have hplain (x : ℝ) (hxU : x ∉ U) (hxL : x ∉ L) :
      linOp 1 1 3 w x = 4 * Real.exp x - 3 := by
    rw [congrFun hwode x]
    simp [forcing, restricted, hxU, hxL, p, exampleParameters, g₁, g₂]
    ring
  have hne : L.Nonempty := by
    by_contra hn
    apply mo_ex_left hw hwB
    intro x hx
    refine hplain x (fun hm => ?_) (fun hm => hn ⟨x, hm⟩)
    have h := hUb x hm
    have hh := Real.exp_lt_one_iff.mpr (show x < 0 by linarith)
    linarith
  have hleft : Iio (0 : ℝ) ⊆ L := by
    refine isPreconnected_Iio.subset_of_closure_inter_subset hL.2.1 ?_ ?_
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, hLb x hx, hx⟩
    · intro x hx
      have hh := closure_minimal subset_union_left hL.2.2 hx.1
      refine hh.resolve_right ?_
      change ¬ eL x ≤ 0
      rw [eLeq]
      have h := Real.exp_lt_one_iff.mpr hx.2
      linarith
  let h : ℝ → ℝ := fun x => w x - Real.exp x
  have hC : ContDiff ℝ 2 h := hw.sub Real.contDiff_exp
  have hleft₀ (x : ℝ) (hx : x < 0) : h x = 0 := sub_eq_zero.mpr (hwL x (hleft hx))
  have hleft₁ (x : ℝ) (hx : x < 0) : deriv h x = 0 := by
    have heq : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      mem_of_superset (isOpen_Iio.mem_nhds (show x ∈ Iio (0 : ℝ) from hx))
        (fun y hy => hleft₀ y hy)
    simpa using heq.deriv_eq
  have h0 {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ x < 0, f x = 0) : f 0 = 0 := by
    have hh : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by simp [closure_Iio]
    exact closure_minimal (fun x hx => hf₀ x hx) (isClosed_eq hf continuous_const) hh
  have hh₀ := h0 hC.continuous hleft₀
  have hh₁ := h0 (hC.continuous_deriv (by norm_num)) hleft₁
  let q : ℝ → ℝ := fun x => max 0 (3 * Real.exp x - 3)
  have hq : Continuous q := by dsimp [q]; fun_prop
  let δ : ℝ := Real.log (3 / 2)
  have hδ : 0 < δ := Real.log_pos (by norm_num)
  have hO (x : ℝ) (hx : x ∈ Iio δ) : linOp 1 1 3 h x = q x := by
    by_cases hn : x < 0
    · have heq : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        mem_of_superset (isOpen_Iio.mem_nhds (show x ∈ Iio (0 : ℝ) from hn))
          (fun y hy => hleft₀ y hy)
      rw [mo_local_op _ _ _ heq]
      have he := Real.exp_lt_one_iff.mpr hn
      simp [linOp, q, max_eq_left (show 3 * Real.exp x - 3 ≤ 0 by linarith)]
    · have hxU : x ∉ U := by
        intro hm
        have hh := Real.exp_lt_exp.mpr hx
        have he : Real.exp δ = 3 / 2 := Real.exp_log (by norm_num)
        rw [he] at hh
        linarith [hUb x hm]
      have hxL : x ∉ L := fun hm => hn (hLb x hm)
      change linOp 1 1 3 (fun t => w t - Real.exp t) x = _
      rw [mo_sub _ _ _ hw Real.contDiff_exp, hplain x hxU hxL]
      have he : linOp 1 1 3 Real.exp x = Real.exp x := by
        simp [linOp, Real.deriv_exp]
        ring
      rw [he]
      have hh : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr (le_of_not_gt hn)
      dsimp [q]
      rw [max_eq_right (by linarith)]
      ring
  let G := continuation 1 1 3 q 0 0
  obtain ⟨hG, hGq, hG₀, hG₁⟩ := mo_quad (a := 1) (b := 1) (c := 3)
    (by norm_num) (by norm_num) hq 0 0
  change ContDiff ℝ 2 G at hG
  change linOp 1 1 3 G = q at hGq
  have hdiff₀ : h 0 - G 0 = 0 := by
    change G 0 = 0 + 0 at hG₀
    rw [hh₀, hG₀]
    ring
  have hdiff₁ : deriv (fun x => h x - G x) 0 = 0 := by
    have hd : HasDerivAt (fun x => h x - G x) (deriv h 0 - deriv G 0) 0 :=
      (hC.differentiable (by norm_num) 0).hasDerivAt.sub
        (hG.differentiable (by norm_num) 0).hasDerivAt
    change deriv G 0 = _ at hG₁
    rw [hd.deriv, hh₁, hG₁]
    ring
  have hsame := mo_unique (a := 1) (b := 1) (c := 3) (by norm_num) (by norm_num)
    (S := Iio δ) isOpen_Iio isPreconnected_Iio (hC.sub hG)
    (fun x hx => by rw [mo_sub _ _ _ hC hG, hO x hx, congrFun hGq x, sub_self])
    (show 0 ∈ Iio δ from hδ) hdiff₀ hdiff₁
  let x := δ / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hxδ : x ∈ Iio δ := by change δ / 2 < δ; linarith
  have heq : h x = G x := sub_eq_zero.mp (hsame x hxδ)
  let r := rootPlus 1 1 3
  let s := rootMinus 1 1 3
  have hrs : s < r := (mo_roots 1 1 3 (by norm_num) (by norm_num)).1
  let K : ℝ → ℝ := fun t => q (x - t) * (Real.exp (r * t) - Real.exp (s * t))
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hKpos : 0 < ∫ t in (0 : ℝ)..x, K t := by
    refine intervalIntegral.integral_pos hx hK.continuousOn (fun t ht => ?_) ?_
    · have ht₀ : 0 < t := ht.1
      exact mul_nonneg (le_max_left _ _)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrs.le ht₀.le)))
    · refine ⟨x / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have he := Real.one_lt_exp_iff.mpr (show 0 < x - x / 2 by linarith)
      have hqpos : 0 < q (x - x / 2) :=
        lt_of_lt_of_le (show 0 < 3 * Real.exp (x - x / 2) - 3 by linarith)
          (le_max_right _ _)
      exact mul_pos hqpos (sub_pos.mpr (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_right hrs (by linarith))))
  have hformula := mo_kernel 1 1 3 hq 0 0 x
  change G x = 0 * Real.exp (r * x) + 0 * Real.exp (s * x) -
    (∫ t in (0 : ℝ)..x, K t) / (1 * (r - s)) at hformula
  have hneg : G x < 0 := by
    rw [hformula]
    simp only [zero_mul, add_zero, zero_sub, neg_lt_zero]
    exact div_pos hKpos (mul_pos (by norm_num) (sub_pos.mpr hrs))
  have hnon : 0 ≤ h x := sub_nonneg.mpr (hwB x).1
  linarith

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_70379.main := by
  refine ⟨?_, ?_, mo_ex_admissible, mo_ex_data, ?_⟩
  · intro a b c ha hc
    obtain ⟨h₁, h₂, h₃⟩ := mo_roots a b c ha hc
    refine ⟨h₁, h₂, h₃, fun q hq => ⟨mo_kernel a b c hq, mo_linear ha hc hq⟩⟩
  · exact fun p g₁ g₂ hp hg =>
      ⟨mo_existence p g₁ g₂ hp hg, mo_classify p g₁ g₂ hp hg⟩
  · exact fun h => mo_ex_certificate
      ((mo_existence _ _ _ mo_ex_admissible mo_ex_data).mp h)

