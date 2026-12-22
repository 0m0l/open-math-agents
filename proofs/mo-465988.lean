import OMAStatements.S_mo_465988

section

open Set MeasureTheory OMA.S_mo_465988

namespace SlowFast

theorem periodPos : 0 < period := mul_pos (by norm_num) Real.pi_pos

theorem continuousSlow (σ ε : ℝ) : Continuous (slow σ ε) := by
  exact continuous_const.add (continuous_const.mul (Real.continuous_arsinh.comp
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_id.div_const ε)).sub continuous_const))))

theorem layerD (ε t : ℝ) (he : 0 < ε) : HasDerivAt (layer ε) (fast 1 ε (layer ε t)/ε) t := by
  let u := ε^3*(Real.exp (t/ε)-1)
  have H := (((((hasDerivAt_id t).div_const ε).exp).sub_const 1).const_mul (ε^3)).arsinh
  apply H.congr_deriv
  simp only [id_eq,smul_eq_mul,layer,fast,one_mul,Real.tanh_eq_sinh_div_cosh,
    Real.sinh_arsinh,Real.cosh_arsinh]
  have hs : 0 < Real.sqrt (1+u^2) := Real.sqrt_pos.mpr (by positivity)
  change (Real.sqrt (1+u^2))⁻¹*(ε^3*(Real.exp (t/ε)*(1/ε))) =
    (u/Real.sqrt (1+u^2)+ε^3/Real.sqrt (1+u^2))/ε
  field_simp [hs.ne',he.ne']
  dsimp [u]
  ring

theorem signD (ε t σ : ℝ) (he : 0 < ε) (hs : σ=1 ∨ σ = -1) :
    HasDerivAt (fun s ↦ σ*layer ε s) (fast σ ε (σ*layer ε t)/ε) t ∧
    HasDerivAt (slow σ ε) (ε*fast σ ε (σ*layer ε t)) t := by
  have hd := layerD ε t he
  have key : fast σ ε (σ*layer ε t)=σ*fast 1 ε (layer ε t) := by
    rcases hs with rfl|rfl <;> simp [fast,Real.tanh_neg,Real.cosh_neg] <;> ring
  rw [key]
  constructor
  · exact (hd.const_mul σ).congr_deriv (by ring)
  · apply ((hd.const_mul (σ*ε^2)).const_add 1).congr_deriv
    field_simp

theorem avgLower {ε : ℝ} (he : 0 < ε) (hes : ε ≤ 1/1000) (t : ℝ) (ht : 1 ≤ t) :
    ε*t ≤ avg (slow 1 ε) t-avg (slow (-1) ε) t := by
  have point (y : ℝ) (hy : 1 ≤ y) : y/(2*ε) ≤ layer ε y := by
    let b := 1/ε
    let s := y/(2*ε)
    have hb : (1000:ℝ) ≤ b := (le_div_iff₀ he).mpr (by linarith)
    have hb0 : 0 ≤ b := by linarith
    have hs : b/2 ≤ s := by dsimp [s,b]; rw [div_div]; field_simp; linarith
    have hpow := Real.pow_div_factorial_le_exp (b/2) (show 0 ≤ b/2 by positivity) 4
    norm_num [Nat.factorial] at hpow
    have big : 2*b^3 ≤ Real.exp s := by
      have hh := Real.exp_le_exp.mpr hs
      nlinarith only [hpow,hh,mul_nonneg (show 0 ≤ b-768 by linarith) (pow_nonneg hb0 3)]
    have eb : ε^3*b^3=1 := by dsimp [b]; field_simp
    have e3 : ε^3 ≤ 1 := by exact pow_le_one₀ he.le (by linarith)
    have hA : 2 ≤ ε^3*Real.exp s := by
      have := mul_le_mul_of_nonneg_left big (pow_nonneg he.le 3)
      linarith only [this,eb]
    have hs0 : 0 ≤ s := by linarith
    have hE := Real.one_le_exp hs0
    have hsum : y/ε=s+s := by dsimp [s]; ring
    have hL : Real.exp s ≤ ε^3*(Real.exp (y/ε)-1) := by
      rw [hsum,Real.exp_add]
      nlinarith only [mul_le_mul_of_nonneg_right hA (Real.exp_pos s).le,e3,hE]
    apply Real.sinh_le_sinh.mp
    rw [layer,Real.sinh_arsinh]
    apply le_trans _ hL
    change Real.sinh s ≤ Real.exp s
    linarith [Real.cosh_add_sinh s,Real.cosh_pos s]
  have hI : t ≤ t+period := by linarith [periodPos]
  have cmp (z : ℝ) (hz : z ∈ Icc t (t+period)) : ε*t ≤ slow 1 ε z-slow (-1) ε z := by
    have hh := (div_le_iff₀ (show 0 < 2*ε by positivity)).mp (point z (ht.trans hz.1))
    dsimp [slow]
    nlinarith only [mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_left hz.1 he.le]
  have c := continuousSlow 1 ε
  have d := continuousSlow (-1) ε
  have H := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _ : ℝ ↦ ε*t) (g:=fun v ↦ slow 1 ε v-slow (-1) ε v) hI
    intervalIntegrable_const ((c.sub d).intervalIntegrable _ _) cmp
  rw [intervalIntegral.integral_const,intervalIntegral.integral_sub (c.intervalIntegrable _ _)
    (d.intervalIntegrable _ _)] at H
  dsimp [avg]
  rw [← sub_div,le_div_iff₀ periodPos]
  simpa [smul_eq_mul,mul_comm] using H

theorem counter (ε : ℝ) (he : 0 < ε) (hes : ε ≤ 1/1000) :
    (∀ y : ℝ, (Real.tanh y=0 ↔ y=0)) ∧
    (∀ σ : ℝ, (σ=1 ∨ σ = -1) →
      (∀ y, |fast σ ε y-Real.tanh y| ≤ ε^3 ∧ |ε*fast σ ε y-ε*Real.tanh y| ≤ ε^4) ∧
      slow σ ε 0=1 ∧ σ*layer ε 0=0 ∧
      ∀ t, HasDerivAt (fun s ↦ σ*layer ε s) (fast σ ε (σ*layer ε t)/ε) t ∧
        HasDerivAt (slow σ ε) (ε*fast σ ε (σ*layer ε t)) t) ∧
    (∀ t : ℝ, 1 ≤ t → ε*t ≤ avg (slow 1 ε) t-avg (slow (-1) ε) t) ∧
    1 ≤ avg (slow 1 ε) (1/ε)-avg (slow (-1) ε) (1/ε) := by
  refine ⟨?_,?_,avgLower he hes,?_⟩
  · intro y
    simp [Real.tanh_eq_sinh_div_cosh,(Real.cosh_pos y).ne']
  · intro σ h
    refine ⟨?_,by simp [slow,layer],by simp [layer],fun t ↦ signD _ _ _ he h⟩
    intro y
    have b : |fast σ ε y-Real.tanh y| ≤ ε^3 := by
      simp only [fast,add_sub_cancel_left,abs_div,abs_mul,abs_pow,abs_of_pos he,abs_of_pos (Real.cosh_pos y)]
      have hs : |σ|=1 := by rcases h with rfl|rfl <;> norm_num
      rw [hs,one_mul,div_le_iff₀ (Real.cosh_pos _)]
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh y) (pow_nonneg he.le 3)
    refine ⟨b,?_⟩
    rw [← mul_sub,abs_mul,abs_of_pos he]
    nlinarith [mul_le_mul_of_nonneg_left b he.le]
  · have hh := avgLower he hes (1/ε) ((le_div_iff₀ he).mpr (by linarith))
    simpa [he.ne'] using hh

end SlowFast
end

section

open Set MeasureTheory OMA.S_mo_465988

namespace SlowFast

theorem graphCoeff (ε f fy f₂ g gy g₁ y C H full : ℝ) (he : 0 ≤ ε) (hC : 0 ≤ C) (hgy : gy ≠ 0) :
    let h := -g₁/gy
    |h| ≤ H → y=ε*h →
    |g-(gy*y+ε*g₁)| ≤ C*(y^2+ε*|y|+ε^2) →
    |full-(ε*(f+fy*y)+ε^2*f₂)| ≤ C*(ε*y^2+ε^2*|y|+ε^3) →
    |g| ≤ C*(H^2+H+1)*ε^2 ∧ |full-drift ε f fy f₂ h| ≤ C*(H^2+H+1)*ε^3 := by
  dsimp only
  intro hh hy hg hf
  let h := -g₁/gy
  change |h| ≤ H at hh
  change y=ε*h at hy
  have bal : gy*y+ε*g₁=0 := by rw [hy]; dsimp [h]; field_simp; ring
  have align : ε*(f+fy*y)+ε^2*f₂=drift ε f fy f₂ h := by rw [hy]; unfold drift; ring
  rw [bal,sub_zero] at hg
  rw [align] at hf
  have sq : h^2 ≤ H^2 := sq_le_sq.mpr (hh.trans (le_abs_self H))
  have base : y^2+ε*|y|+ε^2 ≤ (H^2+H+1)*ε^2 := by
    rw [hy,abs_mul,abs_of_nonneg he]
    nlinarith [mul_le_mul_of_nonneg_left sq (sq_nonneg ε),mul_le_mul_of_nonneg_left hh (sq_nonneg ε)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left base hC]
  · nlinarith [mul_le_mul_of_nonneg_left base (mul_nonneg hC he)]

theorem primitiveFact (v : ℝ → ℝ) (hv : Continuous v) (hp : Function.Periodic v period) :
    Function.Periodic (primitive v) period ∧ ∀ t, HasDerivAt (primitive v) (v t-avg v 0) t := by
  let f (t : ℝ) := v t-avg v 0
  have cf : Continuous f := hv.sub continuous_const
  have per : Function.Periodic f period := fun x ↦ by simp [f,hp x]
  have ppos : 0 < period := mul_pos (by norm_num) Real.pi_pos
  have zero : ∫ s in (0:ℝ)..period, f s = 0 := by
    rw [show f = (fun s ↦ v s-avg v 0) from rfl,intervalIntegral.integral_sub
      (hv.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const]
    simp [avg,smul_eq_mul]
    field_simp [ppos.ne']
    ring
  constructor
  · intro t
    change (∫ s in (0:ℝ)..t+period, f s) = ∫ s in (0:ℝ)..t, f s
    rw [per.intervalIntegral_add_eq_add 0 t (fun a b ↦ cf.intervalIntegrable a b)]
    simp [zero]
  · intro t
    exact (cf.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem lifted (ε f fx g fbar gbar ux vx t : ℝ) (Z U V : ℝ → ℝ)
    (hZ : HasDerivAt Z (ε*fbar+ε^2*gbar) t)
    (hU : HasDerivAt U (f-fbar+ux*(ε*fbar+ε^2*gbar)) t)
    (hV : HasDerivAt V (g+fx*U t-ux*fbar-gbar+vx*(ε*fbar+ε^2*gbar)) t) :
    HasDerivAt (fun s ↦ Z s+ε*U s+ε^2*V s)
      (ε*f+ε^2*(g+fx*U t)+ε^3*(ux*gbar+vx*fbar+ε*vx*gbar)) t := by
  exact ((hZ.add (hU.const_mul ε)).add (hV.const_mul (ε^2))).congr_deriv (by ring)

end SlowFast
end

section

open Set OMA.S_mo_465988

namespace SlowFast

theorem compare (T L : ℝ) (f B : ℝ → ℝ)
    (df : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f t)
    (db : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ B t)
    (initial : |f 0| ≤ B 0)
    (slope : ∀ t ∈ Icc 0 T, ∀ σ : ℝ, (σ=1 ∨ σ = -1) → B t ≤ σ*f t →
      σ*deriv f t ≤ deriv B t+L*(σ*f t-B t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    |f t| ≤ B t := by
  have one (σ : ℝ) (hs : σ=1 ∨ σ = -1) : σ*f t ≤ B t := by
    by_contra! h
    let δ := (σ*f t-B t)/(2*Real.exp ((L+1)*t))
    have hd : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
    let W (s : ℝ) := B s+δ*Real.exp ((L+1)*s)
    let W' (s : ℝ) := deriv B s+δ*Real.exp ((L+1)*s)*(L+1)
    have dW (s) (ha : s ∈ Icc 0 T) : HasDerivAt W (W' s) s := by
      apply ((db s ha).hasDerivAt.add ((((hasDerivAt_id s).const_mul (L+1)).exp).const_mul δ)).congr_deriv
      dsimp [W']
      ring
    let H (s : ℝ) := σ*f s
    have dH (s) (ha : s ∈ Icc 0 T) : HasDerivAt H (σ*deriv f s) s := (df s ha).hasDerivAt.const_mul _
    have hi : H 0 ≤ W 0 := by
      have hh := abs_le.mp initial
      dsimp [H,W]
      rcases hs with rfl|rfl <;> simp <;> linarith
    have bound := image_le_of_deriv_right_lt_deriv_boundary' (f:=H) (B:=W)
      (fun a ha ↦ (dH a ha).continuousAt.continuousWithinAt)
      (fun a ha ↦ (dH a ⟨ha.1,ha.2.le⟩).hasDerivWithinAt) hi
      (fun a ha ↦ (dW a ha).continuousAt.continuousWithinAt)
      (fun a ha ↦ (dW a ⟨ha.1,ha.2.le⟩).hasDerivWithinAt)
      (fun a ha eq ↦ by
        change σ*f a=B a+δ*Real.exp ((L+1)*a) at eq
        have hδE := mul_pos hd (Real.exp_pos ((L+1)*a))
        have hh := slope a ⟨ha.1,ha.2.le⟩ σ hs (by linarith)
        rw [eq] at hh
        dsimp [W']
        nlinarith only [hh,hδE]) ht
    have equal : δ*(2*Real.exp ((L+1)*t))=σ*f t-B t := div_mul_cancel₀ _ (by positivity)
    dsimp only [W,H] at bound
    nlinarith only [bound,equal,h]
  rw [abs_le]
  have h1 := one 1 (Or.inl rfl)
  have h2 := one (-1) (Or.inr rfl)
  constructor <;> linarith

end SlowFast
end

section

open Set OMA.S_mo_465988

namespace SlowFast

noncomputable section

def damp (ε κ t : ℝ) := Real.exp (-κ*t/ε)
def fastBound (ε K κ t : ℝ) := ε*K*damp ε κ t+K*ε^2/κ
def transient (ε K κ : ℝ) := ε^3*K^2/κ
def forcing (ε K κ : ℝ) := ε^3*(2*K+K^2/κ)
def slowBound (ε K κ t : ℝ) := Real.exp (ε*K*t)*
  (transient ε K κ*(1-damp ε κ t)+forcing ε K κ*t)

theorem dampD (ε κ t : ℝ) : HasDerivAt (damp ε κ) ((-κ/ε)*damp ε κ t) t := by
  apply ((((hasDerivAt_id t).const_mul (-κ)).div_const ε).exp).congr_deriv
  dsimp [damp]
  ring

theorem fastBoundD {ε K κ : ℝ} (he : 0 < ε) (hk : 0 < κ) (t : ℝ) :
    HasDerivAt (fastBound ε K κ) ((-κ/ε)*fastBound ε K κ t+K*ε) t := by
  apply (((dampD ε κ t).const_mul (ε*K)).add_const (K*ε^2/κ)).congr_deriv
  dsimp [fastBound]
  field_simp [hk.ne',he.ne']
  ring

theorem fastEstimate {ε K κ T : ℝ} {x y X h : ℝ → ℝ} {F G : ℝ → ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    (he : 0 < ε) (hK : 0 < K) (hk : 0 < κ) (tr : Tracking ε K κ T x y X h F G A) :
    ∀ t ∈ Icc 0 T, |y t-ε*h t| ≤ fastBound ε K κ t := by
  let f (t : ℝ) := y t-ε*h t
  have df (t) (ht : t ∈ Icc 0 T) : DifferentiableAt ℝ f t := by
    obtain ⟨d,hd,_⟩ := tr.graph t ht
    exact ((tr.fastEq t ht).sub (hd.const_mul ε)).differentiableAt
  have init : |f 0| ≤ fastBound ε K κ 0 := by
    simp [f,tr.initial.2.1,fastBound,damp,abs_mul,abs_of_pos he]
    nlinarith [mul_le_mul_of_nonneg_left tr.initial.2.2.2 he.le,
      div_nonneg (mul_nonneg hK.le (sq_nonneg ε)) hk.le]
  intro t ht
  apply compare T (-κ/ε) f (fastBound ε K κ) df
    (fun s _ ↦ (fastBoundD he hk s).differentiableAt) init _ t ht
  intro s hs σ hσ hh
  obtain ⟨d,hd,res⟩ := tr.graph s hs
  have hdf : HasDerivAt f (G s (x s) (y s)/ε-ε*d) s := (tr.fastEq s hs).sub (hd.const_mul ε)
  rw [hdf.deriv,(fastBoundD he hk s).deriv]
  have Bpos : 0 ≤ fastBound ε K κ s := by unfold fastBound damp; positivity
  have hsgn := Bpos.trans hh
  dsimp [f] at hsgn ⊢
  let Gy := G s (x s) (y s)
  let Gh := G s (x s) (ε*h s)
  have rg : |Gh-ε^2*d| ≤ K*ε^2 := res
  have slope : σ*(Gy-Gh) ≤ -κ*(σ*(y s-ε*h s)) := by
    rcases hσ with rfl|rfl
    · simp only [one_mul] at hsgn ⊢
      exact tr.attracting s hs _ _ (by linarith)
    · have hSlope := tr.attracting s hs (y s) (ε*h s) (by linarith)
      change Gh-Gy ≤ -κ*(ε*h s-y s) at hSlope
      nlinarith only [hSlope]
  have rhs : σ*(Gh-ε^2*d) ≤ K*ε^2 := by
    have H := abs_le.mp rg
    rcases hσ with rfl|rfl <;> linarith
  change σ*(Gy/ε-ε*d) ≤ _
  field_simp [he.ne']
  nlinarith only [slope,rhs]

end
end SlowFast
end

section

open Set OMA.S_mo_465988

namespace SlowFast

theorem slowBoundD {ε K κ : ℝ} (he : 0 < ε) (hk : 0 < κ) (t : ℝ) :
    HasDerivAt (slowBound ε K κ)
      (ε*K*slowBound ε K κ t+Real.exp (ε*K*t)*(ε^2*K^2*damp ε κ t+forcing ε K κ)) t := by
  let ht := (hasDerivAt_id t)
  have d1 := ((ht.const_mul (ε*K)).exp)
  have d2 := (((hasDerivAt_const t (1:ℝ)).sub (dampD ε κ t)).const_mul (transient ε K κ)).add
    (ht.const_mul (forcing ε K κ))
  apply (d1.mul d2).congr_deriv
  dsimp [slowBound,transient]
  field_simp [hk.ne',he.ne']
  ring

theorem slowEstimate {ε K κ T : ℝ} {x y X h : ℝ → ℝ} {F G : ℝ → ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    (he : 0 < ε) (hK : 0 < K) (hk : 0 < κ) (tr : Tracking ε K κ T x y X h F G A) :
    ∀ t ∈ Icc 0 T, |x t-X t| ≤ slowBound ε K κ t := by
  let f (t : ℝ) := x t-X t
  have df (t) (ht : t ∈ Icc 0 T) : DifferentiableAt ℝ f t := by
    obtain ⟨d,hd,_⟩ := tr.approximate t ht
    exact ((tr.slowEq t ht).sub hd).differentiableAt
  have init : |f 0| ≤ slowBound ε K κ 0 := by simp [f,tr.initial.1,tr.initial.2.2.1,slowBound,damp]
  intro t ht
  apply compare T (ε*K) f (slowBound ε K κ) df
    (fun s _ ↦ (slowBoundD he hk s).differentiableAt) init _ t ht
  intro s hs σ hσ hh
  obtain ⟨d,hd,res⟩ := tr.approximate s hs
  have hdf : HasDerivAt f (F s (x s) (y s)-d) s := (tr.slowEq s hs).sub hd
  rw [hdf.deriv,(slowBoundD he hk s).deriv]
  have hE : damp ε κ s ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hs.1) he.le)
  have hp : 0 ≤ slowBound ε K κ s := by
    have H := sub_nonneg.mpr hE
    dsimp [slowBound,forcing,transient]
    have hs' := hs.1
    positivity
  have sgn := hp.trans hh
  have eqAbs : |x s-X s| = σ*f s := by
    dsimp [f] at *
    rcases hσ with rfl|rfl
    · simp only [one_mul] at sgn ⊢
      exact abs_of_nonneg sgn
    · rw [abs_of_nonpos (by linarith)]
      ring
  let W := F s (x s) (y s)
  let Y := F s (x s) (ε*h s)
  let B := A s (x s)
  let C := A s (X s)
  have tri : |W-d| ≤ |W-Y|+|Y-B|+|B-C|+|C-d| := by
    linarith only [abs_sub_le W Y d,abs_sub_le Y B d,abs_sub_le B C d]
  have hb : |y s-ε*h s| ≤ fastBound ε K κ s := fastEstimate he hK hk tr s hs
  have h1 : |W-Y| ≤ ε*K*fastBound ε K κ s :=
    (tr.lipFast s hs _ _).trans (mul_le_mul_of_nonneg_left hb (mul_nonneg he.le hK.le))
  have h2 : |Y-B| ≤ K*ε^3 := tr.atGraph s hs
  have h3 : |B-C| ≤ ε*K*(σ*f s) := by simpa only [← eqAbs] using tr.lipSlow s hs (x s) (X s)
  have h4 : |C-d| ≤ K*ε^3 := by rwa [abs_sub_comm]
  have signed : σ*(W-d) ≤ |W-d| := by
    rcases hσ with rfl|rfl
    · simpa using le_abs_self (W-d)
    · simpa using neg_le_abs (W-d)
  have E := Real.one_le_exp (show 0 ≤ ε*K*s from mul_nonneg (mul_nonneg he.le hK.le) hs.1)
  have forcingPos : 0 ≤ ε^2*K^2*damp ε κ s+forcing ε K κ := by unfold damp forcing; positivity
  have excess := mul_le_mul_of_nonneg_right E forcingPos
  change σ*(W-d) ≤ _
  dsimp [fastBound,forcing] at *
  simp only [div_eq_mul_inv] at h1 excess ⊢
  nlinarith only [signed,tri,h1,h2,h3,h4,excess]

theorem uniformSlow {ε K κ D T t : ℝ} (he : 0 < ε) (hes : ε ≤ 1) (hK : 0 < K)
    (hk : 0 < κ) (hD : 0 ≤ D) (hT : ε*T ≤ D) (ht : t ∈ Icc 0 T) :
    slowBound ε K κ t ≤ ε^2*upper K κ D := by
  have time : ε*t ≤ D := (mul_le_mul_of_nonneg_left ht.2 he.le).trans hT
  have E : Real.exp (ε*K*t) ≤ Real.exp (K*D) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left time hK.le])
  have dE : 0 ≤ damp ε κ t := (Real.exp_pos _).le
  have a : 0 ≤ K^2/κ := div_nonneg (sq_nonneg _) hk.le
  let C := 2*K+K^2/κ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have term1 : transient ε K κ*(1-damp ε κ t) ≤ ε^2*(K^2/κ) := by
    have aa : 0 ≤ transient ε K κ := by dsimp [transient]; positivity
    have hh := mul_le_mul_of_nonneg_right hes (mul_nonneg (sq_nonneg ε) a)
    dsimp [transient] at *
    simp only [div_eq_mul_inv] at aa hh ⊢
    nlinarith only [mul_nonneg aa dE,hh]
  have term2 : forcing ε K κ*t ≤ ε^2*(C*D) := by
    have H := mul_le_mul_of_nonneg_left time (mul_nonneg (sq_nonneg ε) hC)
    change ε^3*C*t ≤ _
    nlinarith only [H]
  unfold slowBound upper
  calc
    _ ≤ Real.exp (ε*K*t)*(ε^2*(K^2/κ+C*D)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      nlinarith only [term1,term2]
    _ ≤ Real.exp (K*D)*(ε^2*(K^2/κ+C*D)) := mul_le_mul_of_nonneg_right E (by positivity)
    _ = _ := by dsimp [C]; ring

end SlowFast
end

section

open MeasureTheory Set OMA.S_mo_465988

namespace SlowFast

theorem tracking (ε K κ D T : ℝ) (he : 0 < ε) (hes : ε ≤ 1) (hK : 0 < K)
    (hk : 0 < κ) (hD : 0 ≤ D) (hT : 0 ≤ T) (slowTime : ε*T ≤ D)
    (x y X h : ℝ → ℝ) (F G : ℝ → ℝ → ℝ → ℝ) (A : ℝ → ℝ → ℝ)
    (tr : Tracking ε K κ T x y X h F G A) :
    (∀ t ∈ Icc 0 T, |y t-ε*h t| ≤ ε*K*Real.exp (-κ*t/ε)+K*ε^2/κ ∧
      |x t-X t| ≤ ε^2*upper K κ D) ∧
    ∀ t : ℝ, 0 ≤ t → t+period ≤ T → |avg x t-avg X t| ≤ ε^2*upper K κ D := by
  have H (t : ℝ) (ht : t ∈ Icc 0 T) : |x t-X t| ≤ ε^2*upper K κ D :=
    (slowEstimate he hK hk tr t ht).trans (uniformSlow he hes hK hk hD slowTime ht)
  refine ⟨fun t ht ↦ ⟨fastEstimate he hK hk tr t ht,H t ht⟩,?_⟩
  intro t ht hj
  have tp : t ≤ t+period := by linarith [periodPos]
  have sub : Icc t (t+period) ⊆ Icc 0 T := fun s hs ↦ ⟨ht.trans hs.1,hs.2.trans hj⟩
  have cx : ContinuousOn x (Icc 0 T) := fun s hs ↦ (tr.slowEq s hs).continuousAt.continuousWithinAt
  have cX : ContinuousOn X (Icc 0 T) := by
    intro s hs
    obtain ⟨d,hd,_⟩ := tr.approximate s hs
    exact hd.continuousAt.continuousWithinAt
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=t) (b:=t+period) (f:=fun s ↦ x s-X s) (C:=ε^2*upper K κ D)
    (fun s hs ↦ by
      rw [uIoc_of_le tp] at hs
      exact H s (sub ⟨hs.1.le,hs.2⟩))
  have ix : IntervalIntegrable x volume t (t+period) := (cx.mono sub).intervalIntegrable_of_Icc tp
  have iX : IntervalIntegrable X volume t (t+period) := (cX.mono sub).intervalIntegrable_of_Icc tp
  rw [intervalIntegral.integral_sub ix iX,Real.norm_eq_abs] at hi
  rw [avg,avg,← sub_div,abs_div,abs_of_pos periodPos,div_le_iff₀ periodPos]
  simpa [abs_of_pos periodPos] using hi

end SlowFast

theorem OMA.solution : type_of% @OMA.S_mo_465988.main :=
  ⟨SlowFast.counter,SlowFast.graphCoeff,SlowFast.primitiveFact,SlowFast.lifted,SlowFast.tracking⟩
end
