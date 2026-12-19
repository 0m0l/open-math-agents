import OMAStatements.S_mo_74020
import Mathlib

/-!
# Proof of MathOverflow 74020 (A nonlinear system with special structure)

We establish all four parts of `OMA.S_mo_74020.main`:
1. Characteristic transport sets `z p = g (L p)` and extracts `(c p * z p + d p) * dx z p =
   (a p * z p + b p) * dy z p` by differentiating `t ↦ z (X (q.1, t)) = g q.1` along the
   open neighborhood `{t | (q.1, t) ∈ U}`.
2. With `a = 0, b = 1, c = 0, d = 1`, `z(x, y) = x + y` and `w(x, y) = x + y + K` share ratio `1`.
3. Taking `δ = min (ε / 18) (1 / 2)`, `a = δ`, `b(x,y) = -δ y`, `c = 0`, `d = 1`,
   `z(x, y) = y`, and `w(x, y) = y + 3 * exp (δ * x)` satisfies `a*d - b*c = δ ≠ 0`,
   both solve the equation smoothly everywhere, `1 ≤ |z - w|` on `[-1, 1]²`, and
   `|ratio z - ratio w| < ε`.
4. Taking `a = b = c = 0`, `d(x, y) = x^2 + y^2`, and `z(x, y) = y` solves the equation
   away from `(0, 0)` while `c(0,0) * w(0,0) + d(0,0) = 0` prevents any solution at `(0, 0)`.
-/

namespace OMA.P_mo_74020

open OMA.S_mo_74020

private lemma contDiff_affine (α β γ : ℝ) :
    ContDiff ℝ ⊤ (fun q : P => α * q.1 + β * q.2 + γ) :=
  ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add contDiff_const

private lemma hasFDerivAt_affine (α β γ : ℝ) (p : P) :
    HasFDerivAt (fun q : P => α * q.1 + β * q.2 + γ)
      (α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : P => α * q.1) (α • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst).const_mul α
  have h2 : HasFDerivAt (fun q : P => β * q.2) (β • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd).const_mul β
  exact (h1.add h2).add_const γ

private lemma dx_affine (α β γ : ℝ) (p : P) :
    dx (fun q : P => α * q.1 + β * q.2 + γ) p = α := by
  simp [dx, (hasFDerivAt_affine α β γ p).fderiv]

private lemma dy_affine (α β γ : ℝ) (p : P) :
    dy (fun q : P => α * q.1 + β * q.2 + γ) p = β := by
  simp [dy, (hasFDerivAt_affine α β γ p).fderiv]

private lemma hasFDerivAt_expPerturb (δ : ℝ) (p : P) :
    HasFDerivAt (fun q : P => q.2 + 3 * Real.exp (δ * q.1))
      (ContinuousLinearMap.snd ℝ ℝ ℝ +
        (3 * δ * Real.exp (δ * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have hexp : HasDerivAt (fun x : ℝ => 3 * Real.exp (δ * x)) (3 * δ * Real.exp (δ * p.1)) p.1 := by
    have hlin : HasDerivAt (fun x : ℝ => δ * x) δ p.1 := by
      simpa using (hasDerivAt_id p.1).const_mul δ
    have hcomp := ((Real.hasDerivAt_exp (δ * p.1)).comp p.1 hlin).const_mul 3
    rw [show 3 * (Real.exp (δ * p.1) * δ) = 3 * δ * Real.exp (δ * p.1) from by ring] at hcomp
    exact hcomp
  have hfst : HasFDerivAt (fun q : P => 3 * Real.exp (δ * q.1))
      ((3 * δ * Real.exp (δ * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine (hexp.hasFDerivAt.comp p hasFDerivAt_fst).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_eq_mul]
    ring
  exact hasFDerivAt_snd.add hfst

private lemma ratio_affine (α β γ : ℝ) (p : P) :
    ratio (fun q : P => α * q.1 + β * q.2 + γ) p = α / β := by
  rw [ratio, dx_affine, dy_affine]

theorem proof_main :
    (∀ (a b c d : P → ℝ) (g : ℝ → ℝ) (X : P → P) (L : P → ℝ) (U : Set P),
      IsOpen U → Differentiable ℝ g → (∀ q ∈ U, DifferentiableAt ℝ L (X q)) →
      (∀ q ∈ U, L (X q) = q.1) →
      (∀ q ∈ U, HasDerivAt (fun t => X (q.1,t))
        (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) q.2) →
      ∃ z : P → ℝ, (∀ s : ℝ, (s,0) ∈ U → z (X (s,0)) = g s) ∧
        ∀ q ∈ U, let p := X q; DifferentiableAt ℝ z p ∧ z p = g q.1 ∧
          (c p * z p + d p ≠ 0 → dy z p ≠ 0 → SolvesAt a b c d z p)) ∧
    (∃ a b c d : P → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧ ∀ K : ℝ, ∃ z w : P → ℝ,
      ContDiff ℝ ⊤ z ∧ ContDiff ℝ ⊤ w ∧ ∀ p : P,
        SolvesAt a b c d z p ∧ SolvesAt a b c d w p ∧
        ratio z p = ratio w p ∧ w p - z p = K) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a b c d z w : P → ℝ,
      ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧
      ContDiff ℝ ⊤ z ∧ ContDiff ℝ ⊤ w ∧
      ∀ p ∈ square, a p * d p - b p * c p ≠ 0 ∧
        SolvesAt a b c d z p ∧ SolvesAt a b c d w p ∧
        |ratio z p - ratio w p| < ε ∧ 1 ≤ |z p - w p|) ∧
    (∃ a b c d z : P → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧ ContDiff ℝ ⊤ z ∧
      (∀ p : P, p ≠ (0,0) → SolvesAt a b c d z p) ∧
      ∀ w : P → ℝ, ¬ SolvesAt a b c d w (0,0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d g X L U hU hg hL hLX hX
    refine ⟨fun p => g (L p), ?_, ?_⟩
    · intro s hs
      dsimp only
      rw [hLX (s, 0) hs]
    · intro q hq
      dsimp only
      have hzdiff : DifferentiableAt ℝ (fun p => g (L p)) (X q) :=
        (hg (L (X q))).comp (X q) (hL q hq)
      have hzval : g (L (X q)) = g q.1 := congrArg g (hLX q hq)
      refine ⟨hzdiff, hzval, fun hden hdy => ⟨hzdiff, hden, hdy, ?_⟩⟩
      have hopenT : IsOpen {t : ℝ | (q.1, t) ∈ U} :=
        hU.preimage (continuous_const.prodMk continuous_id)
      have hev : (fun t => g (L (X (q.1, t)))) =ᶠ[nhds q.2] fun _ => g q.1 := by
        filter_upwards [hopenT.mem_nhds hq] with t ht
        exact congrArg g (hLX (q.1, t) ht)
      have hd0 : HasDerivAt (fun t => g (L (X (q.1, t)))) 0 q.2 :=
        (hasDerivAt_const q.2 (g q.1)).congr_of_eventuallyEq hev
      have hd1 := hzdiff.hasFDerivAt.comp_hasDerivAt q.2 (hX q hq)
      have hzero : (fderiv ℝ (fun p => g (L p)) (X q))
          (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) = 0 :=
        hd1.unique hd0
      have hdecomp : (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) =
          (c (X q) * g q.1 + d (X q)) • ((1 : ℝ), (0 : ℝ)) +
          (-(a (X q) * g q.1 + b (X q))) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
      change (c (X q) * g q.1 + d (X q)) * dx (fun p => g (L p)) (X q) +
          (-(a (X q) * g q.1 + b (X q))) * dy (fun p => g (L p)) (X q) = 0 at hzero
      rw [← hzval] at hzero
      rw [ratio, div_eq_div_iff hden hdy]
      linarith
  · refine ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1,
        contDiff_const, contDiff_const, contDiff_const, contDiff_const, ?_⟩
    intro K
    let z : P → ℝ := fun q => 1 * q.1 + 1 * q.2 + 0
    let w : P → ℝ := fun q => 1 * q.1 + 1 * q.2 + K
    refine ⟨z, w, contDiff_affine 1 1 0, contDiff_affine 1 1 K, fun p => ?_⟩
    have hdz : DifferentiableAt ℝ z p := (hasFDerivAt_affine 1 1 0 p).differentiableAt
    have hdw : DifferentiableAt ℝ w p := (hasFDerivAt_affine 1 1 K p).differentiableAt
    refine ⟨⟨hdz, by simp, by rw [dy_affine]; exact one_ne_zero, ?_⟩,
        ⟨hdw, by simp, by rw [dy_affine]; exact one_ne_zero, ?_⟩, ?_, ?_⟩
    · rw [ratio_affine 1 1 0 p]; norm_num
    · rw [ratio_affine 1 1 K p]; norm_num
    · rw [ratio_affine 1 1 0 p, ratio_affine 1 1 K p]
    · simp [z, w]
  · intro ε hε
    let δ : ℝ := min (ε / 18) (1 / 2)
    have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδle1 : δ ≤ 1 / 2 := min_le_right _ _
    have hδleε : δ ≤ ε / 18 := min_le_left _ _
    let a : P → ℝ := fun _ => δ
    let b : P → ℝ := fun q => -δ * q.2
    let c : P → ℝ := fun _ => 0
    let d : P → ℝ := fun _ => 1
    let z : P → ℝ := fun q => 0 * q.1 + 1 * q.2 + 0
    let w : P → ℝ := fun q => q.2 + 3 * Real.exp (δ * q.1)
    have hb_cd : ContDiff ℝ ⊤ b := contDiff_const.mul contDiff_snd
    have hw_cd : ContDiff ℝ ⊤ w :=
      contDiff_snd.add (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)))
    refine ⟨a, b, c, d, z, w, contDiff_const, hb_cd, contDiff_const, contDiff_const,
      contDiff_affine 0 1 0, hw_cd, fun p hp => ?_⟩
    have hdz : DifferentiableAt ℝ z p := (hasFDerivAt_affine 0 1 0 p).differentiableAt
    have hdw : DifferentiableAt ℝ w p := (hasFDerivAt_expPerturb δ p).differentiableAt
    have hwf : fderiv ℝ w p = ContinuousLinearMap.snd ℝ ℝ ℝ +
        (3 * δ * Real.exp (δ * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hasFDerivAt_expPerturb δ p).fderiv
    have hrw : ratio w p = 3 * δ * Real.exp (δ * p.1) := by
      simp [ratio, dx, dy, hwf]
    have hdyw : dy w p = 1 := by
      simp [dy, hwf]
    have hxp1 : -1 ≤ δ * p.1 ∧ δ * p.1 ≤ 1 := by
      have hx : p.1 ∈ Set.Icc (-1 : ℝ) 1 := hp.1
      constructor
      · nlinarith [hx.1, hx.2]
      · nlinarith [hx.1, hx.2]
    have hexp_hi : Real.exp (δ * p.1) < 3 := lt_of_le_of_lt (Real.exp_le_exp.mpr hxp1.2)
      (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hexp_lo : 1 / 3 < Real.exp (δ * p.1) := by
      have h1 : Real.exp (-1 : ℝ) ≤ Real.exp (δ * p.1) := Real.exp_le_exp.mpr hxp1.1
      have h2 : (1 : ℝ) / 3 < Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
      exact lt_of_lt_of_le h2 h1
    refine ⟨by simp [a, b, c, d, hδpos.ne'], ?_, ?_, ?_, ?_⟩
    · refine ⟨hdz, by simp [c, d], by rw [dy_affine]; exact one_ne_zero, ?_⟩
      rw [ratio_affine 0 1 0 p]
      simp [a, b, c, d, z]
    · refine ⟨hdw, by simp [c, d], by rw [hdyw]; exact one_ne_zero, ?_⟩
      simp [a, b, c, d, w, hrw]
      ring
    · have hrz : ratio z p = 0 := by rw [ratio_affine 0 1 0 p]; norm_num
      rw [hrz, hrw, zero_sub, abs_neg, abs_of_pos (by positivity)]
      nlinarith
    · have hzw : z p - w p = -(3 * Real.exp (δ * p.1)) := by
        simp [z, w]
      rw [hzw, abs_neg, abs_of_pos (by positivity)]
      linarith
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun q => q.1 ^ 2 + q.2 ^ 2, fun q => 0 * q.1 + 1 * q.2 + 0,
        contDiff_const, contDiff_const, contDiff_const,
        (contDiff_fst.pow 2).add (contDiff_snd.pow 2), contDiff_affine 0 1 0, ?_, ?_⟩
    · intro p hp
      have hsum : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
        intro hzero
        have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        exact hp (Prod.ext h1 h2)
      refine ⟨(hasFDerivAt_affine 0 1 0 p).differentiableAt, by simpa using hsum,
          by rw [dy_affine]; exact one_ne_zero, ?_⟩
      rw [ratio_affine 0 1 0 p]
      simp
    · intro w hw
      have hden := hw.2.1
      simp at hden

end OMA.P_mo_74020

theorem OMA.solution : type_of% @OMA.S_mo_74020.main := @OMA.P_mo_74020.proof_main
