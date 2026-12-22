import OMAStatements.S_mo_172825

open OMA.S_mo_172825
open Set Filter Asymptotics

namespace OMA.P_mo_172825

lemma inc {f d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ≥ a, HasDerivAt f (d x) x) (hp : ∀ x ≥ a, 0 ≤ d x) :
    f a ≤ f b := by
  apply (monotoneOn_of_deriv_nonneg (convex_Ici a) (f := f) ?_ ?_ ?_) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hab) hab
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hp x (interior_subset hx)

lemma persist {f d : ℝ → ℝ} {a k : ℝ}
    (hd : ∀ x ≥ a, HasDerivAt f (d x) x)
    (hp : ∀ x ≥ a, f x = k → 0 < d x)
    (ha : k ≤ f a) : ∀ b ≥ a, k ≤ f b := by
  intro b hb
  have ht := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun x => -f x) (f' := fun x => -d x) (B := fun _ => -k) (B' := fun _ => 0)
    (a := a) (b := b)
    (fun x hx => (hd x hx.1).neg.continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1).neg.hasDerivWithinAt)
    (neg_le_neg ha) (fun x => hasDerivAt_const x (-k))
    (fun x hx he => neg_lt_zero.mpr (hp x hx.1 (neg_injective he)))
    (x := b) ⟨hb, le_rfl⟩
  exact neg_le_neg_iff.mp ht

end OMA.P_mo_172825

open OMA.P_mo_172825

theorem OMA.solution : type_of% @OMA.S_mo_172825.main := by
  intro ε δ he hδ hex
  obtain ⟨u, w, C, R, hu, hw, hn, h₁, h₂, hO, hg⟩ := hex
  let K := max 1 C
  have hk : 1 ≤ K := le_max_left _ _
  have hkc : C ≤ K := le_max_right _ _
  let H : ℝ → ℝ := fun x => -Real.log (u x)
  let p : ℝ → ℝ := fun x => -(deriv u x / u x)
  let q : ℝ → ℝ := fun x => deriv w x + p x
  let d : ℝ → ℝ := fun x => p x ^ 2 - deriv (deriv u) x / u x
  let e : ℝ → ℝ := fun x => deriv (deriv w) x + d x
  have hH : ∀ x > R, HasDerivAt H (p x) x := fun x hx =>
    ((hu x hx).1.hasDerivAt.log (hn x hx)).neg
  have hp : ∀ x > R, HasDerivAt p (d x) x := by
    intro x hx
    refine (((hu x hx).2.hasDerivAt.div (hu x hx).1.hasDerivAt (hn x hx)).neg).congr_deriv ?_
    dsimp [p, d]
    field_simp [hn x hx]
    <;> ring
  have hq : ∀ x > R, HasDerivAt q (e x) x := fun x hx =>
    (hw x hx).2.hasDerivAt.add (hp x hx)
  have hd : ∀ x > R, p x * q x - K ≤ d x := by
    intro x hx
    have h := h₂ x hx
    dsimp [p, q, d]
    rw [neg_div] at h
    linarith
  have hE : ∀ x > R, p x ^ 2 - K ≤ e x := by
    intro x hx
    have h := h₁ x hx
    dsimp [d, e]
    rw [neg_div] at h
    linarith
  obtain ⟨c, hc, hb⟩ := hO.exists_pos
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp hb.bound
  let a := max (max a₀ 1) (R+1)
  have ha : R < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hbound : ∀ x ≥ a, x ^ 2 - Real.log c ≤ H x := by
    intro x hx
    have hxR := ha.trans_le hx
    have hx₁ : 1 ≤ x := (le_max_right a₀ 1).trans ((le_max_left (max a₀ 1) (R+1)).trans hx)
    have hb' := ha₀ x ((le_max_left a₀ 1).trans ((le_max_left (max a₀ 1) (R+1)).trans hx))
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb'
    have hl := Real.log_le_log (abs_pos.mpr (hn x hxR)) hb'
    rw [Real.log_abs, Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
    have hr := Real.rpow_le_rpow_of_exponent_le hx₁ (show (2:ℝ) ≤ 2+ε by linarith)
    rw [Real.rpow_two] at hr
    dsimp [H]
    linarith
  have hlin : ∀ x ≥ a, q a - 2*H a + (K+1)*a ≤ q x - 2*H x + (K+1)*x := by
    intro x hx
    apply inc hx (f := fun t => q t - 2*H t + (K+1)*t) (d := fun t => e t - 2*p t + (K+1))
    · intro t ht
      exact ((hq t (ha.trans_le ht)).sub ((hH t (ha.trans_le ht)).const_mul 2)).add ((hasDerivAt_id t).const_mul (K+1)) |>.congr_deriv (by ring)
    · intro t ht
      have := hE t (ha.trans_le ht)
      nlinarith [sq_nonneg (p t - 1)]
  let B := q a - 2*H a + (K+1)*a - 2*Real.log c
  let b := max a (K+1+ |B| + 2)
  have hab : a ≤ b := le_max_left _ _
  have hbr : R < b := ha.trans_le hab
  have hqpos : ∀ x ≥ b, 1 ≤ q x := by
    intro x hx
    have hxa := hab.trans hx
    have h := hlin x hxa
    have h' := hbound x hxa
    have hx' := (le_max_right a (K+1+ |B| + 2)).trans hx
    have hB := neg_abs_le B
    have hxpos : 1 ≤ x := by linarith [abs_nonneg B]
    have hmul := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x-(K+1) by linarith [abs_nonneg B])
    dsimp [B] at hx' hB
    nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x-1 by linarith)]
  let L := 2*K+2
  have hstart : ∃ t ≥ b, L ≤ p t := by
    by_contra! h
    have hh : ∀ t ≥ b, L*t - H t ≥ L*b - H b := by
      intro t ht
      apply inc ht (f := fun x => L*x - H x) (d := fun x => L-p x)
      · intro x hx
        exact (((hasDerivAt_id x).const_mul L).sub (hH x (hbr.trans_le hx))).congr_deriv (by ring)
      · intro x hx
        linarith [h x hx]
    let t := max b (|L| + |H b - L*b| + |Real.log c| + 2)
    have ht : b ≤ t := le_max_left _ _
    have ht' := le_max_right b (|L| + |H b - L*b| + |Real.log c| + 2)
    have h₃ := hh t ht
    have h₄ := hbound t (hab.trans ht)
    have h₅ : 0 ≤ t := by linarith [abs_nonneg L, abs_nonneg (H b-L*b), abs_nonneg (Real.log c)]
    nlinarith [le_abs_self L, le_abs_self (H b-L*b), le_abs_self (Real.log c),
      mul_nonneg h₅ (show 0 ≤ t-L-1 by linarith [le_abs_self L, abs_nonneg (H b-L*b), abs_nonneg (Real.log c)])]
  obtain ⟨s, hs, hs'⟩ := hstart
  have hsR := hbr.trans_le hs
  have hpp : ∀ x ≥ s, L ≤ p x := by
    apply persist (d := d) (fun x hx => hp x (hsR.trans_le hx)) ?_ hs'
    intro x hx h
    have hh := hd x (hsR.trans_le hx)
    rw [h] at hh
    have hq' := hqpos x (hs.trans hx)
    have hmul := mul_nonneg (show 0 ≤ L by dsimp [L]; linarith) (show 0 ≤ q x-1 by linarith)
    dsimp [L] at *
    nlinarith
  let F : ℝ → ℝ := fun x => 1/2*x + (p x)⁻¹ + (q x)⁻¹
  have hF : ∀ x ≥ s, F x ≤ F s := by
    intro x hx
    have hmono : -F s ≤ -F x := by
      apply inc hx (f := fun x => -F x) (d := fun x => -(1/2 - d x / p x ^ 2 - e x / q x ^ 2))
      · intro y hy
        have hpy : 0 < p y := by have := hpp y hy; dsimp [L] at this; linarith
        have hqy : 0 < q y := by linarith [hqpos y (hs.trans hy)]
        dsimp [F]
        exact ((((hasDerivAt_id y).const_mul (1/2:ℝ)).add ((hp y (hsR.trans_le hy)).inv hpy.ne')).add ((hq y (hsR.trans_le hy)).inv hqy.ne')).neg.congr_deriv (by ring)
      · intro y hy
        have hpy' := hpp y hy
        have hqy' := hqpos y (hs.trans hy)
        have hpy : 0 < p y := by dsimp [L] at hpy'; linarith
        have hqy : 0 < q y := by linarith
        have hd' := hd y (hsR.trans_le hy)
        have he' := hE y (hsR.trans_le hy)
        have hpd : p y*q y/2 ≤ d y := by
          dsimp [L] at hpy'
          nlinarith [mul_nonneg (show 0 ≤ p y by positivity) (show 0 ≤ q y-1 by linarith)]
        have hqe : p y^2/2 ≤ e y := by
          dsimp [L] at hpy'
          nlinarith [mul_nonneg (show 0 ≤ p y by positivity) (show 0 ≤ p y-1 by linarith)]
        have hd0 : 0 ≤ d y / p y^2 := div_nonneg (le_trans (by positivity) hpd) (by positivity)
        have he0 : 0 ≤ e y / q y^2 := div_nonneg (le_trans (by positivity) hqe) (by positivity)
        rcases le_total (p y) (q y) with hh | hh
        · have hhalf : 1/2 ≤ d y / p y^2 := by
            apply (le_div_iff₀ (sq_pos_of_pos hpy)).2
            nlinarith [mul_nonneg hpy.le (sub_nonneg.mpr hh)]
          linarith
        · have hhalf : 1/2 ≤ e y / q y^2 := by
            apply (le_div_iff₀ (sq_pos_of_pos hqy)).2
            nlinarith [mul_nonneg (show 0 ≤ p y+q y by positivity) (sub_nonneg.mpr hh)]
          linarith
    linarith
  let t := max s (2*F s+2)
  have ht : s ≤ t := le_max_left _ _
  have ht' : 2*F s+2 ≤ t := le_max_right _ _
  have hh := hF t ht
  have hp' : 0 < p t := by have := hpp t ht; dsimp [L] at this; linarith
  have hq' : 0 < q t := by linarith [hqpos t (hs.trans ht)]
  dsimp [F] at hh ht'
  linarith [inv_pos.mpr hp', inv_pos.mpr hq']
