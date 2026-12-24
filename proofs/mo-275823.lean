import OMAStatements.S_mo_275823
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_275823

lemma d1 {U : ℝ → ℝ} {U' x c : ℝ} (h : x ^ 2 + c ≠ 0)
    (hU : HasDerivAt U U' (Real.log (x ^ 2 + c))) :
    HasDerivAt (fun s => U (Real.log (s ^ 2 + c))) (U' * (2 * x / (x ^ 2 + c))) x := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + c) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const c
  exact hU.comp x (h1.log h)

lemma ev {x c : ℝ} (h : x ^ 2 + c ≠ 0) : ∀ᶠ s in nhds x, s ^ 2 + c ≠ 0 :=
  (by fun_prop : ContinuousAt (fun s : ℝ => s ^ 2 + c) x).eventually_ne h

lemma d2 {U U1 U2 : ℝ → ℝ} (h1 : ∀ z, HasDerivAt U (U1 z) z)
    (h2 : ∀ z, HasDerivAt U1 (U2 z) z) {x c : ℝ} (h : x ^ 2 + c ≠ 0) :
    deriv (fun t => deriv (fun s => U (Real.log (s ^ 2 + c))) t) x =
      U2 (Real.log (x ^ 2 + c)) * (2 * x / (x ^ 2 + c)) ^ 2 +
      U1 (Real.log (x ^ 2 + c)) * ((2 * (x ^ 2 + c) - 4 * x ^ 2) / (x ^ 2 + c) ^ 2) := by
  have e : (fun t => deriv (fun s => U (Real.log (s ^ 2 + c))) t) =ᶠ[nhds x]
      fun t => U1 (Real.log (t ^ 2 + c)) * (2 * t / (t ^ 2 + c)) := by
    filter_upwards [ev h] with t ht using (d1 ht (h1 _)).deriv
  rw [e.deriv_eq]
  have h3 : HasDerivAt (fun s : ℝ => s ^ 2 + c) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const c
  have h4 : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  refine ((d1 h (h2 _)).mul (h4.div h3 h)).deriv.trans ?_
  simp only [Pi.div_apply]
  ring

lemma pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
  intro h
  apply hp
  ext
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp
      (show p.1 ^ 2 = 0 by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp
      (show p.2 ^ 2 = 0 by nlinarith [sq_nonneg p.1, sq_nonneg p.2])

lemma ck {U U1 U2 : ℝ → ℝ} (h1 : ∀ z, HasDerivAt U (U1 z) z)
    (h2 : ∀ z, HasDerivAt U1 (U2 z) z) {u : ℝ × ℝ → ℝ}
    (hu : ∀ q, u q = U (Real.log (q.1 ^ 2 + q.2 ^ 2))) {p : ℝ × ℝ}
    (h : p.1 ^ 2 + p.2 ^ 2 ≠ 0) :
    confK u p = -Real.exp (-(2 * U (Real.log (p.1 ^ 2 + p.2 ^ 2)))) *
      (4 * U2 (Real.log (p.1 ^ 2 + p.2 ^ 2)) / (p.1 ^ 2 + p.2 ^ 2)) := by
  have h' : p.2 ^ 2 + p.1 ^ 2 ≠ 0 := by rwa [add_comm]
  have e : (fun s => u (p.1, s)) = fun s => U (Real.log (s ^ 2 + p.1 ^ 2)) := by
    funext s; rw [hu, add_comm]
  unfold confK
  simp only [e]
  simp only [hu]
  rw [d2 h1 h2 h, d2 h1 h2 h', add_comm (p.2 ^ 2)]
  field_simp
  ring

lemma part2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) {γ : ℝ → ℝ × ℝ} {t A B : ℝ}
    (hg : HasDerivAt γ (A, B) t) :
    deriv (fun s => f (γ s)) t = deriv (fun s => f (s, (γ t).2)) (γ t).1 * A +
      deriv (fun s => f ((γ t).1, s)) (γ t).2 * B := by
  have h := (hf.differentiable (by norm_num) (γ t)).hasFDerivAt
  have hx : HasDerivAt (fun s => f (s, (γ t).2)) (fderiv ℝ f (γ t) (1, 0)) (γ t).1 :=
    HasFDerivAt.comp_hasDerivAt (γ t).1 (f := fun s => (s, (γ t).2)) h
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have hy : HasDerivAt (fun s => f ((γ t).1, s)) (fderiv ℝ f (γ t) (0, 1)) (γ t).2 :=
    HasFDerivAt.comp_hasDerivAt (γ t).2 (f := fun s => ((γ t).1, s)) h
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hc : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) (A, B)) t :=
    h.comp_hasDerivAt t hg
  rw [hx.deriv, hy.deriv, hc.deriv]
  rw [show ((A, B) : ℝ × ℝ) = A • ((1 : ℝ), (0 : ℝ)) + B • ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma dq (k x c : ℝ) (h : x ^ 2 + c ≠ 0) :
    deriv (fun s => k / (s ^ 2 + c)) x = -(k * (2 * x)) / (x ^ 2 + c) ^ 2 := by
  have h3 : HasDerivAt (fun s : ℝ => s ^ 2 + c) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const c
  refine ((hasDerivAt_const x k).div h3 h).deriv.trans ?_
  ring

lemma dr (x c : ℝ) (h : x ^ 2 + c ≠ 0) :
    HasDerivAt (fun s => s / (s ^ 2 + c)) ((x ^ 2 + c - x * (2 * x)) / (x ^ 2 + c) ^ 2) x := by
  have h3 : HasDerivAt (fun s : ℝ => s ^ 2 + c) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const c
  exact HasDerivAt.congr_deriv (f := fun s => s / (s ^ 2 + c))
    ((hasDerivAt_id' x).div h3 h) (by ring)

lemma part3 (p : ℝ × ℝ) (hp : p ≠ (0, 0)) :
    deriv (fun s => s / (s ^ 2 + p.2 ^ 2)) p.1 =
      deriv (fun s => -s / (p.1 ^ 2 + s ^ 2)) p.2 ∧
    deriv (fun s => p.2 / (s ^ 2 + p.2 ^ 2)) p.1 =
      deriv (fun s => p.1 / (p.1 ^ 2 + s ^ 2)) p.2 := by
  have h := pos hp
  have h' : p.2 ^ 2 + p.1 ^ 2 ≠ 0 := by rwa [add_comm]
  simp only [add_comm (p.1 ^ 2)]
  constructor
  · rw [(dr _ _ h).deriv]
    have e : (fun s => -s / (s ^ 2 + p.1 ^ 2)) = fun s => -(s / (s ^ 2 + p.1 ^ 2)) := by
      funext s; ring
    rw [e, (dr _ _ h').fun_neg.deriv, add_comm (p.2 ^ 2)]
    ring
  · rw [dq _ _ _ h, dq _ _ _ h', add_comm (p.2 ^ 2)]
    ring

lemma dcos (z : ℝ) : HasDerivAt (fun z => Real.cos (z / 2)) (-Real.sin (z / 2) / 2) z := by
  have := ((hasDerivAt_id z).div_const 2).cos
  simpa [div_eq_mul_inv] using this

lemma dsin (z : ℝ) : HasDerivAt (fun z => Real.sin (z / 2)) (Real.cos (z / 2) / 2) z := by
  have := ((hasDerivAt_id z).div_const 2).sin
  simpa [div_eq_mul_inv] using this

noncomputable def G (z : ℝ) : ℝ := Real.exp (-(2 * Real.cos (z / 2))) * Real.cos (z / 2)

lemma dG (z : ℝ) (h : Real.cos (z / 2) = 0) : HasDerivAt G (-Real.sin (z / 2) / 2) z := by
  refine HasDerivAt.congr_deriv (f := G)
    ((((dcos z).const_mul 2).fun_neg.exp).mul (dcos z)) ?_
  simp [h]

lemma kap {u : ℝ × ℝ → ℝ} (hu : ∀ q, u q = Real.cos (Real.log (q.1 ^ 2 + q.2 ^ 2) / 2)
      - Real.log (q.1 ^ 2 + q.2 ^ 2) / 2) {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≠ 0) :
    confK u p = G (Real.log (p.1 ^ 2 + p.2 ^ 2)) := by
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  rw [ck (U := fun z => Real.cos (z / 2) - z / 2) (U1 := fun z => -Real.sin (z / 2) / 2 - 1 / 2)
    (U2 := fun z => -(Real.cos (z / 2) / 2) / 2)
    (fun z => (dcos z).sub ((hasDerivAt_id z).div_const 2))
    (fun z => ((dsin z).fun_neg.div_const 2).sub_const _) hu h]
  simp only [G]
  rw [show -(2 * (Real.cos (Real.log (p.1 ^ 2 + p.2 ^ 2) / 2) - Real.log (p.1 ^ 2 + p.2 ^ 2) / 2))
    = -(2 * Real.cos (Real.log (p.1 ^ 2 + p.2 ^ 2) / 2)) + Real.log (p.1 ^ 2 + p.2 ^ 2) by ring,
    Real.exp_add, Real.exp_log hpos]
  field_simp
  ring

lemma part4 (lam : ℝ) (p : ℝ × ℝ) (hp : p ≠ (0, 0)) {u : ℝ × ℝ → ℝ}
    (hu : ∀ q, u q = Real.cos (Real.log (q.1 ^ 2 + q.2 ^ 2) / 2)
      - Real.log (q.1 ^ 2 + q.2 ^ 2) / 2) (hz : confK u p = 0) :
    deriv (fun s => confK u (s, p.2)) p.1 * (-p.2 + lam * p.1) +
      deriv (fun s => confK u (p.1, s)) p.2 * (p.1 + lam * p.2) ≠ 0 ↔ lam ≠ 0 := by
  have h := pos hp
  have h' : p.2 ^ 2 + p.1 ^ 2 ≠ 0 := by rwa [add_comm]
  rw [kap hu h] at hz
  have hc : Real.cos (Real.log (p.1 ^ 2 + p.2 ^ 2) / 2) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'
  have hs : Real.sin (Real.log (p.1 ^ 2 + p.2 ^ 2) / 2) ≠ 0 := by
    intro hs
    have := Real.sin_sq_add_cos_sq (Real.log (p.1 ^ 2 + p.2 ^ 2) / 2)
    rw [hc, hs] at this
    norm_num at this
  have e1 : (fun s => confK u (s, p.2)) =ᶠ[nhds p.1] fun s => G (Real.log (s ^ 2 + p.2 ^ 2)) := by
    filter_upwards [ev h] with s hs using kap hu hs
  have e2 : (fun s => confK u (p.1, s)) =ᶠ[nhds p.2] fun s => G (Real.log (s ^ 2 + p.1 ^ 2)) := by
    filter_upwards [ev h'] with s hs
    rw [kap hu (show p.1 ^ 2 + s ^ 2 ≠ 0 by rwa [add_comm]), add_comm]
  rw [e1.deriv_eq, e2.deriv_eq, (d1 h (dG _ hc)).deriv,
    (d1 h' (dG _ (by rwa [add_comm (p.2 ^ 2)]))).deriv, add_comm (p.2 ^ 2)]
  rw [show ∀ S : ℝ, -S / 2 * (2 * p.1 / (p.1 ^ 2 + p.2 ^ 2)) * (-p.2 + lam * p.1) +
      -S / 2 * (2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) * (p.1 + lam * p.2) = -S * lam by
    intro S; field_simp; ring]
  simp [hs]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_275823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P Q p h
    unfold OMA.S_mo_275823.alphaForm OMA.S_mo_275823.betaForm
    refine ⟨div_self h, ?_, ?_, ?_⟩
    · rw [div_eq_zero_iff]; left; ring
    · rw [div_eq_zero_iff]; left; ring
    · rw [div_eq_one_iff_eq h]; ring
  · intro P Q a b γ t ha hb _ hg
    dsimp only
    rw [part2 ha hg, part2 hb hg]
    constructor <;> ring
  · intro p hp
    dsimp only
    refine ⟨(part3 p hp).1, (part3 p hp).2, ?_, ?_⟩
    · rw [ck (U := fun z => -(1 / 2 : ℝ) * z) (U1 := fun _ => -(1 / 2 : ℝ)) (U2 := fun _ => 0)
        (fun z => by simpa using (hasDerivAt_id z).const_mul (-(1 / 2 : ℝ)))
        (fun z => hasDerivAt_const _ _) (fun _ => rfl) (pos hp)]
      simp
    · intro r t hr
      have h1 : HasDerivAt (fun s => r * Real.cos s) (-(r * Real.sin t)) t := by
        simpa using (Real.hasDerivAt_cos t).const_mul r
      have h2 : HasDerivAt (fun s => r * Real.sin s) (r * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul r
      refine ⟨h1.prodMk h2, ?_⟩
      have e : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
      have e' : (-(r * Real.sin t)) ^ 2 + (r * Real.cos t) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
      rw [h1.deriv, h2.deriv, e, e',
        show 2 * (-(1 / 2 : ℝ) * Real.log (r ^ 2)) = -Real.log (r ^ 2) by ring,
        Real.exp_neg, Real.exp_log (by positivity)]
      exact inv_mul_cancel₀ (by positivity)
  · intro lam p hp
    have hl : ∀ q : ℝ × ℝ, Real.log (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) =
        Real.log (q.1 ^ 2 + q.2 ^ 2) / 2 := fun q => Real.log_sqrt (by positivity)
    dsimp only
    refine ⟨?_, part4 lam p hp (fun q => by rw [hl])⟩
    rw [kap (fun q => by rw [hl]) (pos hp), hl, G]
  · intro Φ γ T hT hp h
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => Φ (γ s)) (fun _ => 1) hT
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => h t ⟨ht.1.le, ht.2.le⟩)
    simp [hp] at hc
