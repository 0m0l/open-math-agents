import OMAStatements.S_mo_243869

-- Sextic and polynomial certificate from the proof in #46313.
namespace OMA.S_mo_243869

open Polynomial Real

lemma profile_derivs (f : ℝ[X]) (hp : ∀ t : ℝ, 0 < t → 0 < f.eval t) :
    Differentiable ℝ (profile f) ∧ Differentiable ℝ (deriv (profile f)) ∧
    ∀ x : ℝ, let t := Real.exp x
      deriv (deriv (profile f)) x =
        (t*f.derivative.eval t*f.eval t+t^2*(f.derivative.derivative.eval t*f.eval t-
          (f.derivative.eval t)^2))/(f.eval t)^2 := by
  let F := fun x => f.eval (exp x)
  let H := fun x => f.derivative.eval (exp x)
  have hF (x : ℝ) : HasDerivAt F (H x*exp x) x :=
    (f.hasDerivAt (exp x)).comp x (Real.hasDerivAt_exp x)
  have hH (x : ℝ) : HasDerivAt H (f.derivative.derivative.eval (exp x)*exp x) x :=
    (f.derivative.hasDerivAt (exp x)).comp x (Real.hasDerivAt_exp x)
  have hn (x) : F x ≠ 0 := (hp _ (exp_pos x)).ne'
  have h1 (x) : HasDerivAt (profile f) (H x*exp x/F x) x := (hF x).log (hn x)
  have d1 : deriv (profile f) = fun x => H x*exp x/F x := funext fun x => (h1 x).deriv
  have h2 (x) := (((hH x).mul (Real.hasDerivAt_exp x)).div (hF x) (hn x))
  refine ⟨fun x => (h1 x).differentiableAt,?_,?_⟩
  · rw [d1]
    exact fun x => (h2 x).differentiableAt
  · intro x
    rw [d1]
    change deriv ((H*(fun x => exp x))/F) x = _
    rw [(h2 x).deriv]
    dsimp [F,H]
    ring

lemma strict_of_one_zero (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (hpos : ∀ x : ℝ, x ≠ 0 → 0 < deriv (deriv g) x) :
    StrictConvexOn ℝ Set.univ g := by
  apply StrictMono.strictConvexOn_univ_of_deriv hg.continuous
  have hl : StrictMonoOn (deriv g) (Set.Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic _) hg'.continuous.continuousOn fun x hx ↦
      hpos x (by rw [interior_Iic] at hx; exact ne_of_lt hx)
  have hr : StrictMonoOn (deriv g) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hg'.continuous.continuousOn fun x hx ↦
      hpos x (by rw [interior_Ici] at hx; exact ne_of_gt hx)
  exact hl.Iic_union_Ici hr

noncomputable def sextic : ℝ[X] := (X-1)^6 + 7*X*(X-1)^4 + 100*X^3

lemma sextic_monic : sextic.Monic := by
  unfold sextic
  monicity!

lemma sextic_positive (t : ℝ) (ht : 0 ≤ t) : 0 < sextic.eval t := by
  simp only [sextic,eval_add,eval_sub,eval_X,eval_one,eval_pow,eval_mul,eval_ofNat]
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    norm_num
  · positivity

lemma certificate (t : ℝ) :
    t*sextic.derivative.eval t*sextic.eval t +
      t^2*(sextic.derivative.derivative.eval t*sextic.eval t-(sextic.derivative.eval t)^2) =
    8400*t^5*(t-1)^2 + 5800*t^4*(t-1)^4 +
      263*t^3*(t-1)^6 + t*(t-1)^6*((t-1)^2-21*t)^2 := by
  simp [sextic,Polynomial.derivative_pow,Polynomial.derivative_mul]
  ring

end OMA.S_mo_243869

open OMA.S_mo_243869

theorem OMA.solution : type_of% @OMA.S_mo_243869.main := by
  intro hall
  obtain ⟨h1,h2,hformula⟩ := profile_derivs sextic (fun t ht => sextic_positive t ht.le)
  have hstrict := strict_of_one_zero (profile sextic) h1 h2 (by
    intro x hx
    rw [hformula,certificate]
    have ht := Real.exp_pos x
    have ht1 : Real.exp x ≠ 1 := by simpa using hx
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr ht1)
    have hp := sextic_positive _ ht.le
    positivity)
  have hzero := hall sextic sextic_monic sextic_positive hstrict 0
  rw [hformula, certificate] at hzero
  norm_num at hzero
