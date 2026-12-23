import OMAStatements.S_mo_334363

open OMA.S_mo_334363

namespace OMA.P_mo_334363

theorem hd (x : ℝ) : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
  convert! (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2) using 1 <;> try simp [id_eq] <;> ring

theorem hp (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t ^ 2)^2) (4*x*(1+x^2)) x := by
  convert! (hd x).pow 2 using 1 <;> try simp [id_eq] <;> ring

theorem hq (x : ℝ) :
    HasDerivAt (fun t : ℝ => 4*t*(1+t^2)) (4*(1+3*x^2)) x := by
  convert! ((hasDerivAt_id x).const_mul 4).mul (hd x) using 1 <;> try simp [id_eq] <;> ring

theorem affine_aux (g : ℝ → ℝ) (h : Differentiable ℝ g)
    (h' : Differentiable ℝ (deriv g)) :
    (∀ x, deriv (deriv g) x = 0) ↔ ∃ A B : ℝ, ∀ x, g x = A*x+B := by
  constructor
  · intro hz
    have hc (x : ℝ) : deriv g x = deriv g 0 := is_const_of_deriv_eq_zero h' hz x 0
    have hs (x : ℝ) : HasDerivAt (fun t => g t - deriv g 0 * t) 0 x := by
      convert! (h x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv g 0)) using 1 <;> simp [hc x]
    have he (x : ℝ) := is_const_of_deriv_eq_zero
      (fun x => (hs x).differentiableAt) (fun x => (hs x).deriv) x 0
    refine ⟨deriv g 0, g 0, fun x => ?_⟩
    have hx := he x
    change g x - deriv g 0 * x = g 0 - deriv g 0 * 0 at hx
    linarith
  · rintro ⟨A,B,hAB⟩ x
    have he : g = fun t => A*t+B := funext hAB
    have hh : deriv g = fun _ => A := by
      rw [he]
      funext t
      simpa using (((hasDerivAt_id t).const_mul A).add (hasDerivAt_const t B)).deriv
    rw [hh]
    simp

theorem ode (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) :
    (∀ η, L f η = 0) ↔
      ∃ A B : ℝ, ∀ η, iteratedDeriv 2 f η = (A*η+B)/(1+η^2)^2 := by
  let g (x : ℝ) := (1+x^2)^2 * iteratedDeriv 2 f x
  let k (x : ℝ) := 4*x*(1+x^2)*iteratedDeriv 2 f x + (1+x^2)^2*iteratedDeriv 3 f x
  have h2 := hf.differentiable_iteratedDeriv 2 (by norm_num)
  have h3 := hf.differentiable_iteratedDeriv 3 (by norm_num)
  have h2d (x : ℝ) : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (h2 x).hasDerivAt
  have h3d (x : ℝ) : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f x) x := by
    rw [iteratedDeriv_succ (n := 3)]
    exact (h3 x).hasDerivAt
  have hg (x : ℝ) : HasDerivAt g (k x) x := by
    convert! (hp x).mul (h2d x) using 1 <;> try rfl <;> try simp [g,k] <;> ring
  have hk (x : ℝ) : HasDerivAt k (L f x) x := by
    convert! ((hq x).mul (h2d x)).add ((hp x).mul (h3d x)) using 1
    unfold L
    ring
  have hek : deriv g = k := funext fun x => (hg x).deriv
  have hgg : Differentiable ℝ g := fun x => (hg x).differentiableAt
  have hkk : Differentiable ℝ (deriv g) := hek.symm ▸ (fun x => (hk x).differentiableAt)
  have hL (x : ℝ) : deriv (deriv g) x = L f x := by rw [hek, (hk x).deriv]
  calc
    (∀ η, L f η = 0) ↔ (∀ η, deriv (deriv g) η = 0) := by simp [hL]
    _ ↔ ∃ A B : ℝ, ∀ η, g η = A*η+B := affine_aux g hgg hkk
    _ ↔ _ := by
      constructor <;> rintro ⟨A,B,hAB⟩ <;> refine ⟨A,B,fun x => ?_⟩
      · apply (eq_div_iff (by positivity : (1+x^2)^2 ≠ 0)).2
        simpa [g, mul_comm] using hAB x
      · dsimp [g]
        rw [hAB x]
        have hn : (1+x^2)^2 ≠ 0 := by positivity
        field_simp

theorem f1d (x : ℝ) : HasDerivAt
    (fun t : ℝ => 2 / Real.pi * (Real.arctan t + t/(1+t^2)))
    ((4/Real.pi)/(1+x^2)^2) x := by
  have hn : (1+x^2) ≠ 0 := by positivity
  have h := ((Real.hasDerivAt_arctan x).add ((hasDerivAt_id x).div (hd x) hn)).const_mul (2/Real.pi)
  have hpi := Real.pi_ne_zero
  convert! h using 1 <;> try rfl
  simp only [id_eq]
  field_simp
  <;> ring

theorem f1dd (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => 2/Real.pi * (Real.arctan t + t/(1+t^2))) x =
      -(16/Real.pi)*x/(1+x^2)^3 := by
  rw [iteratedDeriv_succ (n := 1)]
  have h : iteratedDeriv 1 (fun t : ℝ => 2/Real.pi * (Real.arctan t + t/(1+t^2))) =
      fun t => (4/Real.pi)/(1+t^2)^2 := by
    funext t
    simpa using (f1d t).deriv
  rw [h]
  have hn : (1+x^2)^2 ≠ 0 := by positivity
  have hh := ((hasDerivAt_const x (4/Real.pi)).fun_div (hp x) hn).deriv
  rw [hh]
  have hpi := Real.pi_ne_zero
  field_simp
  <;> ring

end OMA.P_mo_334363

open OMA.P_mo_334363

theorem OMA.solution : type_of% @OMA.S_mo_334363.main := by
  constructor
  · exact ode
  · intro h
    have hf : ContDiff ℝ 4 (fun t : ℝ => 2/Real.pi * (Real.arctan t + t/(1+t^2))) := by
      have hdiv : ContDiff ℝ 4 (fun t : ℝ => t/(1+t^2)) :=
        contDiff_id.div (by fun_prop) (fun x => by positivity)
      exact contDiff_const.mul (Real.contDiff_arctan.add hdiv)
    obtain ⟨A,B,hAB⟩ := (ode _ hf).mp h
    have h0 := hAB 0
    have h1 := hAB 1
    have h2 := hAB 2
    rw [f1dd] at h0 h1 h2
    norm_num at h0 h1 h2
    have hp := Real.pi_pos
    field_simp at h1 h2
    nlinarith
