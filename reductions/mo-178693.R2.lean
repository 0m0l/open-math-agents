import OMAStatements.S_mo_178693

-- Reduction mo-178693.R2 of Characterization of certain analytic vector fields on $S^{2}$
-- Credit: @AlAntonov
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Related homogeneous-model reduction: KHudali17, pull request 215143.

Exact algebraic realization reduces the problem to polynomial tangent models.
It suffices to find a polynomial model whose restriction has the antipodal
parity and invariant equator. Its coordinates can already be inhomogeneous.
Homogenization on the unit sphere preserves their values, and division of the
vertical component is then justified by homogeneity and polynomial evaluation
injectivity. The compactified vector field agrees with the model pointwise,
so its original flow and time changes carry over.
-/

namespace OMA.R_mo_178693_R2

open scoped InnerProductSpace BigOperators
open OMA.S_mo_178693 MvPolynomial

private theorem degree_of_support {p : (MvPolynomial (Fin 3) ℝ)} {d : ℕ} (h : p.IsHomogeneous d)
    {m : Fin 3 →₀ ℕ} (hm : m ∈ p.support) : m.degree = d := by
  by_contra hn
  exact (mem_support_iff.mp hm) (h.coeff_eq_zero hn)

theorem eval_scaled {p : (MvPolynomial (Fin 3) ℝ)} {d : ℕ} (h : p.IsHomogeneous d) (c : ℝ)
    (x : Fin 3 → ℝ) :
    eval (fun i => c * x i) p = c ^ d * eval x p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, degree_of_support h hm]
  ring

private theorem eval_scaled_euclid {p : (MvPolynomial (Fin 3) ℝ)} {d : ℕ} (h : p.IsHomogeneous d)
    (c : ℝ) (x : E) : eval (c • x : E) p = c ^ d * eval x p := by
  have he : (c • x).ofLp = fun i => c * x.ofLp i := by
    funext i
    rw [PiLp.smul_apply, smul_eq_mul]
  change eval (c • x).ofLp p = c ^ d * eval x.ofLp p
  rw [he]
  exact eval_scaled h c x.ofLp

/-- Homogeneity extends vanishing on the unit equator to its whole plane. -/
theorem vanishes_on_plane {p : (MvPolynomial (Fin 3) ℝ)} {d : ℕ} (h : p.IsHomogeneous d)
    (he : ∀ x ∈ sphere, x 2 = 0 → eval x p = 0)
    (x : E) (hx : x 2 = 0) : eval x p = 0 := by
  by_cases hx₀ : x = 0
  · let e : E := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
    have hes : e ∈ sphere := by
      change dist e 0 = 1
      rw [dist_zero_right, PiLp.norm_single]
      norm_num
    have he₂ : e 2 = 0 := by
      simp [e]
    have hscale := eval_scaled_euclid h 0 e
    simpa [hx₀, he e hes he₂] using hscale
  · let y : E := ‖x‖⁻¹ • x
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
    have hys : y ∈ sphere := by
      change dist y 0 = 1
      rw [dist_zero_right, show y = ‖x‖⁻¹ • x by rfl, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hy₂ : y 2 = 0 := by simp [y, PiLp.smul_apply, hx]
    have heq : ‖x‖ • y = x := by simp [y, smul_smul, hn.ne']
    have hscale := eval_scaled_euclid h ‖x‖ y
    simpa [heq, he y hys hy₂] using hscale

private theorem eval_update_of_missing_var {p : (MvPolynomial (Fin 3) ℝ)} {i : Fin 3}
    (h : ∀ m ∈ p.support, m i = 0) (x : Fin 3 → ℝ) :
    eval x p = eval (Function.update x i 0) p := by
  rw [eval_eq', eval_eq']
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hij : j = i
  · subst j
    rw [h m hm]
    simp
  · rw [Function.update_of_ne hij]

/-- A polynomial that vanishes on a coordinate plane is divisible by its
    coordinate, using the evaluation injectivity of real polynomials. -/
theorem X_dvd_of_zero_plane {p : (MvPolynomial (Fin 3) ℝ)} {i : Fin 3}
    (h : ∀ x : Fin 3 → ℝ, x i = 0 → eval x p = 0) : X i ∣ p := by
  apply X_dvd_iff_modMonomial_eq_zero.mpr
  let r := p.modMonomial (Finsupp.single i 1)
  change r = 0
  have hr : ∀ m ∈ r.support, m i = 0 := by
    intro m hm
    by_contra hmi
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr hmi)
    exact (mem_support_iff.mp hm) (coeff_modMonomial_of_le p hle)
  apply MvPolynomial.funext
  intro x
  rw [eval_update_of_missing_var hr x, map_zero]
  let y := Function.update x i 0
  have hy : y i = 0 := Function.update_self _ _ _
  have f := congrArg (eval y) (divMonomial_add_modMonomial_single p i)
  simpa only [map_add, map_mul, eval_X, hy, zero_mul, zero_add, h y hy] using f

private theorem homogeneous_quotient {p r : (MvPolynomial (Fin 3) ℝ)} {i : Fin 3} {d : ℕ}
    (hp : p.IsHomogeneous d) (hr : p = X i * r) : r.IsHomogeneous (d - 1) := by
  intro m hm
  have hs : Finsupp.single i 1 + m ∈ p.support := by
    rw [mem_support_iff, hr, coeff_X_mul]
    exact hm
  have hd := degree_of_support hp hs
  rw [map_add, Finsupp.degree_single] at hd
  change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) m = d - 1
  rw [← Finsupp.degree_eq_weight_one]
  omega

/-- A homogeneous tangent polynomial field whose equator is invariant is
    exactly the tangent projection of two homogeneous planar components. -/
theorem projection_of_homogeneous {c : Fin 3 → (MvPolynomial (Fin 3) ℝ)} {d : ℕ} (hd : 0 < d)
    (hc : ∀ i, (c i).IsHomogeneous d)
    (ht : ∀ x ∈ sphere, ⟪x, (WithLp.toLp 2 fun i => eval x (c i) : E)⟫_ℝ = 0)
    (he : ∀ x ∈ sphere, x 2 = 0 → eval x (c 2) = 0) :
    ∃ p q : (MvPolynomial (Fin 3) ℝ), p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      ∀ x ∈ sphere, compactified p q x = WithLp.toLp 2 (fun i => eval x (c i)) := by
  have hdiv : X (2 : Fin 3) ∣ c 2 := X_dvd_of_zero_plane fun x hx =>
    vanishes_on_plane (hc 2) he (WithLp.toLp 2 x) hx
  obtain ⟨r, hr⟩ := hdiv
  have hrh := homogeneous_quotient (hc 2) hr
  have hdegree : 1 + (d - 1) = d := by omega
  let p := c 0 - X 0 * r
  let q := c 1 - X 1 * r
  refine ⟨p, q, (hc 0).sub (hdegree ▸ (isHomogeneous_X ℝ (0 : Fin 3)).mul hrh),
    (hc 1).sub (hdegree ▸ (isHomogeneous_X ℝ (1 : Fin 3)).mul hrh), ?_⟩
  intro x hx
  let w : E := WithLp.toLp 2 fun i => eval x (c i)
  let v : E := WithLp.toLp 2 ![eval x p, eval x q, 0]
  have hw : v = w - eval x r • x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [v, w, p, PiLp.smul_apply, mul_comm]
    · simp [v, w, q, PiLp.smul_apply, mul_comm]
    · have h := congrArg (eval x) hr
      simp [v, w, PiLp.smul_apply, h, mul_comm]
  have hnorm : ‖x‖ = 1 := by
    change dist x 0 = 1 at hx
    simpa only [dist_zero_right] using hx
  have hi : ⟪x, v⟫_ℝ = -(eval x r) := by
    rw [hw, inner_sub_right, ht x hx, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm]
    ring
  change v - ⟪x, v⟫_ℝ • x = w
  rw [hi, hw, neg_smul]
  abel


private theorem sign_mod_two (n : ℕ) : (-1:ℝ)^n = (-1:ℝ)^(n%2) := by
  nth_rw 1 [← Nat.mod_add_div n 2]
  rw [pow_add, pow_mul]
  norm_num

/-- Homogenization keeps the restriction to the sphere when it has the
    specified antipodal parity. -/
theorem exists_homogeneous_on_sphere {d : ℕ} (p : (MvPolynomial (Fin 3) ℝ)) (hd : p.totalDegree ≤ d)
    (hpar : ∀ x ∈ sphere, eval (-x : E) p = (-1:ℝ)^d * eval x p) :
    ∃ q : (MvPolynomial (Fin 3) ℝ), q.IsHomogeneous d ∧ ∀ x ∈ sphere, eval x q = eval x p := by
  classical
  let radial : (MvPolynomial (Fin 3) ℝ) := ∑ i : Fin 3, (X i : (MvPolynomial (Fin 3) ℝ))^2
  have radial_homogeneous : radial.IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro i hi
    simpa only [one_mul] using (isHomogeneous_X ℝ i).pow 2
  have radial_eval {x : E} (hx : x ∈ sphere) : eval x radial = 1 := by
    have hn : ‖x‖ = 1 := by
      change dist x 0 = 1 at hx
      simpa only [dist_zero_right] using hx
    calc
      eval x radial = ‖x‖^2 := by
        simp only [radial, map_sum, map_pow, eval_X, EuclideanSpace.real_norm_sq_eq]
      _ = 1 := by rw [hn, one_pow]
  let candidate : (MvPolynomial (Fin 3) ℝ) := ∑ m ∈ p.support, if m.degree % 2 = d % 2 then
    monomial m (p.coeff m) * radial ^ ((d-m.degree)/2) else 0
  have hhom : candidate.IsHomogeneous d := by
    unfold candidate
    apply IsHomogeneous.sum
    intro m hm
    split_ifs with hpar
    · have hmle : m.degree ≤ d := (le_totalDegree hm).trans hd
      have hdeg : m.degree + 2*((d-m.degree)/2) = d := by omega
      have hp := (isHomogeneous_monomial (p.coeff m) (rfl : m.degree = m.degree)).mul
        (radial_homogeneous.pow ((d-m.degree)/2))
      rw [hdeg] at hp
      exact hp
    · exact isHomogeneous_zero (σ := Fin 3) (R := ℝ) d
  refine ⟨candidate, hhom, ?_⟩
  intro x hx
  let f (m : Fin 3 →₀ ℕ) := monomial m (p.coeff m)
  have he (y : E) : eval y p = ∑ m ∈ p.support, eval y (f m) := by
    simpa only [map_sum, f] using congrArg (eval y) p.as_sum
  have hq : eval x (candidate) =
      ∑ m ∈ p.support, if m.degree % 2 = d % 2 then eval x (f m) else 0 := by
    simp only [candidate, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    split_ifs <;> simp [f, radial_eval hx]
  have hsum : eval x p + (-1:ℝ)^d * eval (-x : E) p =
      2 * eval x (candidate) := by
    rw [he x, he (-x), hq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hneg : eval (-x : E) (f m) = (-1:ℝ)^m.degree * eval x (f m) := by
      simpa only [neg_one_smul] using
        eval_scaled_euclid (isHomogeneous_monomial (p.coeff m) rfl) (-1) x
    rw [hneg, sign_mod_two d, sign_mod_two m.degree]
    rcases Nat.mod_two_eq_zero_or_one d with hdp | hdp <;>
      rcases Nat.mod_two_eq_zero_or_one m.degree with hmp | hmp <;>
      simp [hdp, hmp] <;> ring
  have hsign : (-1:ℝ)^d * (-1:ℝ)^d = 1 := by rw [← mul_pow]; norm_num
  rw [hpar x hx, ← mul_assoc, hsign, one_mul] at hsum
  linarith

/-- Every polynomial tangent field with the required antipodal parity and
    invariant equator has an exact Poincaré representation on the sphere. -/
theorem projection_of_polynomial {c : Fin 3 → (MvPolynomial (Fin 3) ℝ)} {e : ℕ}
    (ht : ∀ x ∈ sphere, ⟪x, (WithLp.toLp 2 fun i => eval x (c i) : E)⟫_ℝ = 0)
    (he : ∀ x ∈ sphere, x 2 = 0 → eval x (c 2) = 0)
    (hs : ∀ i x, x ∈ sphere → eval (-x : E) (c i) = (-1:ℝ)^e * eval x (c i)) :
    ∃ (d : ℕ) (p q : (MvPolynomial (Fin 3) ℝ)), p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      ∀ x ∈ sphere, compactified p q x = WithLp.toLp 2 (fun i => eval x (c i)) := by
  classical
  let D := ∑ i : Fin 3, (c i).totalDegree
  let d := 2*(D+1) + e%2
  have hd : 0 < d := by dsimp [d]; omega
  have hmod : d % 2 = e % 2 := by dsimp [d]; omega
  have hdg (i : Fin 3) : (c i).totalDegree ≤ d := by
    have hle : (c i).totalDegree ≤ D :=
      Finset.single_le_sum (f := fun j => (c j).totalDegree)
        (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
    dsimp [d]
    omega
  have hc' (i : Fin 3) := exists_homogeneous_on_sphere (c i) (hdg i)
    (fun x hx => by rw [hs i x hx, sign_mod_two d, hmod, ← sign_mod_two e])
  choose f hfh hf using hc'
  have heq (x : E) (hx : x ∈ sphere) :
      (WithLp.toLp 2 (fun i => eval x (f i)) : E) =
        WithLp.toLp 2 (fun i => eval x (c i)) := by
    apply PiLp.ext
    intro i
    exact hf i x hx
  obtain ⟨p,q,hp,hq,hproj⟩ :=
    projection_of_homogeneous hd hfh (fun x hx => heq x hx ▸ ht x hx)
      (fun x hx hx₂ => (hf 2 x hx).trans (he x hx hx₂))
  exact ⟨d,p,q,hp,hq,fun x hx => (hproj x hx).trans (heq x hx)⟩


private theorem eval_zero_on_equator_of_no_coeff {p : (MvPolynomial (Fin 3) ℝ)}
    (h : ∀ m : Fin 3 →₀ ℕ, m 2 = 0 → p.coeff m = 0)
    {x : E} (hx : x 2 = 0) : eval x p = 0 := by
  rw [eval_eq']
  apply Finset.sum_eq_zero
  intro m hm
  by_cases hm₂ : m 2 = 0
  · rw [h m hm₂, zero_mul]
  · have hprod : ∏ i : Fin 3, x i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (by rw [hx, zero_pow hm₂])
    rw [hprod, mul_zero]

/-- A nonzero equator value forces a nonzero leading planar coefficient. -/
private theorem planar_leading_coeff {p q : (MvPolynomial (Fin 3) ℝ)} {x : E}
    (hx₂ : x 2 = 0) (hxnon : compactified p q x ≠ 0) :
    ∃ m : Fin 3 →₀ ℕ, m 2 = 0 ∧ (p.coeff m ≠ 0 ∨ q.coeff m ≠ 0) := by
  by_contra! hn
  have hp := eval_zero_on_equator_of_no_coeff (fun m hm => (hn m hm).1) hx₂
  have hq := eval_zero_on_equator_of_no_coeff (fun m hm => (hn m hm).2) hx₂
  have hz : (WithLp.toLp 2 ![(0:ℝ), 0, 0] : E) = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  exact hxnon (by simp [compactified, hp, hq, hz])

theorem generatesFlow_congr {Y Z : E → E} {φ : ℝ → E → E}
    (heq : ∀ x ∈ sphere, Y x = Z x) (hφ : GeneratesFlow Y φ) :
    GeneratesFlow Z φ := by
  intro x hx
  obtain ⟨h0,ht⟩ := hφ x hx
  refine ⟨h0, fun t => ?_⟩
  obtain ⟨hmem,hderiv⟩ := ht t
  exact ⟨hmem, heq _ hmem ▸ hderiv⟩

def H1 : Prop :=
  ∀ (X : E → E), AnalyticOnNhd ℝ X sphere →
    (∀ x ∈ sphere, ⟪x, X x⟫_ℝ = 0) →
    {x | x ∈ sphere ∧ X x = 0}.Finite →
    (∀ x ∈ sphere, x 2 = 0 → X x 2 = 0) →
    (∀ x ∈ sphere, X (-x) = -X x) →
    ∃ (c : Fin 3 → MvPolynomial (Fin 3) ℝ) (e : ℕ),
      let Y : E → E := fun x => WithLp.toLp 2 (fun i => eval x (c i))
      (∀ x ∈ sphere, ⟪x, Y x⟫_ℝ = 0) ∧
      (∀ x ∈ sphere, x 2 = 0 → Y x 2 = 0) ∧
      (∀ i x, x ∈ sphere → eval (-x : E) (c i) = (-1 : ℝ)^e * eval x (c i)) ∧
      (∃ x ∈ sphere, x 2 = 0 ∧ Y x ≠ 0) ∧
      ∃ (φ ψ : ℝ → E → E), GeneratesFlow X φ ∧ GeneratesFlow Y ψ ∧
        ∃ h : sphere ≃ₜ sphere,
          ∀ x : sphere, ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧
            ∀ t : ℝ, ∃ ht : φ t (x : E) ∈ sphere,
              (h ⟨φ t (x : E), ht⟩ : E) = ψ (θ t) (h x : E)

def H2 : Prop :=
  ∀ (X : E → E), AnalyticOnNhd ℝ X sphere →
    (∀ x ∈ sphere, ⟪x, X x⟫_ℝ = 0) →
    {x | x ∈ sphere ∧ X x = 0}.Finite →
    (∀ x ∈ sphere, x 2 = 0 → X x 2 = 0) →
    (∀ x ∈ sphere, X (-x) = X x) →
    ∃ (c : Fin 3 → MvPolynomial (Fin 3) ℝ) (e : ℕ),
      let Y : E → E := fun x => WithLp.toLp 2 (fun i => eval x (c i))
      (∀ x ∈ sphere, ⟪x, Y x⟫_ℝ = 0) ∧
      (∀ x ∈ sphere, x 2 = 0 → Y x 2 = 0) ∧
      (∀ i x, x ∈ sphere → eval (-x : E) (c i) = (-1 : ℝ)^e * eval x (c i)) ∧
      (∃ x ∈ sphere, x 2 = 0 ∧ Y x ≠ 0) ∧
      ∃ (φ ψ : ℝ → E → E), GeneratesFlow X φ ∧ GeneratesFlow Y ψ ∧
        ∃ h : sphere ≃ₜ sphere,
          ∀ x : sphere, ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧
            ∀ t : ℝ, ∃ ht : φ t (x : E) ∈ sphere,
              (h ⟨φ t (x : E), ht⟩ : E) = ψ (θ t) (h x : E)

theorem main : H1 → H2 → type_of% @OMA.S_mo_178693.main := by
  intro odd even Y han ht hfin he hsym
  rcases hsym with hsym | hsym
  all_goals
    first | have hex := odd Y han ht hfin he hsym | have hex := even Y han ht hfin he hsym
    obtain ⟨c,e,hT,hE,hSym,hN,φ,ψ,hφ,hψ,h,hh⟩ := hex
    obtain ⟨d,p,q,hp,hq,hproj⟩ :=
      projection_of_polynomial hT (fun x hx hz => hE x hx hz) hSym
    obtain ⟨x,hx,hx₂,hxnon⟩ := hN
    have hne : compactified p q x ≠ 0 := by
      rw [hproj x hx]
      exact hxnon
    exact ⟨d,p,q,hp,hq,planar_leading_coeff hx₂ hne,φ,ψ,hφ,
      generatesFlow_congr (fun w hw => (hproj w hw).symm) hψ,h,hh⟩

end OMA.R_mo_178693_R2
