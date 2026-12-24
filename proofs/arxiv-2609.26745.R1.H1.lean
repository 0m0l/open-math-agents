import OMAReductions.R_arxiv_2609_26745_R1

-- Credit: @dynamicwebpaige

open OMA.S_arxiv_2609_26745

section Helpers

/-! ### Coordinate and derivative utilities for `Ambient = EuclideanSpace ℝ (Fin 4)` -/

private lemma vec4_0 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl
private lemma vec4_1 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl
private lemma vec4_2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
private lemma vec4_3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

private lemma ambient_ext {x y : Ambient}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma dot_eq (x y : Ambient) :
    dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  unfold dot
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq (x : Ambient) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have h := dot_eq x x
  unfold dot at h
  rw [h]
  ring

private lemma norm_eq_one_iff (x : Ambient) :
    ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  constructor
  · intro h
    rw [← norm_sq_eq, h, one_pow]
  · intro h
    have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq, h, one_pow]
    nlinarith [norm_nonneg x]

private lemma hasDerivAt_ambient_iff {g : ℝ → Ambient} {v : Ambient} {t : ℝ} :
    HasDerivAt g v t ↔
      HasDerivAt (fun s => g s 0) (v 0) t ∧
      HasDerivAt (fun s => g s 1) (v 1) t ∧
      HasDerivAt (fun s => g s 2) (v 2) t ∧
      HasDerivAt (fun s => g s 3) (v 3) t := by
  let e : Ambient ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  constructor
  · intro hg
    have hpi : HasDerivAt (fun s => e (g s)) (e v) t := e.hasFDerivAt.comp_hasDerivAt t hg
    have hall : ∀ i : Fin 4, HasDerivAt (fun s => g s i) (v i) t :=
      fun i => (hasDerivAt_pi.mp hpi) i
    exact ⟨hall 0, hall 1, hall 2, hall 3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    have hall : ∀ i : Fin 4, HasDerivAt (fun s => e (g s) i) (e v i) t := by
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hpi : HasDerivAt (fun s => e (g s)) (e v) t := hasDerivAt_pi.mpr hall
    have hcomp : HasDerivAt (fun s => e.symm (e (g s))) (e.symm (e v)) t :=
      e.symm.hasFDerivAt.comp_hasDerivAt t hpi
    have hfun : (fun s => e.symm (e (g s))) = g := funext fun s => e.symm_apply_apply (g s)
    rw [hfun, e.symm_apply_apply] at hcomp
    exact hcomp

private lemma hasDerivAt_coord {g : ℝ → Ambient} {v : Ambient} {t : ℝ}
    (hg : HasDerivAt g v t) (i : Fin 4) :
    HasDerivAt (fun s => g s i) (v i) t := by
  rcases hasDerivAt_ambient_iff.mp hg with ⟨h0, h1, h2, h3⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma contDiff_ambient_iff {n : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → Ambient} :
    ContDiff ℝ n g ↔ ∀ i : Fin 4, ContDiff ℝ n (fun x => g x i) := by
  let e : Ambient ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  constructor
  · intro hg i
    have hpi : ContDiff ℝ n (fun x => e (g x)) := e.contDiff.comp hg
    exact (contDiff_pi.mp hpi) i
  · intro hall
    have hpi : ContDiff ℝ n (fun x => e (g x)) := contDiff_pi.mpr hall
    have hcomp : ContDiff ℝ n (fun x => e.symm (e (g x))) := e.symm.contDiff.comp hpi
    have hfun : (fun x => e.symm (e (g x))) = g := funext fun x => e.symm_apply_apply (g x)
    rwa [hfun] at hcomp

private lemma contDiff_two_deriv {γ : ℝ → Ambient} (hγ : ContDiff ℝ 2 γ) :
    ContDiff ℝ 1 (deriv γ) :=
  (contDiff_succ_iff_deriv.mp hγ).2.2

private lemma contDiff_one_continuous_deriv {γ : ℝ → Ambient} (hγ : ContDiff ℝ 1 γ) :
    Continuous (deriv γ) :=
  (contDiff_one_iff_deriv.mp hγ).2

/-! ### Block-diagonal `S^1`-rotation and its infinitesimal generator -/

private noncomputable def rot (m k : ℤ) (u : ℝ) (x : Ambient) : Ambient :=
  WithLp.toLp 2 ![
    Real.cos ((m : ℝ) * u) * x 0 - Real.sin ((m : ℝ) * u) * x 1,
    Real.sin ((m : ℝ) * u) * x 0 + Real.cos ((m : ℝ) * u) * x 1,
    Real.cos ((k : ℝ) * u) * x 2 - Real.sin ((k : ℝ) * u) * x 3,
    Real.sin ((k : ℝ) * u) * x 2 + Real.cos ((k : ℝ) * u) * x 3]

private noncomputable def Jrot (m k : ℤ) (x : Ambient) : Ambient :=
  WithLp.toLp 2 ![-(m : ℝ) * x 1, (m : ℝ) * x 0, -(k : ℝ) * x 3, (k : ℝ) * x 2]

private lemma rot_apply_0 (m k : ℤ) (u : ℝ) (x : Ambient) :
    rot m k u x 0 = Real.cos ((m : ℝ) * u) * x 0 - Real.sin ((m : ℝ) * u) * x 1 := rfl

private lemma rot_apply_1 (m k : ℤ) (u : ℝ) (x : Ambient) :
    rot m k u x 1 = Real.sin ((m : ℝ) * u) * x 0 + Real.cos ((m : ℝ) * u) * x 1 := rfl

private lemma rot_apply_2 (m k : ℤ) (u : ℝ) (x : Ambient) :
    rot m k u x 2 = Real.cos ((k : ℝ) * u) * x 2 - Real.sin ((k : ℝ) * u) * x 3 := rfl

private lemma rot_apply_3 (m k : ℤ) (u : ℝ) (x : Ambient) :
    rot m k u x 3 = Real.sin ((k : ℝ) * u) * x 2 + Real.cos ((k : ℝ) * u) * x 3 := rfl

private lemma Jrot_apply_0 (m k : ℤ) (x : Ambient) : Jrot m k x 0 = -(m : ℝ) * x 1 := rfl
private lemma Jrot_apply_1 (m k : ℤ) (x : Ambient) : Jrot m k x 1 = (m : ℝ) * x 0 := rfl
private lemma Jrot_apply_2 (m k : ℤ) (x : Ambient) : Jrot m k x 2 = -(k : ℝ) * x 3 := rfl
private lemma Jrot_apply_3 (m k : ℤ) (x : Ambient) : Jrot m k x 3 = (k : ℝ) * x 2 := rfl

private lemma rot_zero_angle (m k : ℤ) (x : Ambient) : rot m k 0 x = x := by
  apply ambient_ext <;> simp [rot]

private lemma rot_zero_vec (m k : ℤ) (u : ℝ) : rot m k u 0 = 0 := by
  apply ambient_ext <;> simp [rot]

private lemma rot_add (m k : ℤ) (u : ℝ) (x y : Ambient) :
    rot m k u (x + y) = rot m k u x + rot m k u y := by
  apply ambient_ext <;> simp [rot] <;> ring

private lemma rot_sub (m k : ℤ) (u : ℝ) (x y : Ambient) :
    rot m k u (x - y) = rot m k u x - rot m k u y := by
  apply ambient_ext <;> simp [rot] <;> ring

private lemma rot_smul (m k : ℤ) (u c : ℝ) (x : Ambient) :
    rot m k u (c • x) = c • rot m k u x := by
  apply ambient_ext <;> simp [rot] <;> ring

private lemma dot_rot (m k : ℤ) (u : ℝ) (x y : Ambient) :
    dot (rot m k u x) (rot m k u y) = dot x y := by
  rw [dot_eq, dot_eq, rot_apply_0, rot_apply_1, rot_apply_2, rot_apply_3,
    rot_apply_0, rot_apply_1, rot_apply_2, rot_apply_3]
  have hm := Real.sin_sq_add_cos_sq ((m : ℝ) * u)
  have hk := Real.sin_sq_add_cos_sq ((k : ℝ) * u)
  linear_combination (x 0 * y 0 + x 1 * y 1) * hm + (x 2 * y 2 + x 3 * y 3) * hk

private lemma norm_rot (m k : ℤ) (u : ℝ) (x : Ambient) :
    ‖rot m k u x‖ = ‖x‖ := by
  have hsq : ‖rot m k u x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact dot_rot m k u x x
  nlinarith [norm_nonneg (rot m k u x), norm_nonneg x]

private lemma hasDerivAt_cos_mul (c u : ℝ) :
    HasDerivAt (fun t => Real.cos (c * t)) (-c * Real.sin (c * u)) u := by
  have h1 : HasDerivAt (fun t => c * t) c u := by
    simpa using (hasDerivAt_id u).const_mul c
  have h2 := (Real.hasDerivAt_cos (c * u)).comp u h1
  rw [show -Real.sin (c * u) * c = -c * Real.sin (c * u) by ring] at h2
  exact h2

private lemma hasDerivAt_sin_mul (c u : ℝ) :
    HasDerivAt (fun t => Real.sin (c * t)) (c * Real.cos (c * u)) u := by
  have h1 : HasDerivAt (fun t => c * t) c u := by
    simpa using (hasDerivAt_id u).const_mul c
  have h2 := (Real.hasDerivAt_sin (c * u)).comp u h1
  rw [show Real.cos (c * u) * c = c * Real.cos (c * u) by ring] at h2
  exact h2

private lemma hasDerivAt_rot_u (m k : ℤ) (u : ℝ) (x : Ambient) :
    HasDerivAt (fun t => rot m k t x) (rot m k u (Jrot m k x)) u := by
  rw [hasDerivAt_ambient_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rot_apply_0, Jrot_apply_0, Jrot_apply_1]
    have h := ((hasDerivAt_cos_mul (m : ℝ) u).mul_const (x 0)).sub
      ((hasDerivAt_sin_mul (m : ℝ) u).mul_const (x 1))
    rw [show -(m : ℝ) * Real.sin ((m : ℝ) * u) * x 0 - (m : ℝ) * Real.cos ((m : ℝ) * u) * x 1 =
        Real.cos ((m : ℝ) * u) * (-(m : ℝ) * x 1) -
        Real.sin ((m : ℝ) * u) * ((m : ℝ) * x 0) by ring] at h
    exact h
  · simp only [rot_apply_1, Jrot_apply_0, Jrot_apply_1]
    have h := ((hasDerivAt_sin_mul (m : ℝ) u).mul_const (x 0)).add
      ((hasDerivAt_cos_mul (m : ℝ) u).mul_const (x 1))
    rw [show (m : ℝ) * Real.cos ((m : ℝ) * u) * x 0 + -(m : ℝ) * Real.sin ((m : ℝ) * u) * x 1 =
        Real.sin ((m : ℝ) * u) * (-(m : ℝ) * x 1) +
        Real.cos ((m : ℝ) * u) * ((m : ℝ) * x 0) by ring] at h
    exact h
  · simp only [rot_apply_2, Jrot_apply_2, Jrot_apply_3]
    have h := ((hasDerivAt_cos_mul (k : ℝ) u).mul_const (x 2)).sub
      ((hasDerivAt_sin_mul (k : ℝ) u).mul_const (x 3))
    rw [show -(k : ℝ) * Real.sin ((k : ℝ) * u) * x 2 - (k : ℝ) * Real.cos ((k : ℝ) * u) * x 3 =
        Real.cos ((k : ℝ) * u) * (-(k : ℝ) * x 3) -
        Real.sin ((k : ℝ) * u) * ((k : ℝ) * x 2) by ring] at h
    exact h
  · simp only [rot_apply_3, Jrot_apply_2, Jrot_apply_3]
    have h := ((hasDerivAt_sin_mul (k : ℝ) u).mul_const (x 2)).add
      ((hasDerivAt_cos_mul (k : ℝ) u).mul_const (x 3))
    rw [show (k : ℝ) * Real.cos ((k : ℝ) * u) * x 2 + -(k : ℝ) * Real.sin ((k : ℝ) * u) * x 3 =
        Real.sin ((k : ℝ) * u) * (-(k : ℝ) * x 3) +
        Real.cos ((k : ℝ) * u) * ((k : ℝ) * x 2) by ring] at h
    exact h

private lemma hasDerivAt_rot_v (m k : ℤ) (u v : ℝ) {g : ℝ → Ambient} {g' : Ambient}
    (hg : HasDerivAt g g' v) :
    HasDerivAt (fun s => rot m k u (g s)) (rot m k u g') v := by
  rcases hasDerivAt_ambient_iff.mp hg with ⟨h0, h1, h2, h3⟩
  rw [hasDerivAt_ambient_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rot_apply_0]
    exact (h0.const_mul _).sub (h1.const_mul _)
  · simp only [rot_apply_1]
    exact (h0.const_mul _).add (h1.const_mul _)
  · simp only [rot_apply_2]
    exact (h2.const_mul _).sub (h3.const_mul _)
  · simp only [rot_apply_3]
    exact (h2.const_mul _).add (h3.const_mul _)

private lemma hasDerivAt_Jrot (m k : ℤ) (v : ℝ) {g : ℝ → Ambient} {g' : Ambient}
    (hg : HasDerivAt g g' v) :
    HasDerivAt (fun s => Jrot m k (g s)) (Jrot m k g') v := by
  rcases hasDerivAt_ambient_iff.mp hg with ⟨h0, h1, h2, h3⟩
  rw [hasDerivAt_ambient_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Jrot_apply_0]
    exact h1.const_mul (-(m : ℝ))
  · simp only [Jrot_apply_1]
    exact h0.const_mul (m : ℝ)
  · simp only [Jrot_apply_2]
    exact h3.const_mul (-(k : ℝ))
  · simp only [Jrot_apply_3]
    exact h2.const_mul (k : ℝ)

/-! ### Derivatives, metric determinant, and mean curvature of `S^1`-equivariant lifts -/

private lemma equivariant_eq_rot {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (heq : ∀ u v : ℝ,
      f u v 0 = Real.cos ((m : ℝ) * u) * γ v 0 - Real.sin ((m : ℝ) * u) * γ v 1 ∧
      f u v 1 = Real.sin ((m : ℝ) * u) * γ v 0 + Real.cos ((m : ℝ) * u) * γ v 1 ∧
      f u v 2 = Real.cos ((k : ℝ) * u) * γ v 2 - Real.sin ((k : ℝ) * u) * γ v 3 ∧
      f u v 3 = Real.sin ((k : ℝ) * u) * γ v 2 + Real.cos ((k : ℝ) * u) * γ v 3) :
    ∀ u v : ℝ, f u v = rot m k u (γ v) := by
  intro u v
  rcases heq u v with ⟨h0, h1, h2, h3⟩
  exact ambient_ext h0 h1 h2 h3

private lemma equivariant_du {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v)) (u v : ℝ) :
    du f u v = rot m k u (Jrot m k (γ v)) := by
  unfold du
  have hfun : (fun t => f t v) = (fun t => rot m k t (γ v)) := funext fun t => hf t v
  rw [hfun]
  exact (hasDerivAt_rot_u m k u (γ v)).deriv

private lemma equivariant_dv {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ) (u v : ℝ) :
    dv f u v = rot m k u (deriv γ v) := by
  unfold dv
  have hfun : f u = (fun s => rot m k u (γ s)) := funext fun s => hf u s
  rw [hfun]
  have hd : HasDerivAt γ (deriv γ v) v :=
    (hγ.differentiable (by norm_num) v).hasDerivAt
  exact (hasDerivAt_rot_v m k u v hd).deriv

private lemma equivariant_uu {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v)) (u v : ℝ) :
    deriv (fun t => du f t v) u = rot m k u (Jrot m k (Jrot m k (γ v))) := by
  have hfun : (fun t => du f t v) = (fun t => rot m k t (Jrot m k (γ v))) :=
    funext fun t => equivariant_du hf t v
  rw [hfun]
  exact (hasDerivAt_rot_u m k u (Jrot m k (γ v))).deriv

private lemma equivariant_uv {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ) (u v : ℝ) :
    deriv (du f u) v = rot m k u (Jrot m k (deriv γ v)) := by
  have hfun : du f u = (fun s => rot m k u (Jrot m k (γ s))) :=
    funext fun s => equivariant_du hf u s
  rw [hfun]
  have hd : HasDerivAt γ (deriv γ v) v :=
    (hγ.differentiable (by norm_num) v).hasDerivAt
  exact (hasDerivAt_rot_v m k u v (hasDerivAt_Jrot m k v hd)).deriv

private lemma equivariant_vv {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ) (u v : ℝ) :
    deriv (dv f u) v = rot m k u (deriv (deriv γ) v) := by
  have hfun : dv f u = (fun s => rot m k u (deriv γ s)) :=
    funext fun s => equivariant_dv hf hγ u s
  rw [hfun]
  have hγ1 : ContDiff ℝ 1 (deriv γ) := contDiff_two_deriv hγ
  have hd : HasDerivAt (deriv γ) (deriv (deriv γ) v) v :=
    (hγ1.differentiable (by norm_num) v).hasDerivAt
  exact (hasDerivAt_rot_v m k u v hd).deriv

private lemma equivariant_metricDet {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ) (u v : ℝ) :
    metricDet f u v = metricDet f 0 v := by
  unfold metricDet
  dsimp only
  rw [equivariant_du hf u v, equivariant_dv hf hγ u v,
    equivariant_du hf 0 v, equivariant_dv hf hγ 0 v,
    rot_zero_angle, rot_zero_angle, dot_rot, dot_rot, dot_rot]

private lemma equivariant_meanCurvature {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ) (u v : ℝ) :
    meanCurvature f u v = rot m k u (meanCurvature f 0 v) := by
  unfold meanCurvature
  dsimp only
  rw [equivariant_du hf u v, equivariant_dv hf hγ u v,
    equivariant_uu hf u v, equivariant_uv hf hγ u v, equivariant_vv hf hγ u v,
    equivariant_du hf 0 v, equivariant_dv hf hγ 0 v,
    equivariant_uu hf 0 v, equivariant_uv hf hγ 0 v, equivariant_vv hf hγ 0 v,
    hf u v, hf 0 v,
    equivariant_metricDet hf hγ u v,
    rot_zero_angle, rot_zero_angle, rot_zero_angle, rot_zero_angle, rot_zero_angle,
    rot_zero_angle,
    dot_rot, dot_rot, dot_rot]
  rw [← rot_smul, ← rot_smul, ← rot_smul, ← rot_sub, ← rot_add,
    dot_rot, dot_rot, dot_rot,
    ← rot_smul, ← rot_smul, ← rot_smul, ← rot_sub, ← rot_sub, ← rot_sub]

private lemma equivariant_norm_meanCurvature {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ) (u v : ℝ) :
    ‖meanCurvature f u v‖ = ‖meanCurvature f 0 v‖ := by
  rw [equivariant_meanCurvature hf hγ u v, norm_rot]

/-! ### Continuity and integrability of the `S^1`-equivariant Willmore integrand -/

private lemma continuous_Jrot (m k : ℤ) : Continuous (Jrot m k) := by
  let e : Ambient ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  have hpi : Continuous (fun x : Ambient => e (Jrot m k x)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_const.mul ((continuous_apply (1 : Fin 4)).comp e.continuous)
    · exact continuous_const.mul ((continuous_apply (0 : Fin 4)).comp e.continuous)
    · exact continuous_const.mul ((continuous_apply (3 : Fin 4)).comp e.continuous)
    · exact continuous_const.mul ((continuous_apply (2 : Fin 4)).comp e.continuous)
  have hcomp : Continuous (fun x : Ambient => e.symm (e (Jrot m k x))) :=
    e.symm.continuous.comp hpi
  have hfun : (fun x : Ambient => e.symm (e (Jrot m k x))) = Jrot m k :=
    funext fun x => e.symm_apply_apply (Jrot m k x)
  rwa [hfun] at hcomp

private lemma equivariant_continuous_metricDet_zero {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ) :
    Continuous (fun v => metricDet f 0 v) := by
  have hγ0 : Continuous γ := hγ.continuous
  have hγ1 : Continuous (deriv γ) := (contDiff_two_deriv hγ).continuous
  have hdu : Continuous (fun v => du f 0 v) := by
    have hfun : (fun v => du f 0 v) = (fun v => Jrot m k (γ v)) := by
      ext v
      rw [equivariant_du hf 0 v, rot_zero_angle]
    rw [hfun]
    exact (continuous_Jrot m k).comp hγ0
  have hdv : Continuous (fun v => dv f 0 v) := by
    have hfun : (fun v => dv f 0 v) = deriv γ := by
      ext v
      rw [equivariant_dv hf hγ 0 v, rot_zero_angle]
    rw [hfun]
    exact hγ1
  unfold metricDet dot
  exact ((hdu.inner hdu).mul (hdv.inner hdv)).sub ((hdu.inner hdv).pow 2)

private lemma equivariant_continuousOn_meanCurvature_zero {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ)
    (hdet : ∀ v, |v| ≤ Real.pi / 2 → 0 < metricDet f 0 v) :
    ContinuousOn (fun v => meanCurvature f 0 v) (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
  have hγ0 : Continuous γ := hγ.continuous
  have hγ1_cd : ContDiff ℝ 1 (deriv γ) := contDiff_two_deriv hγ
  have hγ1 : Continuous (deriv γ) := hγ1_cd.continuous
  have hγ2 : Continuous (deriv (deriv γ)) := contDiff_one_continuous_deriv hγ1_cd
  have hf0 : Continuous (fun v => f 0 v) := by
    have hfun : (fun v => f 0 v) = γ := funext fun v => by rw [hf 0 v, rot_zero_angle]
    rw [hfun]; exact hγ0
  have hdu : Continuous (fun v => du f 0 v) := by
    have hfun : (fun v => du f 0 v) = (fun v => Jrot m k (γ v)) :=
      funext fun v => by rw [equivariant_du hf 0 v, rot_zero_angle]
    rw [hfun]; exact (continuous_Jrot m k).comp hγ0
  have hdv : Continuous (fun v => dv f 0 v) := by
    have hfun : (fun v => dv f 0 v) = deriv γ :=
      funext fun v => by rw [equivariant_dv hf hγ 0 v, rot_zero_angle]
    rw [hfun]; exact hγ1
  have huu : Continuous (fun v => deriv (fun t => du f t v) 0) := by
    have hfun : (fun v => deriv (fun t => du f t v) 0) =
        (fun v => Jrot m k (Jrot m k (γ v))) :=
      funext fun v => by rw [equivariant_uu hf 0 v, rot_zero_angle]
    rw [hfun]; exact (continuous_Jrot m k).comp ((continuous_Jrot m k).comp hγ0)
  have huv : Continuous (fun v => deriv (du f 0) v) := by
    have hfun : (fun v => deriv (du f 0) v) = (fun v => Jrot m k (deriv γ v)) :=
      funext fun v => by rw [equivariant_uv hf hγ 0 v, rot_zero_angle]
    rw [hfun]; exact (continuous_Jrot m k).comp hγ1
  have hvv : Continuous (fun v => deriv (dv f 0) v) := by
    have hfun : (fun v => deriv (dv f 0) v) = deriv (deriv γ) :=
      funext fun v => by rw [equivariant_vv hf hγ 0 v, rot_zero_angle]
    rw [hfun]; exact hγ2
  have hD : Continuous (fun v => metricDet f 0 v) := equivariant_continuous_metricDet_zero hf hγ
  have hDne : ∀ v ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), metricDet f 0 v ≠ 0 := by
    intro v hv
    have habs : |v| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
    exact ne_of_gt (hdet v habs)
  have he : Continuous (fun v => dot (du f 0 v) (du f 0 v)) := hdu.inner hdu
  have hg : Continuous (fun v => dot (dv f 0 v) (dv f 0 v)) := hdv.inner hdv
  have hh : Continuous (fun v => dot (du f 0 v) (dv f 0 v)) := hdu.inner hdv
  have htrace : ContinuousOn (fun v =>
      (dot (dv f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (fun t => du f t v) 0 -
      (2 * dot (du f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (du f 0) v +
      (dot (du f 0 v) (du f 0 v) / metricDet f 0 v) • deriv (dv f 0) v)
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
    refine (((hg.continuousOn.div hD.continuousOn hDne).smul huu.continuousOn).sub
      (((continuous_const.mul hh).continuousOn.div hD.continuousOn hDne).smul huv.continuousOn)).add
      ((he.continuousOn.div hD.continuousOn hDne).smul hvv.continuousOn)
  unfold meanCurvature
  dsimp only
  have hdot_f : ContinuousOn (fun v =>
      dot ((dot (dv f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (fun t => du f t v) 0 -
        (2 * dot (du f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (du f 0) v +
        (dot (du f 0 v) (du f 0 v) / metricDet f 0 v) • deriv (dv f 0) v) (f 0 v))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    htrace.inner hf0.continuousOn
  have hdot_a : ContinuousOn (fun v =>
      dot ((dot (dv f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (fun t => du f t v) 0 -
        (2 * dot (du f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (du f 0) v +
        (dot (du f 0 v) (du f 0 v) / metricDet f 0 v) • deriv (dv f 0) v) (du f 0 v))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    htrace.inner hdu.continuousOn
  have hdot_b : ContinuousOn (fun v =>
      dot ((dot (dv f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (fun t => du f t v) 0 -
        (2 * dot (du f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (du f 0) v +
        (dot (du f 0 v) (du f 0 v) / metricDet f 0 v) • deriv (dv f 0) v) (dv f 0 v))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    htrace.inner hdv.continuousOn
  have halongA : ContinuousOn (fun v =>
      (dot (dv f 0 v) (dv f 0 v) *
        dot ((dot (dv f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (fun t => du f t v) 0 -
          (2 * dot (du f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (du f 0) v +
          (dot (du f 0 v) (du f 0 v) / metricDet f 0 v) • deriv (dv f 0) v) (du f 0 v) -
        dot (du f 0 v) (dv f 0 v) *
        dot ((dot (dv f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (fun t => du f t v) 0 -
          (2 * dot (du f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (du f 0) v +
          (dot (du f 0 v) (du f 0 v) / metricDet f 0 v) • deriv (dv f 0) v) (dv f 0 v)) /
      metricDet f 0 v) (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    ((hg.continuousOn.mul hdot_a).sub (hh.continuousOn.mul hdot_b)).div hD.continuousOn hDne
  have halongB : ContinuousOn (fun v =>
      (dot (du f 0 v) (du f 0 v) *
        dot ((dot (dv f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (fun t => du f t v) 0 -
          (2 * dot (du f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (du f 0) v +
          (dot (du f 0 v) (du f 0 v) / metricDet f 0 v) • deriv (dv f 0) v) (dv f 0 v) -
        dot (du f 0 v) (dv f 0 v) *
        dot ((dot (dv f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (fun t => du f t v) 0 -
          (2 * dot (du f 0 v) (dv f 0 v) / metricDet f 0 v) • deriv (du f 0) v +
          (dot (du f 0 v) (du f 0 v) / metricDet f 0 v) • deriv (dv f 0) v) (du f 0 v)) /
      metricDet f 0 v) (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    ((he.continuousOn.mul hdot_b).sub (hh.continuousOn.mul hdot_a)).div hD.continuousOn hDne
  exact ((htrace.sub (hdot_f.smul hf0.continuousOn)).sub
    (halongA.smul hdu.continuousOn)).sub (halongB.smul hdv.continuousOn)

private lemma equivariant_area_le_willmore {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hγ : ContDiff ℝ 2 γ)
    (hdet : ∀ v, |v| ≤ Real.pi / 2 → 0 < metricDet f 0 v) :
    Real.pi * ∫ v in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (metricDet f 0 v) ≤ willmore f := by
  unfold willmore
  have hconst : ∀ u : ℝ,
      (∫ v in (-Real.pi / 2)..(Real.pi / 2),
        (1 + ‖meanCurvature f u v‖ ^ 2 / 4) * Real.sqrt (metricDet f u v)) =
      (∫ v in (-Real.pi / 2)..(Real.pi / 2),
        (1 + ‖meanCurvature f 0 v‖ ^ 2 / 4) * Real.sqrt (metricDet f 0 v)) := by
    intro u
    congr 1
    ext v
    rw [equivariant_norm_meanCurvature hf hγ u v, equivariant_metricDet hf hγ u v]
  simp_rw [hconst]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt Real.pi_pos)
  have hle_ab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hsqrt_cont : Continuous (fun v => Real.sqrt (metricDet f 0 v)) :=
    Real.continuous_sqrt.comp (equivariant_continuous_metricDet_zero hf hγ)
  have hH_cont : ContinuousOn (fun v => (1 + ‖meanCurvature f 0 v‖ ^ 2 / 4) *
      Real.sqrt (metricDet f 0 v)) (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
    have hmc := equivariant_continuousOn_meanCurvature_zero hf hγ hdet
    exact (continuousOn_const.add (((hmc.norm.pow 2).div_const 4))).mul hsqrt_cont.continuousOn
  refine intervalIntegral.integral_mono_on hle_ab (hsqrt_cont.intervalIntegrable _ _)
    (hH_cont.intervalIntegrable_of_Icc hle_ab) ?_
  intro v _
  have hsq : 0 ≤ Real.sqrt (metricDet f 0 v) := Real.sqrt_nonneg _
  have hH : 0 ≤ ‖meanCurvature f 0 v‖ ^ 2 / 4 := by positivity
  nlinarith

/-! ### Winding constraints `(m, k)` for `S^1`-equivariant Möbius bands -/

private lemma equivariant_winding_constraints {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hspan : SpansGreatCircle f)
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v)) :
    (k = 1 ∨ k = -1) ∧ (4 : ℝ) ≤ (m : ℝ) ^ 2 ∧
    γ 0 2 ^ 2 + γ 0 3 ^ 2 = 0 ∧
    γ (Real.pi / 2) 2 ^ 2 + γ (Real.pi / 2) 3 ^ 2 = 1 ∧
    γ (-Real.pi / 2) 2 ^ 2 + γ (-Real.pi / 2) 3 ^ 2 = 1 := by
  rcases hspan with ⟨_, hstrip, hbij⟩
  have hγ_eq : ∀ v, γ v = f 0 v := fun v => by rw [hf 0 v, rot_zero_angle]
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hbdry : γ (Real.pi / 2) ∈ greatCircle := by
    rw [hγ_eq]
    exact hbij.mapsTo h0_mem
  rcases hbdry with ⟨hbdry_norm, hbdry0, hbdry1⟩
  have hq_pi2 : γ (Real.pi / 2) 2 ^ 2 + γ (Real.pi / 2) 3 ^ 2 = 1 := by
    have hsq := (norm_eq_one_iff _).mp hbdry_norm
    rw [hbdry0, hbdry1] at hsq
    linarith
  -- Step 1: k ≠ 0
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hconst : ∀ u : ℝ, f u (Real.pi / 2) = γ (Real.pi / 2) := by
      intro u
      rw [hf u (Real.pi / 2)]
      apply ambient_ext <;> simp [rot, hk0, hbdry0, hbdry1]
    let p1 : Ambient := WithLp.toLp 2 ![0, 0, 1, 0]
    let p2 : Ambient := WithLp.toLp 2 ![0, 0, -1, 0]
    have hp1 : p1 ∈ greatCircle := by
      refine ⟨(norm_eq_one_iff _).mpr ?_, rfl, rfl⟩
      simp [p1]
    have hp2 : p2 ∈ greatCircle := by
      refine ⟨(norm_eq_one_iff _).mpr ?_, rfl, rfl⟩
      simp [p2]
    rcases hbij.surjOn hp1 with ⟨u1, _, hu1⟩
    rcases hbij.surjOn hp2 with ⟨u2, _, hu2⟩
    dsimp only at hu1 hu2
    have heq12 : p1 = p2 := by
      rw [← hu1, ← hu2, hconst u1, hconst u2]
    have hcoord : (1 : ℝ) = -1 := congrArg (fun x : Ambient => x 2) heq12
    norm_num at hcoord
  -- Step 2: |k| = 1
  have hk_abs : k.natAbs = 1 := by
    by_contra hne1
    have hk_pos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
    have hk_ge2 : 2 ≤ k.natAbs := by omega
    let u0 : ℝ := 2 * Real.pi / (k.natAbs : ℝ)
    have hk_cast_pos : (0 : ℝ) < (k.natAbs : ℝ) := by positivity
    have hk_cast_ge2 : (2 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk_ge2
    have hu0_pos : 0 < u0 := div_pos (by linarith [Real.pi_pos]) hk_cast_pos
    have hu0_lt : u0 < 2 * Real.pi := by
      dsimp [u0]
      rw [div_lt_iff₀ hk_cast_pos]
      nlinarith [Real.pi_pos]
    have hu0_mem : u0 ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_of_lt hu0_pos, hu0_lt⟩
    have hku0 : (k : ℝ) * u0 = 2 * Real.pi ∨ (k : ℝ) * u0 = -(2 * Real.pi) := by
      rcases Int.natAbs_eq k with hpos | hneg
      · left
        have hk_eq : (k : ℝ) = (k.natAbs : ℝ) := by
          calc (k : ℝ) = ((k.natAbs : ℤ) : ℝ) := by rw [← hpos]
            _ = (k.natAbs : ℝ) := Int.cast_natCast _
        dsimp [u0]
        rw [hk_eq]
        field_simp [ne_of_gt hk_cast_pos]
      · right
        have hk_eq : (k : ℝ) = -((k.natAbs : ℝ)) := by
          calc (k : ℝ) = ((-(k.natAbs : ℤ) : ℤ) : ℝ) := by rw [← hneg]
            _ = -((k.natAbs : ℝ)) := by rw [Int.cast_neg, Int.cast_natCast]
        dsimp [u0]
        rw [hk_eq]
        field_simp [ne_of_gt hk_cast_pos]
    have hcos_ku0 : Real.cos ((k : ℝ) * u0) = 1 := by
      rcases hku0 with h | h <;> rw [h] <;> simp [Real.cos_two_pi]
    have hsin_ku0 : Real.sin ((k : ℝ) * u0) = 0 := by
      rcases hku0 with h | h <;> rw [h] <;> simp [Real.sin_two_pi]
    have hf_u0 : f u0 (Real.pi / 2) = f 0 (Real.pi / 2) := by
      rw [hf u0 (Real.pi / 2), hf 0 (Real.pi / 2), rot_zero_angle]
      apply ambient_ext <;> simp [rot, hbdry0, hbdry1, hcos_ku0, hsin_ku0]
    have hu0_eq0 : u0 = 0 := hbij.injOn hu0_mem h0_mem hf_u0
    linarith
  have hk_pm : k = 1 ∨ k = -1 := by
    rcases Int.natAbs_eq k with h | h <;> omega
  have hcos_kpi : Real.cos ((k : ℝ) * Real.pi) = -1 := by
    rcases hk_pm with rfl | rfl <;> simp [Real.cos_pi]
  have hsin_kpi : Real.sin ((k : ℝ) * Real.pi) = 0 := by
    rcases hk_pm with rfl | rfl <;> simp [Real.sin_pi]
  -- Step 3: Mobius identification at u = 0 gives γ(-v)₂ = -γ(v)₂ and γ(-v)₃ = -γ(v)₃
  have hanti : ∀ v, |v| ≤ Real.pi / 2 → γ (-v) 2 = -γ v 2 ∧ γ (-v) 3 = -γ v 3 := by
    intro v hv
    have hmob := (hstrip 0 v hv).1
    rw [zero_add, hf Real.pi (-v), hf 0 v, rot_zero_angle] at hmob
    have h2 : rot m k Real.pi (γ (-v)) 2 = γ v 2 := congrArg (fun x : Ambient => x 2) hmob
    have h3 : rot m k Real.pi (γ (-v)) 3 = γ v 3 := congrArg (fun x : Ambient => x 3) hmob
    simp only [rot_apply_2, rot_apply_3, hcos_kpi, hsin_kpi, neg_one_mul, zero_mul,
      sub_zero, zero_add] at h2 h3
    constructor <;> linarith
  have h0_le : |(0 : ℝ)| ≤ Real.pi / 2 := by rw [abs_zero]; linarith [Real.pi_pos]
  have hγ0_23 : γ 0 2 = 0 ∧ γ 0 3 = 0 := by
    rcases hanti 0 h0_le with ⟨h2, h3⟩
    simp only [neg_zero] at h2 h3
    constructor <;> linarith
  have hq_0 : γ 0 2 ^ 2 + γ 0 3 ^ 2 = 0 := by rw [hγ0_23.1, hγ0_23.2]; norm_num
  have hq_neg_pi2 : γ (-Real.pi / 2) 2 ^ 2 + γ (-Real.pi / 2) 3 ^ 2 = 1 := by
    have hpi2_le : |Real.pi / 2| ≤ Real.pi / 2 := by
      rw [abs_of_pos (by linarith [Real.pi_pos])]
    rcases hanti (Real.pi / 2) hpi2_le with ⟨h2, h3⟩
    have heq_neg : -(Real.pi / 2) = -Real.pi / 2 := by ring
    rw [heq_neg] at h2 h3
    rw [h2, h3]
    linarith
  -- Step 4: m is even and nonzero, so 4 ≤ m^2
  have hp_0 : γ 0 0 ^ 2 + γ 0 1 ^ 2 = 1 := by
    have hnorm0 : ‖γ 0‖ = 1 := by
      rw [hγ_eq]
      exact (hstrip 0 0 h0_le).2.1
    have hsq := (norm_eq_one_iff _).mp hnorm0
    rw [hγ0_23.1, hγ0_23.2] at hsq
    linarith
  have hm_even : Even m := by
    have hmob0 := (hstrip 0 0 h0_le).1
    rw [zero_add, neg_zero, hf Real.pi 0, hf 0 0, rot_zero_angle] at hmob0
    have h0 : rot m k Real.pi (γ 0) 0 = γ 0 0 := congrArg (fun x : Ambient => x 0) hmob0
    have h1 : rot m k Real.pi (γ 0) 1 = γ 0 1 := congrArg (fun x : Ambient => x 1) hmob0
    have hsin_mpi : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi m
    simp only [rot_apply_0, rot_apply_1, hsin_mpi, zero_mul, sub_zero, zero_add] at h0 h1
    have hcos_mpi : Real.cos ((m : ℝ) * Real.pi) = 1 := by
      linear_combination (γ 0 0) * h0 + (γ 0 1) * h1 +
        (1 - Real.cos ((m : ℝ) * Real.pi)) * hp_0
    rcases Int.even_or_odd m with hev | ⟨r, hr⟩
    · exact hev
    · exfalso
      have hcast : (m : ℝ) * Real.pi = Real.pi + (r : ℝ) * (2 * Real.pi) := by
        rw [hr]; push_cast; ring
      rw [hcast, Real.cos_add_int_mul_two_pi, Real.cos_pi] at hcos_mpi
      linarith
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hdet0 : 0 < metricDet f 0 0 := (hstrip 0 0 h0_le).2.2
    have hdu0 : du f 0 0 = 0 := by
      rw [equivariant_du hf 0 0, rot_zero_angle]
      apply ambient_ext <;> simp [Jrot, hm0, hγ0_23.1, hγ0_23.2]
    unfold metricDet at hdet0
    dsimp only at hdet0
    rw [hdu0] at hdet0
    simp only [dot, inner_zero_left, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_self] at hdet0
    exact lt_irrefl 0 hdet0
  have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
    rcases hm_even with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by omega
    have hr_sq : (1 : ℤ) ≤ r ^ 2 := by
      rcases lt_or_gt_of_ne hr_ne with h | h <;> nlinarith
    have hm_sq_int : (4 : ℤ) ≤ m ^ 2 := by
      rw [hr]; nlinarith
    exact_mod_cast hm_sq_int
  exact ⟨hk_pm, hm_sq, hq_0, hq_pi2, hq_neg_pi2⟩

/-! ### Algebraic metric lower bound and regularized antiderivative `FEps` -/

private lemma algebraic_metric_identity
    (m k x0 x1 x2 x3 y0 y1 y2 y3 : ℝ)
    (hnorm : (x0 ^ 2 + x1 ^ 2) + (x2 ^ 2 + x3 ^ 2) = 1)
    (horth : x0 * y0 + x1 * y1 = -(x2 * y2 + x3 * y3)) :
    4 * (x2 ^ 2 + x3 ^ 2) * (x0 ^ 2 + x1 ^ 2) *
      ((m ^ 2 * (x0 ^ 2 + x1 ^ 2) + k ^ 2 * (x2 ^ 2 + x3 ^ 2)) *
        (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) -
      (m * (x0 * y1 - x1 * y0) + k * (x2 * y3 - x3 * y2)) ^ 2) =
    (m ^ 2 * (x0 ^ 2 + x1 ^ 2) + k ^ 2 * (x2 ^ 2 + x3 ^ 2)) *
      (2 * (x2 * y2 + x3 * y3)) ^ 2 +
    4 * (m * (x0 ^ 2 + x1 ^ 2) * (x2 * y3 - x3 * y2) -
         k * (x2 ^ 2 + x3 ^ 2) * (x0 * y1 - x1 * y0)) ^ 2 := by
  have hL1 : (x0 ^ 2 + x1 ^ 2) * (y0 ^ 2 + y1 ^ 2) =
      (x2 * y2 + x3 * y3) ^ 2 + (x0 * y1 - x1 * y0) ^ 2 := by
    linear_combination (x0 * y0 + x1 * y1 - (x2 * y2 + x3 * y3)) * horth
  have hL2 : (x2 ^ 2 + x3 ^ 2) * (y2 ^ 2 + y3 ^ 2) =
      (x2 * y2 + x3 * y3) ^ 2 + (x2 * y3 - x3 * y2) ^ 2 := by ring
  have hmul : (x2 ^ 2 + x3 ^ 2) * (x0 ^ 2 + x1 ^ 2) *
      (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) =
      (x2 * y2 + x3 * y3) ^ 2 + (x2 ^ 2 + x3 ^ 2) * (x0 * y1 - x1 * y0) ^ 2 +
      (x0 ^ 2 + x1 ^ 2) * (x2 * y3 - x3 * y2) ^ 2 := by
    linear_combination (x2 ^ 2 + x3 ^ 2) * hL1 + (x0 ^ 2 + x1 ^ 2) * hL2 +
      (x2 * y2 + x3 * y3) ^ 2 * hnorm
  linear_combination 4 * (m ^ 2 * (x0 ^ 2 + x1 ^ 2) + k ^ 2 * (x2 ^ 2 + x3 ^ 2)) * hmul

private lemma equivariant_metricDet_lower_bound {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hspan : SpansGreatCircle f)
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hk : k = 1 ∨ k = -1) (hm : (4 : ℝ) ≤ (m : ℝ) ^ 2)
    (v : ℝ) (hv : |v| ≤ Real.pi / 2) :
    (4 - 3 * (γ v 2 ^ 2 + γ v 3 ^ 2)) *
      (2 * (γ v 2 * deriv γ v 2 + γ v 3 * deriv γ v 3)) ^ 2 ≤
      4 * (γ v 2 ^ 2 + γ v 3 ^ 2) * (1 - (γ v 2 ^ 2 + γ v 3 ^ 2)) * metricDet f 0 v := by
  rcases hspan with ⟨hC2, hstrip, _⟩
  have hγ : ContDiff ℝ 2 γ := by
    have hγ_eq : γ = (Function.uncurry f) ∘ (fun s => (0, s)) :=
      funext fun s => by simp [Function.uncurry, hf 0 s, rot_zero_angle]
    rw [hγ_eq]
    exact hC2.comp (contDiff_const.prodMk contDiff_id)
  have hγ_deriv : ∀ t, HasDerivAt γ (deriv γ t) t :=
    fun t => (hγ.differentiable (by norm_num) t).hasDerivAt
  have hnorm_on : ∀ t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      γ t 0 ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2 + γ t 3 ^ 2 = 1 := by
    intro t ht
    have habs : |t| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hnt : ‖γ t‖ = 1 := by
      have h := (hstrip 0 t habs).2.1
      rwa [hf 0 t, rot_zero_angle] at h
    exact (norm_eq_one_iff _).mp hnt
  have hv_mem : v ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := by
    rcases abs_le.mp hv with ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  have hsum_deriv : HasDerivAt (fun t => γ t 0 ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2 + γ t 3 ^ 2)
      (2 * (γ v 0 * deriv γ v 0 + γ v 1 * deriv γ v 1 +
            γ v 2 * deriv γ v 2 + γ v 3 * deriv γ v 3)) v := by
    have h0 := (hasDerivAt_coord (hγ_deriv v) 0).pow 2
    have h1 := (hasDerivAt_coord (hγ_deriv v) 1).pow 2
    have h2 := (hasDerivAt_coord (hγ_deriv v) 2).pow 2
    have h3 := (hasDerivAt_coord (hγ_deriv v) 3).pow 2
    have hall := ((h0.add h1).add h2).add h3
    rw [show (2 : ℕ) * γ v 0 ^ (2 - 1) * deriv γ v 0 + (2 : ℕ) * γ v 1 ^ (2 - 1) * deriv γ v 1 +
        (2 : ℕ) * γ v 2 ^ (2 - 1) * deriv γ v 2 + (2 : ℕ) * γ v 3 ^ (2 - 1) * deriv γ v 3 =
        2 * (γ v 0 * deriv γ v 0 + γ v 1 * deriv γ v 1 +
          γ v 2 * deriv γ v 2 + γ v 3 * deriv γ v 3) by ring] at hall
    exact hall
  have hsum_within : HasDerivWithinAt (fun t => γ t 0 ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2 + γ t 3 ^ 2)
      0 (Set.Icc (-Real.pi / 2) (Real.pi / 2)) v := by
    have hconst : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0
        (Set.Icc (-Real.pi / 2) (Real.pi / 2)) v := hasDerivWithinAt_const _ _ _
    exact hconst.congr hnorm_on (hnorm_on v hv_mem)
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (-Real.pi / 2) (Real.pi / 2)) v :=
    uniqueDiffOn_Icc (by linarith [Real.pi_pos]) v hv_mem
  have horth_eq : 2 * (γ v 0 * deriv γ v 0 + γ v 1 * deriv γ v 1 +
      γ v 2 * deriv γ v 2 + γ v 3 * deriv γ v 3) = 0 :=
    (hsum_deriv.hasDerivWithinAt.derivWithin huniq).symm.trans (hsum_within.derivWithin huniq)
  have horth : γ v 0 * deriv γ v 0 + γ v 1 * deriv γ v 1 =
      -(γ v 2 * deriv γ v 2 + γ v 3 * deriv γ v 3) := by linarith
  have hpq : (γ v 0 ^ 2 + γ v 1 ^ 2) + (γ v 2 ^ 2 + γ v 3 ^ 2) = 1 := by
    have h := hnorm_on v hv_mem; linarith
  have hk_sq : (k : ℝ) ^ 2 = 1 := by
    rcases hk with rfl | rfl <;> norm_num
  have hdet_eq : metricDet f 0 v =
      ((m : ℝ) ^ 2 * (γ v 0 ^ 2 + γ v 1 ^ 2) + (k : ℝ) ^ 2 * (γ v 2 ^ 2 + γ v 3 ^ 2)) *
        (deriv γ v 0 ^ 2 + deriv γ v 1 ^ 2 + deriv γ v 2 ^ 2 + deriv γ v 3 ^ 2) -
      ((m : ℝ) * (γ v 0 * deriv γ v 1 - γ v 1 * deriv γ v 0) +
       (k : ℝ) * (γ v 2 * deriv γ v 3 - γ v 3 * deriv γ v 2)) ^ 2 := by
    unfold metricDet
    dsimp only
    rw [equivariant_du hf 0 v, equivariant_dv hf hγ 0 v, rot_zero_angle, rot_zero_angle,
      dot_eq, dot_eq, dot_eq, Jrot_apply_0, Jrot_apply_1, Jrot_apply_2, Jrot_apply_3]
    ring
  have hid := algebraic_metric_identity (m : ℝ) (k : ℝ)
    (γ v 0) (γ v 1) (γ v 2) (γ v 3) (deriv γ v 0) (deriv γ v 1) (deriv γ v 2) (deriv γ v 3)
    hpq horth
  have hp_eq : 1 - (γ v 2 ^ 2 + γ v 3 ^ 2) = γ v 0 ^ 2 + γ v 1 ^ 2 := by linarith
  rw [hp_eq, hdet_eq, hid]
  have hp_nonneg : 0 ≤ γ v 0 ^ 2 + γ v 1 ^ 2 := by positivity
  have he_ge : 4 - 3 * (γ v 2 ^ 2 + γ v 3 ^ 2) ≤
      (m : ℝ) ^ 2 * (γ v 0 ^ 2 + γ v 1 ^ 2) + (k : ℝ) ^ 2 * (γ v 2 ^ 2 + γ v 3 ^ 2) := by
    have h1 : 4 * (γ v 0 ^ 2 + γ v 1 ^ 2) ≤ (m : ℝ) ^ 2 * (γ v 0 ^ 2 + γ v 1 ^ 2) :=
      mul_le_mul_of_nonneg_right hm hp_nonneg
    rw [hk_sq]
    linarith only [h1, hpq]
  have hsq1 : 0 ≤ (2 * (γ v 2 * deriv γ v 2 + γ v 3 * deriv γ v 3)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ 4 * ((m : ℝ) * (γ v 0 ^ 2 + γ v 1 ^ 2) *
      (γ v 2 * deriv γ v 3 - γ v 3 * deriv γ v 2) -
      (k : ℝ) * (γ v 2 ^ 2 + γ v 3 ^ 2) *
      (γ v 0 * deriv γ v 1 - γ v 1 * deriv γ v 0)) ^ 2 := by positivity
  exact le_trans (mul_le_mul_of_nonneg_right he_ge hsq1) (le_add_of_nonneg_right hsq2)

private noncomputable def phiEps (ε s : ℝ) : ℝ :=
  Real.sqrt (max 1 (4 - 3 * s)) / (2 * Real.sqrt (max ε (s * (1 - s))))

private noncomputable def FEps (ε t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, phiEps ε s

private lemma phiEps_nonneg (ε s : ℝ) : 0 ≤ phiEps ε s := by
  unfold phiEps
  positivity

private lemma continuous_phiEps {ε : ℝ} (hε : 0 < ε) : Continuous (phiEps ε) := by
  unfold phiEps
  refine (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub
    (continuous_const.mul continuous_id)))).div
    (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.max (continuous_id.mul (continuous_const.sub continuous_id))))) ?_
  intro s
  have hpos : 0 < max ε (s * (1 - s)) := lt_of_lt_of_le hε (le_max_left _ _)
  exact ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos))

private lemma hasDerivAt_FEps {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (FEps ε) (phiEps ε t) t := by
  unfold FEps
  have hc := continuous_phiEps hε
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt

private lemma two_mul_FEps_le_area {f : Lift} {m k : ℤ} {γ : ℝ → Ambient}
    (hspan : SpansGreatCircle f)
    (hf : ∀ u v : ℝ, f u v = rot m k u (γ v))
    (hk : k = 1 ∨ k = -1) (hm : (4 : ℝ) ≤ (m : ℝ) ^ 2)
    (hq0 : γ 0 2 ^ 2 + γ 0 3 ^ 2 = 0)
    (hq_pos : γ (Real.pi / 2) 2 ^ 2 + γ (Real.pi / 2) 3 ^ 2 = 1)
    (hq_neg : γ (-Real.pi / 2) 2 ^ 2 + γ (-Real.pi / 2) 3 ^ 2 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    2 * FEps ε 1 ≤ ∫ v in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (metricDet f 0 v) := by
  rcases hspan with ⟨hC2, hstrip, hbij⟩
  have hγ : ContDiff ℝ 2 γ := by
    have hγ_eq : γ = (Function.uncurry f) ∘ (fun s => (0, s)) :=
      funext fun s => by simp [Function.uncurry, hf 0 s, rot_zero_angle]
    rw [hγ_eq]
    exact hC2.comp (contDiff_const.prodMk contDiff_id)
  have hγ_deriv : ∀ t, HasDerivAt γ (deriv γ t) t :=
    fun t => (hγ.differentiable (by norm_num) t).hasDerivAt
  let q : ℝ → ℝ := fun v => γ v 2 ^ 2 + γ v 3 ^ 2
  let q' : ℝ → ℝ := fun v => 2 * (γ v 2 * deriv γ v 2 + γ v 3 * deriv γ v 3)
  have hq_deriv : ∀ v, HasDerivAt q (q' v) v := by
    intro v
    have h2 := (hasDerivAt_coord (hγ_deriv v) 2).pow 2
    have h3 := (hasDerivAt_coord (hγ_deriv v) 3).pow 2
    have hall := h2.add h3
    rw [show (2 : ℕ) * γ v 2 ^ (2 - 1) * deriv γ v 2 + (2 : ℕ) * γ v 3 ^ (2 - 1) * deriv γ v 3 =
        q' v by dsimp [q']; ring] at hall
    exact hall
  have hq_cont : Continuous q := by
    have hγ0 : Continuous γ := hγ.continuous
    let e : Ambient ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
    have hc2 : Continuous (fun v => γ v 2) := (continuous_pi_iff.mp (e.continuous.comp hγ0)) 2
    have hc3 : Continuous (fun v => γ v 3) := (continuous_pi_iff.mp (e.continuous.comp hγ0)) 3
    exact (hc2.pow 2).add (hc3.pow 2)
  have hq'_cont : Continuous q' := by
    have hγ0 : Continuous γ := hγ.continuous
    have hγ1 : Continuous (deriv γ) := (contDiff_two_deriv hγ).continuous
    let e : Ambient ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
    have hc2 : Continuous (fun v => γ v 2) := (continuous_pi_iff.mp (e.continuous.comp hγ0)) 2
    have hc3 : Continuous (fun v => γ v 3) := (continuous_pi_iff.mp (e.continuous.comp hγ0)) 3
    have hd2 : Continuous (fun v => deriv γ v 2) := (continuous_pi_iff.mp (e.continuous.comp hγ1)) 2
    have hd3 : Continuous (fun v => deriv γ v 3) := (continuous_pi_iff.mp (e.continuous.comp hγ1)) 3
    exact continuous_const.mul ((hc2.mul hd2).add (hc3.mul hd3))
  have hcomp_deriv : ∀ v, HasDerivAt (fun t => FEps ε (q t)) (phiEps ε (q v) * q' v) v :=
    fun v => (hasDerivAt_FEps hε (q v)).comp v (hq_deriv v)
  have hphiq_cont : Continuous (fun v => phiEps ε (q v) * q' v) :=
    ((continuous_phiEps hε).comp hq_cont).mul hq'_cont
  have hsqrt_cont : Continuous (fun v => Real.sqrt (metricDet f 0 v)) :=
    Real.continuous_sqrt.comp (equivariant_continuous_metricDet_zero hf hγ)
  have hpt : ∀ v, |v| ≤ Real.pi / 2 →
      |phiEps ε (q v) * q' v| ≤ Real.sqrt (metricDet f 0 v) := by
    intro v hv
    have hnorm : ‖γ v‖ = 1 := by
      have h := (hstrip 0 v hv).2.1
      rwa [hf 0 v, rot_zero_angle] at h
    have hq_le1 : q v ≤ 1 := by
      have hsq := (norm_eq_one_iff _).mp hnorm
      dsimp [q]
      nlinarith [sq_nonneg (γ v 0), sq_nonneg (γ v 1)]
    have h43_ge1 : 1 ≤ 4 - 3 * q v := by linarith
    have hmax1 : max 1 (4 - 3 * q v) = 4 - 3 * q v := max_eq_right h43_ge1
    have hdet_pos : 0 < metricDet f 0 v := (hstrip 0 v hv).2.2
    have hlb := equivariant_metricDet_lower_bound ⟨hC2, hstrip, hbij⟩ hf hk hm v hv
    have hmax_ge : q v * (1 - q v) ≤ max ε (q v * (1 - q v)) := le_max_right _ _
    have hmax_pos : 0 < max ε (q v * (1 - q v)) := lt_of_lt_of_le hε (le_max_left _ _)
    have hsq_ineq : (4 - 3 * q v) * q' v ^ 2 ≤
        4 * max ε (q v * (1 - q v)) * metricDet f 0 v := by
      calc (4 - 3 * q v) * q' v ^ 2
          ≤ 4 * q v * (1 - q v) * metricDet f 0 v := hlb
        _ = 4 * (q v * (1 - q v)) * metricDet f 0 v := by ring
        _ ≤ 4 * max ε (q v * (1 - q v)) * metricDet f 0 v := by nlinarith
    have hdenom_pos : 0 < 2 * Real.sqrt (max ε (q v * (1 - q v))) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr hmax_pos)
    rw [abs_mul, abs_of_nonneg (phiEps_nonneg ε (q v))]
    unfold phiEps
    rw [hmax1, div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
    have hsq_both : (Real.sqrt (4 - 3 * q v) * |q' v|) ^ 2 ≤
        (Real.sqrt (metricDet f 0 v) * (2 * Real.sqrt (max ε (q v * (1 - q v))))) ^ 2 := by
      have hlhs : (Real.sqrt (4 - 3 * q v) * |q' v|) ^ 2 = (4 - 3 * q v) * q' v ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs]
      have hrhs : (Real.sqrt (metricDet f 0 v) * (2 * Real.sqrt (max ε (q v * (1 - q v))))) ^ 2 =
          4 * max ε (q v * (1 - q v)) * metricDet f 0 v := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hdet_pos), mul_pow,
          Real.sq_sqrt (le_of_lt hmax_pos)]
        ring
      rw [hlhs, hrhs]
      exact hsq_ineq
    have hlhs_nn : 0 ≤ Real.sqrt (4 - 3 * q v) * |q' v| := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt (metricDet f 0 v) * (2 * Real.sqrt (max ε (q v * (1 - q v)))) := by
      positivity
    nlinarith
  have hFEps0 : FEps ε 0 = 0 := by
    unfold FEps
    exact intervalIntegral.integral_same
  have hright : FEps ε 1 ≤ ∫ v in (0 : ℝ)..(Real.pi / 2), Real.sqrt (metricDet f 0 v) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hcomp_deriv v) (hphiq_cont.intervalIntegrable 0 (Real.pi / 2))
    have h0_le_pi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    calc FEps ε 1 = FEps ε (q (Real.pi / 2)) - FEps ε (q 0) := by
            rw [show q (Real.pi / 2) = 1 from hq_pos, show q 0 = 0 from hq0, hFEps0, sub_zero]
      _ = ∫ v in (0 : ℝ)..(Real.pi / 2), phiEps ε (q v) * q' v := hftc.symm
      _ ≤ |∫ v in (0 : ℝ)..(Real.pi / 2), phiEps ε (q v) * q' v| := le_abs_self _
      _ ≤ ∫ v in (0 : ℝ)..(Real.pi / 2), |phiEps ε (q v) * q' v| :=
            intervalIntegral.abs_integral_le_integral_abs h0_le_pi2
      _ ≤ ∫ v in (0 : ℝ)..(Real.pi / 2), Real.sqrt (metricDet f 0 v) := by
            refine intervalIntegral.integral_mono_on h0_le_pi2
              (hphiq_cont.abs.intervalIntegrable _ _) (hsqrt_cont.intervalIntegrable _ _) ?_
            intro v hv
            exact hpt v (abs_le.mpr ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩)
  have hleft : FEps ε 1 ≤ ∫ v in (-Real.pi / 2)..(0 : ℝ), Real.sqrt (metricDet f 0 v) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hcomp_deriv v) (hphiq_cont.intervalIntegrable (-Real.pi / 2) 0)
    have hneg_le_0 : -Real.pi / 2 ≤ (0 : ℝ) := by linarith [Real.pi_pos]
    calc FEps ε 1 = -(FEps ε (q 0) - FEps ε (q (-Real.pi / 2))) := by
            rw [show q (-Real.pi / 2) = 1 from hq_neg, show q 0 = 0 from hq0, hFEps0]; ring
      _ = -(∫ v in (-Real.pi / 2)..(0 : ℝ), phiEps ε (q v) * q' v) := by rw [hftc]
      _ ≤ |∫ v in (-Real.pi / 2)..(0 : ℝ), phiEps ε (q v) * q' v| := neg_le_abs _
      _ ≤ ∫ v in (-Real.pi / 2)..(0 : ℝ), |phiEps ε (q v) * q' v| :=
            intervalIntegral.abs_integral_le_integral_abs hneg_le_0
      _ ≤ ∫ v in (-Real.pi / 2)..(0 : ℝ), Real.sqrt (metricDet f 0 v) := by
            refine intervalIntegral.integral_mono_on hneg_le_0
              (hphiq_cont.abs.intervalIntegrable _ _) (hsqrt_cont.intervalIntegrable _ _) ?_
            intro v hv
            exact hpt v (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2, Real.pi_pos]⟩)
  have hcomb :
      (∫ v in (-Real.pi / 2)..(0 : ℝ), Real.sqrt (metricDet f 0 v)) +
      (∫ v in (0 : ℝ)..(Real.pi / 2), Real.sqrt (metricDet f 0 v)) =
      ∫ v in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (metricDet f 0 v) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hsqrt_cont.intervalIntegrable (-Real.pi / 2) 0)
      (hsqrt_cont.intervalIntegrable 0 (Real.pi / 2))
  linarith

private lemma lawson_half_integral_le_FEps_add {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < Real.pi / 4) :
    ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sqrt (4 * Real.cos α ^ 2 + Real.sin α ^ 2) ≤
      FEps ((Real.sin (2 * δ) / 2) ^ 2) 1 + 4 * δ := by
  have h2δ_pos : 0 < Real.sin (2 * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set ε : ℝ := (Real.sin (2 * δ) / 2) ^ 2
  have hε : 0 < ε := by positivity
  let G : ℝ → ℝ := fun α => phiEps ε (Real.sin α ^ 2) * (2 * Real.sin α * Real.cos α)
  have hG_deriv : ∀ α, HasDerivAt (fun t => FEps ε (Real.sin t ^ 2)) (G α) α := by
    intro α
    have hsin2 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin α * Real.cos α) α := by
      have h := (Real.hasDerivAt_sin α).pow 2
      rw [show (2 : ℕ) * Real.sin α ^ (2 - 1) * Real.cos α = 2 * Real.sin α * Real.cos α by ring]
        at h
      exact h
    exact (hasDerivAt_FEps hε (Real.sin α ^ 2)).comp α hsin2
  have hG_cont : Continuous G :=
    ((continuous_phiEps hε).comp (Real.continuous_sin.pow 2)).mul
      ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos)
  have hFEps_eq : FEps ε 1 = ∫ α in (0 : ℝ)..(Real.pi / 2), G α := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun α _ => hG_deriv α) (hG_cont.intervalIntegrable 0 (Real.pi / 2))
    have hFEps0 : FEps ε 0 = 0 := by unfold FEps; exact intervalIntegral.integral_same
    rw [Real.sin_pi_div_two, one_pow, Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0),
      hFEps0, sub_zero] at hftc
    exact hftc.symm
  have hG_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ G α := by
    intro α hα
    dsimp [G]
    have hs : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2])
    have hc : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    have hp : 0 ≤ phiEps ε (Real.sin α ^ 2) := phiEps_nonneg ε _
    positivity
  have hG_mid : ∀ α ∈ Set.Icc δ (Real.pi / 2 - δ),
      G α = Real.sqrt (4 * Real.cos α ^ 2 + Real.sin α ^ 2) := by
    intro α hα
    have hα_pos : 0 < α := lt_of_lt_of_le hδ0 hα.1
    have hα_lt : α < Real.pi / 2 := lt_of_le_of_lt hα.2 (by linarith)
    have hs_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
    have hc_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
    have hsin2α_ge : Real.sin (2 * δ) ≤ Real.sin (2 * α) := by
      by_cases hle : 2 * α ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith [hα.1])
      · rw [← Real.sin_pi_sub (2 * α)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hα.2])
    have hprod_ge : Real.sin (2 * δ) / 2 ≤ Real.sin α * Real.cos α := by
      have hdouble : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
      linarith
    have htrig : Real.sin α ^ 2 * (1 - Real.sin α ^ 2) = (Real.sin α * Real.cos α) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      linear_combination Real.sin α ^ 2 * (-hsc)
    have hge_eps : ε ≤ Real.sin α ^ 2 * (1 - Real.sin α ^ 2) := by
      rw [htrig]
      dsimp [ε]
      nlinarith
    have h43 : 4 - 3 * Real.sin α ^ 2 = 4 * Real.cos α ^ 2 + Real.sin α ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      linarith
    have hge1 : 1 ≤ 4 - 3 * Real.sin α ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      nlinarith [sq_nonneg (Real.cos α)]
    dsimp [G]
    unfold phiEps
    rw [max_eq_right hge1, h43, max_eq_right hge_eps, htrig,
      Real.sqrt_sq (by positivity)]
    have hne : 2 * (Real.sin α * Real.cos α) ≠ 0 := by positivity
    field_simp [hne]
  let L : ℝ → ℝ := fun α => Real.sqrt (4 * Real.cos α ^ 2 + Real.sin α ^ 2)
  have hL_cont : Continuous L :=
    Real.continuous_sqrt.comp
      ((continuous_const.mul (Real.continuous_cos.pow 2)).add (Real.continuous_sin.pow 2))
  have hL_le2 : ∀ α, L α ≤ 2 := by
    intro α
    dsimp [L]
    have h4 : 4 * Real.cos α ^ 2 + Real.sin α ^ 2 ≤ 2 ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      nlinarith [sq_nonneg (Real.sin α)]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, h4⟩
  have hmid_le : ∫ α in δ..(Real.pi / 2 - δ), L α ≤ FEps ε 1 := by
    rw [hFEps_eq]
    have h1 : (∫ α in (0 : ℝ)..δ, G α) + (∫ α in δ..(Real.pi / 2 - δ), G α) =
        ∫ α in (0 : ℝ)..(Real.pi / 2 - δ), G α :=
      intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable 0 δ)
        (hG_cont.intervalIntegrable δ (Real.pi / 2 - δ))
    have h2 : (∫ α in (0 : ℝ)..(Real.pi / 2 - δ), G α) +
        (∫ α in (Real.pi / 2 - δ)..(Real.pi / 2), G α) =
        ∫ α in (0 : ℝ)..(Real.pi / 2), G α :=
      intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable 0 (Real.pi / 2 - δ))
        (hG_cont.intervalIntegrable (Real.pi / 2 - δ) (Real.pi / 2))
    have hG1 : 0 ≤ ∫ α in (0 : ℝ)..δ, G α :=
      intervalIntegral.integral_nonneg (le_of_lt hδ0) fun α hα =>
        hG_nonneg α ⟨hα.1, by linarith [hα.2]⟩
    have hG3 : 0 ≤ ∫ α in (Real.pi / 2 - δ)..(Real.pi / 2), G α :=
      intervalIntegral.integral_nonneg (by linarith) fun α hα =>
        hG_nonneg α ⟨by linarith [hα.1], hα.2⟩
    have hmid_eq : ∫ α in δ..(Real.pi / 2 - δ), L α = ∫ α in δ..(Real.pi / 2 - δ), G α := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le (by linarith)] at hα
      exact (hG_mid α hα).symm
    linarith
  have hL1 : ∫ α in (0 : ℝ)..δ, L α ≤ 2 * δ := by
    have h : (∫ α in (0 : ℝ)..δ, L α) ≤ ∫ _ in (0 : ℝ)..δ, (2 : ℝ) :=
      intervalIntegral.integral_mono_on (le_of_lt hδ0)
        (hL_cont.intervalIntegrable 0 δ) (continuous_const.intervalIntegrable 0 δ)
        (fun α _ => hL_le2 α)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    linarith
  have hL3 : ∫ α in (Real.pi / 2 - δ)..(Real.pi / 2), L α ≤ 2 * δ := by
    have h : (∫ α in (Real.pi / 2 - δ)..(Real.pi / 2), L α) ≤
        ∫ _ in (Real.pi / 2 - δ)..(Real.pi / 2), (2 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hL_cont.intervalIntegrable (Real.pi / 2 - δ) (Real.pi / 2))
        (continuous_const.intervalIntegrable (Real.pi / 2 - δ) (Real.pi / 2))
        (fun α _ => hL_le2 α)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hsplit1 : (∫ α in (0 : ℝ)..δ, L α) + (∫ α in δ..(Real.pi / 2 - δ), L α) =
      ∫ α in (0 : ℝ)..(Real.pi / 2 - δ), L α :=
    intervalIntegral.integral_add_adjacent_intervals
      (hL_cont.intervalIntegrable 0 δ)
      (hL_cont.intervalIntegrable δ (Real.pi / 2 - δ))
  have hsplit2 : (∫ α in (0 : ℝ)..(Real.pi / 2 - δ), L α) +
      (∫ α in (Real.pi / 2 - δ)..(Real.pi / 2), L α) =
      ∫ α in (0 : ℝ)..(Real.pi / 2), L α :=
    intervalIntegral.integral_add_adjacent_intervals
      (hL_cont.intervalIntegrable 0 (Real.pi / 2 - δ))
      (hL_cont.intervalIntegrable (Real.pi / 2 - δ) (Real.pi / 2))
  change ∫ α in (0 : ℝ)..(Real.pi / 2), L α ≤ FEps ε 1 + 4 * δ
  linarith

private lemma lawson_full_eq_two_mul_half :
    (∫ v in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2)) =
      2 * ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sqrt (4 * Real.cos α ^ 2 + Real.sin α ^ 2) := by
  let L : ℝ → ℝ := fun v => Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2)
  have hL_cont : Continuous L :=
    Real.continuous_sqrt.comp
      ((continuous_const.mul (Real.continuous_cos.pow 2)).add (Real.continuous_sin.pow 2))
  have hsplit : (∫ v in (-Real.pi / 2)..(0 : ℝ), L v) +
      (∫ v in (0 : ℝ)..(Real.pi / 2), L v) =
      ∫ v in (-Real.pi / 2)..(Real.pi / 2), L v :=
    intervalIntegral.integral_add_adjacent_intervals
      (hL_cont.intervalIntegrable (-Real.pi / 2) 0)
      (hL_cont.intervalIntegrable 0 (Real.pi / 2))
  have hsym : (∫ v in (-Real.pi / 2)..(0 : ℝ), L v) =
      ∫ v in (0 : ℝ)..(Real.pi / 2), L v := by
    have hneg : (∫ v in (0 : ℝ)..(Real.pi / 2), L (-v)) =
        ∫ v in (-Real.pi / 2)..(0 : ℝ), L v := by
      rw [intervalIntegral.integral_comp_neg, neg_div, neg_zero]
    rw [← hneg]
    congr 1
    ext v
    dsimp [L]
    rw [Real.cos_neg, Real.sin_neg, neg_sq]
  change (∫ v in (-Real.pi / 2)..(Real.pi / 2), L v) = 2 * ∫ α in (0 : ℝ)..(Real.pi / 2), L α
  linarith

private theorem equivariant_willmore_ge_lawsonArea (f : Lift) (hspan : SpansGreatCircle f)
    (heq : ∃ (m k : ℤ) (γ : ℝ → Ambient),
      ∀ u v : ℝ,
        f u v 0 = Real.cos ((m : ℝ) * u) * γ v 0 - Real.sin ((m : ℝ) * u) * γ v 1 ∧
        f u v 1 = Real.sin ((m : ℝ) * u) * γ v 0 + Real.cos ((m : ℝ) * u) * γ v 1 ∧
        f u v 2 = Real.cos ((k : ℝ) * u) * γ v 2 - Real.sin ((k : ℝ) * u) * γ v 3 ∧
        f u v 3 = Real.sin ((k : ℝ) * u) * γ v 2 + Real.cos ((k : ℝ) * u) * γ v 3) :
    lawsonArea ≤ willmore f := by
  rcases heq with ⟨m, k, γ, hrot_raw⟩
  have hf := equivariant_eq_rot hrot_raw
  rcases equivariant_winding_constraints hspan hf with ⟨hk, hm, hq0, hq_pos, hq_neg⟩
  have hγ : ContDiff ℝ 2 γ := by
    have hγ_eq : γ = (Function.uncurry f) ∘ (fun s => (0, s)) :=
      funext fun s => by simp [Function.uncurry, hf 0 s, rot_zero_angle]
    rw [hγ_eq]
    exact hspan.1.comp (contDiff_const.prodMk contDiff_id)
  have hdet0 : ∀ v, |v| ≤ Real.pi / 2 → 0 < metricDet f 0 v :=
    fun v hv => (hspan.2.1 0 v hv).2.2
  have harea_le := equivariant_area_le_willmore hf hγ hdet0
  have hcore : ∫ v in (-Real.pi / 2)..(Real.pi / 2),
        Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2) ≤
      ∫ v in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (metricDet f 0 v) := by
    rw [lawson_full_eq_two_mul_half]
    by_contra hlt
    push Not at hlt
    set A := 2 * ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sqrt (4 * Real.cos α ^ 2 + Real.sin α ^ 2)
    set B := ∫ v in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (metricDet f 0 v)
    set δ := min (Real.pi / 8) ((A - B) / 16)
    have hδ0 : 0 < δ := lt_min (by linarith [Real.pi_pos]) (by linarith)
    have hδ4 : δ < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
    have hδAB : 8 * δ ≤ (A - B) / 2 := by
      have hle : δ ≤ (A - B) / 16 := min_le_right _ _
      linarith
    have h1 := lawson_half_integral_le_FEps_add hδ0 hδ4
    have h2δ_pos : 0 < Real.sin (2 * δ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 := two_mul_FEps_le_area hspan hf hk hm hq0 hq_pos hq_neg
      (ε := (Real.sin (2 * δ) / 2) ^ 2) (by positivity)
    linarith
  unfold lawsonArea
  calc Real.pi * ∫ v in (-Real.pi / 2)..(Real.pi / 2),
          Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2)
      ≤ Real.pi * ∫ v in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (metricDet f 0 v) :=
        mul_le_mul_of_nonneg_left hcore (le_of_lt Real.pi_pos)
    _ ≤ willmore f := harea_le

/-! ### Sharpness: the minimal Lawson Möbius band -/

private noncomputable def lawsonProfile (v : ℝ) : Ambient :=
  WithLp.toLp 2 ![Real.cos v, 0, Real.sin v, 0]

private noncomputable def lawsonLift (u v : ℝ) : Ambient :=
  rot 2 1 u (lawsonProfile v)

private lemma lawsonLift_eq_rot (u v : ℝ) : lawsonLift u v = rot 2 1 u (lawsonProfile v) := rfl

private lemma lawsonProfile_contDiff : ContDiff ℝ 2 lawsonProfile := by
  rw [contDiff_ambient_iff]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact contDiff_const
  · exact Real.contDiff_sin
  · exact contDiff_const

private lemma lawsonProfile_hasDerivAt (v : ℝ) :
    HasDerivAt lawsonProfile (WithLp.toLp 2 ![-Real.sin v, 0, Real.cos v, 0]) v := by
  rw [hasDerivAt_ambient_iff]
  refine ⟨Real.hasDerivAt_cos v, hasDerivAt_const v 0, Real.hasDerivAt_sin v, hasDerivAt_const v 0⟩

private lemma lawsonProfile_deriv (v : ℝ) :
    deriv lawsonProfile v = WithLp.toLp 2 ![-Real.sin v, 0, Real.cos v, 0] :=
  (lawsonProfile_hasDerivAt v).deriv

private lemma lawsonProfile_deriv2 (v : ℝ) :
    deriv (deriv lawsonProfile) v = WithLp.toLp 2 ![-Real.cos v, 0, -Real.sin v, 0] := by
  have hfun : deriv lawsonProfile = fun s => WithLp.toLp 2 ![-Real.sin s, 0, Real.cos s, 0] :=
    funext lawsonProfile_deriv
  rw [hfun]
  have hd : HasDerivAt (fun s => WithLp.toLp 2 ![-Real.sin s, 0, Real.cos s, 0])
      (WithLp.toLp 2 ![-Real.cos v, 0, -Real.sin v, 0]) v := by
    rw [hasDerivAt_ambient_iff]
    exact ⟨(Real.hasDerivAt_sin v).neg, hasDerivAt_const v 0, Real.hasDerivAt_cos v,
      hasDerivAt_const v 0⟩
  exact hd.deriv

private lemma lawsonLift_contDiff : ContDiff ℝ 2 (Function.uncurry lawsonLift) := by
  rw [contDiff_ambient_iff]
  intro i
  fin_cases i
  · show ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      Real.cos ((2 : ℤ) * p.1) * Real.cos p.2 - Real.sin ((2 : ℤ) * p.1) * 0)
    fun_prop
  · show ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      Real.sin ((2 : ℤ) * p.1) * Real.cos p.2 + Real.cos ((2 : ℤ) * p.1) * 0)
    fun_prop
  · show ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      Real.cos ((1 : ℤ) * p.1) * Real.sin p.2 - Real.sin ((1 : ℤ) * p.1) * 0)
    fun_prop
  · show ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      Real.sin ((1 : ℤ) * p.1) * Real.sin p.2 + Real.cos ((1 : ℤ) * p.1) * 0)
    fun_prop

private lemma lawsonLift_metricDet (u v : ℝ) :
    metricDet lawsonLift u v = 4 * Real.cos v ^ 2 + Real.sin v ^ 2 := by
  rw [equivariant_metricDet lawsonLift_eq_rot lawsonProfile_contDiff u v]
  unfold metricDet
  dsimp only
  rw [equivariant_du lawsonLift_eq_rot 0 v,
    equivariant_dv lawsonLift_eq_rot lawsonProfile_contDiff 0 v,
    rot_zero_angle, rot_zero_angle, lawsonProfile_deriv,
    dot_eq, dot_eq, dot_eq]
  simp only [Jrot_apply_0, Jrot_apply_1, Jrot_apply_2, Jrot_apply_3, lawsonProfile,
    vec4_0, vec4_1, vec4_2, vec4_3, Int.cast_ofNat, Int.cast_one]
  have hsc := Real.sin_sq_add_cos_sq v
  linear_combination (4 * Real.cos v ^ 2 + Real.sin v ^ 2) * hsc

private lemma lawsonLift_spansGreatCircle : SpansGreatCircle lawsonLift := by
  refine ⟨lawsonLift_contDiff, ?_, ?_⟩
  · intro u v _
    refine ⟨?_, ?_, ?_⟩
    · apply ambient_ext
      · simp only [lawsonLift, rot_apply_0, lawsonProfile, vec4_0, vec4_1, mul_zero, sub_zero,
          Int.cast_ofNat, Real.cos_neg]
        have h : (2 : ℝ) * (u + Real.pi) = 2 * u + 2 * Real.pi := by ring
        rw [h, Real.cos_add_two_pi]
      · simp only [lawsonLift, rot_apply_1, lawsonProfile, vec4_0, vec4_1, mul_zero, add_zero,
          Int.cast_ofNat, Real.cos_neg]
        have h : (2 : ℝ) * (u + Real.pi) = 2 * u + 2 * Real.pi := by ring
        rw [h, Real.sin_add_two_pi]
      · simp only [lawsonLift, rot_apply_2, lawsonProfile, vec4_2, vec4_3, mul_zero, sub_zero,
          Int.cast_one, one_mul, Real.sin_neg, Real.cos_add_pi]
        ring
      · simp only [lawsonLift, rot_apply_3, lawsonProfile, vec4_2, vec4_3, mul_zero, add_zero,
          Int.cast_one, one_mul, Real.sin_neg, Real.sin_add_pi]
        ring
    · rw [lawsonLift, norm_rot, norm_eq_one_iff]
      simp only [lawsonProfile, vec4_0, vec4_1, vec4_2, vec4_3, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact Real.cos_sq_add_sin_sq v
    · rw [lawsonLift_metricDet]
      have hsc := Real.sin_sq_add_cos_sq v
      nlinarith [sq_nonneg (Real.cos v)]
  · have hbdry : ∀ u : ℝ,
        lawsonLift u (Real.pi / 2) = WithLp.toLp 2 ![0, 0, Real.cos u, Real.sin u] := by
      intro u
      apply ambient_ext <;>
        simp [lawsonLift, rot, lawsonProfile, vec4_2, vec4_3,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
    refine ⟨?_, ?_, ?_⟩
    · intro u _
      dsimp only
      rw [hbdry u]
      refine ⟨(norm_eq_one_iff _).mpr ?_, rfl, rfl⟩
      simp only [vec4_0, vec4_1, vec4_2, vec4_3, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, zero_add]
      exact Real.cos_sq_add_sin_sq u
    · intro u1 hu1 u2 hu2 heq
      dsimp only at heq
      rw [hbdry u1, hbdry u2] at heq
      have hcos : Real.cos u1 = Real.cos u2 := congrArg (fun x : Ambient => x 2) heq
      have hsin : Real.sin u1 = Real.sin u2 := congrArg (fun x : Ambient => x 3) heq
      have hsub_zero : ∀ a b : ℝ, a ∈ Set.Ico 0 (2 * Real.pi) → b ∈ Set.Ico 0 (2 * Real.pi) →
          a ≤ b → Real.cos a = Real.cos b → Real.sin a = Real.sin b → a = b := by
        intro a b ha hb hab hc hs
        have hcd : Real.cos (b - a) = 1 := by
          rw [Real.cos_sub, ← hc, ← hs, ← sq, ← sq]
          exact Real.cos_sq_add_sin_sq a
        have ht0 : 0 ≤ b - a := by linarith
        have ht2 : b - a < 2 * Real.pi := by linarith [ha.1, hb.2]
        by_contra hne
        have htpos : 0 < b - a := lt_of_le_of_ne ht0 (by intro h; exact hne (by linarith))
        by_cases hpi : b - a ≤ Real.pi
        · have hlt := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨ht0, hpi⟩ htpos
          rw [Real.cos_zero, hcd] at hlt
          exact lt_irrefl 1 hlt
        · have hlt := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩
            ⟨by linarith, by linarith⟩ (by linarith : (0 : ℝ) < 2 * Real.pi - (b - a))
          rw [Real.cos_zero, Real.cos_two_pi_sub, hcd] at hlt
          exact lt_irrefl 1 hlt
      rcases le_total u1 u2 with hle | hle
      · exact hsub_zero u1 u2 hu1 hu2 hle hcos hsin
      · exact (hsub_zero u2 u1 hu2 hu1 hle hcos.symm hsin.symm).symm
    · intro x hx
      rcases hx with ⟨hnorm, hx0, hx1⟩
      have hsq : x 2 ^ 2 + x 3 ^ 2 = 1 := by
        have h := (norm_eq_one_iff x).mp hnorm
        rw [hx0, hx1] at h
        linarith
      have hx2_le1 : x 2 ≤ 1 := by nlinarith [sq_nonneg (x 3)]
      have hx2_ge1 : -1 ≤ x 2 := by nlinarith [sq_nonneg (x 3)]
      set θ := Real.arccos (x 2)
      have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
      have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
      have hcosθ : Real.cos θ = x 2 := Real.cos_arccos hx2_ge1 hx2_le1
      have hsinθ : Real.sin θ = |x 3| := by
        rw [Real.sin_arccos]
        have h1 : 1 - x 2 ^ 2 = x 3 ^ 2 := by linarith
        rw [h1, Real.sqrt_sq_eq_abs]
      by_cases hx3 : 0 ≤ x 3
      · refine ⟨θ, ⟨hθ0, by linarith [Real.pi_pos]⟩, ?_⟩
        dsimp only
        rw [hbdry θ]
        apply ambient_ext
        · exact hx0.symm
        · exact hx1.symm
        · exact hcosθ
        · simpa [abs_of_nonneg hx3] using hsinθ
      · push Not at hx3
        have hsin_pos : 0 < Real.sin θ := by
          rw [hsinθ, abs_of_neg hx3]
          linarith
        have hθ_pos : 0 < θ := by
          by_contra h
          have h0 : θ = 0 := le_antisymm (not_lt.mp h) hθ0
          rw [h0, Real.sin_zero] at hsin_pos
          exact lt_irrefl 0 hsin_pos
        refine ⟨2 * Real.pi - θ, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [hbdry (2 * Real.pi - θ)]
        apply ambient_ext
        · exact hx0.symm
        · exact hx1.symm
        · simpa [vec4_2, Real.cos_two_pi_sub] using hcosθ
        · change Real.sin (2 * Real.pi - θ) = x 3
          rw [Real.sin_two_pi_sub, hsinθ, abs_of_neg hx3]
          ring

private lemma lawsonLift_meanCurvature (u v : ℝ) : meanCurvature lawsonLift u v = 0 := by
  rw [equivariant_meanCurvature lawsonLift_eq_rot lawsonProfile_contDiff u v]
  suffices h0 : meanCurvature lawsonLift 0 v = 0 by rw [h0, rot_zero_vec]
  have hD : metricDet lawsonLift 0 v = 4 * Real.cos v ^ 2 + Real.sin v ^ 2 :=
    lawsonLift_metricDet 0 v
  have hD_pos : 0 < 4 * Real.cos v ^ 2 + Real.sin v ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq v
    nlinarith [sq_nonneg (Real.cos v)]
  have hD_ne : 4 * Real.cos v ^ 2 + Real.sin v ^ 2 ≠ 0 := ne_of_gt hD_pos
  have hdu0 : du lawsonLift 0 v = WithLp.toLp 2 ![0, 2 * Real.cos v, 0, Real.sin v] := by
    rw [equivariant_du lawsonLift_eq_rot 0 v, rot_zero_angle]
    apply ambient_ext <;> simp [Jrot, lawsonProfile, vec4_2, vec4_3]
  have hdv0 : dv lawsonLift 0 v = WithLp.toLp 2 ![-Real.sin v, 0, Real.cos v, 0] := by
    rw [equivariant_dv lawsonLift_eq_rot lawsonProfile_contDiff 0 v, rot_zero_angle,
      lawsonProfile_deriv]
  have huu0 : deriv (fun t => du lawsonLift t v) 0 =
      WithLp.toLp 2 ![-4 * Real.cos v, 0, -Real.sin v, 0] := by
    rw [equivariant_uu lawsonLift_eq_rot 0 v, rot_zero_angle]
    apply ambient_ext <;> simp [Jrot, lawsonProfile, vec4_2, vec4_3]
    ring
  have hvv0 : deriv (dv lawsonLift 0) v =
      WithLp.toLp 2 ![-Real.cos v, 0, -Real.sin v, 0] := by
    rw [equivariant_vv lawsonLift_eq_rot lawsonProfile_contDiff 0 v, rot_zero_angle,
      lawsonProfile_deriv2]
  have hf0 : lawsonLift 0 v = WithLp.toLp 2 ![Real.cos v, 0, Real.sin v, 0] := by
    rw [lawsonLift, rot_zero_angle]
    rfl
  unfold meanCurvature
  dsimp only
  rw [hD, hdu0, hdv0, huu0, hvv0, hf0]
  have he : dot (WithLp.toLp 2 ![0, 2 * Real.cos v, 0, Real.sin v])
      (WithLp.toLp 2 ![0, 2 * Real.cos v, 0, Real.sin v]) =
      4 * Real.cos v ^ 2 + Real.sin v ^ 2 := by
    simp only [dot_eq, vec4_0, vec4_1, vec4_2, vec4_3]; ring
  have hg : dot (WithLp.toLp 2 ![-Real.sin v, 0, Real.cos v, 0])
      (WithLp.toLp 2 ![-Real.sin v, 0, Real.cos v, 0]) = 1 := by
    simp only [dot_eq, vec4_0, vec4_1, vec4_2, vec4_3]
    have hsc := Real.sin_sq_add_cos_sq v
    linarith
  have hh : dot (WithLp.toLp 2 ![0, 2 * Real.cos v, 0, Real.sin v])
      (WithLp.toLp 2 ![-Real.sin v, 0, Real.cos v, 0]) = 0 := by
    simp only [dot_eq, vec4_0, vec4_1, vec4_2, vec4_3]; ring
  rw [he, hg, hh]
  simp only [mul_zero, zero_div, zero_smul, sub_zero, div_self hD_ne, one_smul]
  set D := 4 * Real.cos v ^ 2 + Real.sin v ^ 2
  set tr : Ambient :=
    (1 / D) • WithLp.toLp 2 ![-4 * Real.cos v, 0, -Real.sin v, 0] +
    WithLp.toLp 2 ![-Real.cos v, 0, -Real.sin v, 0]
  have htr0 : tr 0 = -(4 / D + 1) * Real.cos v := by
    simp only [tr, PiLp.add_apply, PiLp.smul_apply, vec4_0, smul_eq_mul]
    ring
  have htr1 : tr 1 = 0 := by
    simp [tr]
  have htr2 : tr 2 = -(1 / D + 1) * Real.sin v := by
    simp only [tr, PiLp.add_apply, PiLp.smul_apply, vec4_2, smul_eq_mul]
    ring
  have htr3 : tr 3 = 0 := by
    simp [tr, vec4_3]
  have hdot_a : dot tr (WithLp.toLp 2 ![0, 2 * Real.cos v, 0, Real.sin v]) = 0 := by
    simp only [dot_eq, htr0, htr1, htr2, htr3, vec4_0, vec4_1, vec4_2, vec4_3]
    ring
  have hdot_b : dot tr (WithLp.toLp 2 ![-Real.sin v, 0, Real.cos v, 0]) =
      (3 / D) * Real.sin v * Real.cos v := by
    simp only [dot_eq, htr0, htr1, htr2, htr3, vec4_0, vec4_1, vec4_2, vec4_3]
    field_simp [hD_ne]
    ring
  have hdot_f : dot tr (WithLp.toLp 2 ![Real.cos v, 0, Real.sin v, 0]) = -2 := by
    simp only [dot_eq, htr0, htr1, htr2, htr3, vec4_0, vec4_1, vec4_2, vec4_3]
    have hsc := Real.sin_sq_add_cos_sq v
    field_simp [hD_ne]
    dsimp [D]
    linear_combination -(4 * Real.cos v ^ 2 + Real.sin v ^ 2) * hsc
  rw [hdot_a, hdot_b, hdot_f]
  have hsc := Real.sin_sq_add_cos_sq v
  apply ambient_ext
  · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, htr0, vec4_0, smul_eq_mul,
      mul_zero, zero_mul, sub_zero, zero_div]
    field_simp [hD_ne]
    dsimp [D]
    linear_combination 4 * Real.cos v * hsc
  · simp [htr1]
  · simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, htr2, vec4_2, smul_eq_mul,
      mul_zero, zero_mul, sub_zero, zero_div]
    field_simp [hD_ne]
    dsimp [D]
    linear_combination Real.sin v * hsc
  · simp [htr3, vec4_3]

private lemma lawsonLift_willmore : willmore lawsonLift = lawsonArea := by
  unfold willmore lawsonArea
  simp_rw [lawsonLift_meanCurvature, lawsonLift_metricDet]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end Helpers

theorem OMA.solution : OMA.R_arxiv_2609_26745_R1.H1 :=
  ⟨equivariant_willmore_ge_lawsonArea,
   ⟨lawsonLift, lawsonLift_spansGreatCircle, fun u v _ => lawsonLift_meanCurvature u v,
    lawsonLift_willmore⟩⟩
