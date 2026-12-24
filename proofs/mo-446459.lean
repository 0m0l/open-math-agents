import OMAStatements.S_mo_446459
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_446459
open scoped ContDiff

namespace X411W2

/-! ### Part 1: the constant symplectic form -/

noncomputable def sympAlt : Ambient [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := (v 0).1.1.re * (v 1).1.1.im - (v 0).1.1.im * (v 1).1.1.re
    + ((v 0).1.2 * (v 1).2 - (v 0).2 * (v 1).1.2)
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp [Function.update] <;> ring
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp [Function.update] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j h hij
    fin_cases i <;> fin_cases j <;> simp at hij h ⊢ <;> rw [h] <;> ring

noncomputable def symp : TwoForm :=
  { sympAlt with
    cont := by
      show Continuous fun v : Fin 2 → Ambient =>
        (v 0).1.1.re * (v 1).1.1.im - (v 0).1.1.im * (v 1).1.1.re
          + ((v 0).1.2 * (v 1).2 - (v 0).2 * (v 1).1.2)
      fun_prop }

lemma pairing_symp (u v : Ambient) : pairing symp u v =
    u.1.1.re * v.1.1.im - u.1.1.im * v.1.1.re + (u.1.2 * v.2 - u.2 * v.1.2) := rfl

lemma symp_nondeg : Nondegenerate symp := by
  intro u hu
  have h1 := hu ((Complex.I, 0), 0)
  have h2 := hu ((1, 0), 0)
  have h3 := hu ((0, 0), 1)
  have h4 := hu ((0, 1), 0)
  rw [pairing_symp] at h1 h2 h3 h4
  simp at h1 h2 h3 h4
  refine Prod.ext (Prod.ext (Complex.ext ?_ ?_) ?_) ?_ <;> simp [h1, h2, h3, h4]

lemma part1 : ∃ σ : Ambient → TwoForm,
    ContDiff ℝ ∞ σ ∧ (∀ x, extDeriv σ x = 0) ∧ ∀ x, Nondegenerate (σ x) := by
  refine ⟨fun _ => symp, contDiff_const, fun x => ?_, fun _ => symp_nondeg⟩
  ext v
  rw [extDeriv_apply (differentiableAt_const _)]
  simp

/-! ### Part 2: the normal frame -/

lemma dot_self (p : Sphere) : dot p.val p.val = 1 := by
  have := p.2
  rw [Complex.normSq_apply] at this
  unfold dot
  linarith [this]

lemma dot_sub_smul (p a q : ℂ × ℝ) (c : ℝ) : dot p (a - c • q) = dot p a - c * dot p q := by
  unfold dot
  simp
  ring

lemma part2 (p : Sphere) (v : Ambient) : ∃! c : ℝ × ℝ,
    Tangent p (v - (c.1 • ((p.val, 0) : Ambient) + c.2 • ((0, 1) : Ambient))) := by
  have key : ∀ c : ℝ × ℝ,
      Tangent p (v - (c.1 • ((p.val, 0) : Ambient) + c.2 • ((0, 1) : Ambient))) ↔
        v.2 - c.2 = 0 ∧ dot p.val v.1 - c.1 = 0 := by
    intro c
    unfold Tangent
    have h1 : (v - (c.1 • ((p.val, 0) : Ambient) + c.2 • ((0, 1) : Ambient))).1
        = v.1 - c.1 • p.val := by simp
    have h2 : (v - (c.1 • ((p.val, 0) : Ambient) + c.2 • ((0, 1) : Ambient))).2
        = v.2 - c.2 := by simp
    rw [h1, h2, dot_sub_smul, dot_self, mul_one]
  refine ⟨(dot p.val v.1, v.2), (key _).2 ⟨by simp, by simp⟩, ?_⟩
  intro c hc
  obtain ⟨h1, h2⟩ := (key c).1 hc
  exact Prod.ext (by simp; linarith) (by simp; linarith)

/-! ### Part 3: hairy ball theorem -/

lemma const_of_exp_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (D : X → ℂ) (hD : Continuous D) (h : ∀ x, Complex.exp (D x) = 1) (x y : X) : D x = D y := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  choose n hn using fun x => Complex.exp_eq_one_iff.1 (h x)
  have him : ∀ x, (D x).im / (2 * Real.pi) = n x := by
    intro x
    rw [hn x]
    simp
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : (Int.cast ∘ n : X → ℝ) = fun x => (D x).im / (2 * Real.pi) := by
      funext x; exact (him x).symm
    rw [this]
    fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := x) (y := y)
  rw [hn x, hn y, this]

/-- Parametrization of the sphere by latitude and longitude. -/
noncomputable def par (q : ℝ × ℝ) : Sphere :=
  ⟨(⟨Real.cos q.1 * Real.cos q.2, Real.cos q.1 * Real.sin q.2⟩, Real.sin q.1), by
    rw [Complex.normSq_mk]
    have h1 := Real.sin_sq_add_cos_sq q.1
    have h2 := Real.sin_sq_add_cos_sq q.2
    show _ + (Real.sin q.1) ^ 2 = 1
    linear_combination (Real.cos q.1) ^ 2 * h2 + h1⟩

lemma continuous_mk' {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : ℂ) := by
  have : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  fun_prop

lemma continuous_par : Continuous par := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk (continuous_mk' ?_ ?_) ?_ <;> fun_prop

/-- Coordinates of a vector in the orthonormal frame given by longitude and latitude. -/
noncomputable def coord (W : ℂ × ℝ) (q : ℝ × ℝ) : ℂ :=
  ⟨-W.1.re * Real.sin q.2 + W.1.im * Real.cos q.2,
   -Real.sin q.1 * (W.1.re * Real.cos q.2 + W.1.im * Real.sin q.2) + Real.cos q.1 * W.2⟩

lemma continuous_coord (U : ℝ × ℝ → ℂ × ℝ) (hU : Continuous U) :
    Continuous fun q => coord (U q) q :=
  continuous_mk' (by fun_prop) (by fun_prop)

lemma coord_ne_zero (W : ℂ × ℝ) (q : ℝ × ℝ) (ht : dot (par q).val W = 0) (hW : W ≠ 0) :
    coord W q ≠ 0 := by
  intro h
  apply hW
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [coord, Complex.zero_re, Complex.zero_im] at h1 h2
  simp only [dot, par] at ht
  have s1 := Real.sin_sq_add_cos_sq q.1
  have s2 := Real.sin_sq_add_cos_sq q.2
  set a := Real.cos q.1
  set b := Real.sin q.1
  set c := Real.cos q.2
  set d := Real.sin q.2
  have ha : W.1.re * c + W.1.im * d = 0 := by
    linear_combination a * ht - b * h2 - (W.1.re * c + W.1.im * d) * s1
  have hb : W.2 = 0 := by
    linear_combination b * ht + a * h2 - W.2 * s1
  have hr : W.1.re = 0 := by linear_combination c * ha - d * h1 - W.1.re * s2
  have hi : W.1.im = 0 := by linear_combination d * ha + c * h1 - W.1.im * s2
  exact Prod.ext (Complex.ext hr hi) hb

lemma exp_I_mul (θ : ℝ) : Complex.exp (Complex.I * θ) = ⟨Real.cos θ, Real.sin θ⟩ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mk_eq_add_mul_I]

lemma winding (G : ℝ → ℂ) (hG : Continuous G) (e : ℂ) (c : ℂ)
    (h : ∀ θ : ℝ, Complex.exp (G θ) * Complex.exp (e * θ) = c) (hc : c ≠ 0) :
    G (2 * Real.pi) - G 0 = -(e * (2 * Real.pi)) := by
  have := const_of_exp_eq_one (fun θ : ℝ => G θ + e * θ - G 0) (by fun_prop) (fun θ => by
    have h0 := h 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    rw [Complex.exp_sub, Complex.exp_add, h θ, h0, div_self hc]) (2 * Real.pi) 0
  simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_self] at this
  push_cast at this
  linear_combination this

theorem hairy (W : Sphere → ℂ × ℝ) (hW : Continuous W) (ht : ∀ p, dot p.val (W p) = 0)
    (h0 : ∀ p, W p ≠ 0) : False := by
  set F : ℝ × ℝ → ℂ := fun q => coord (W (par q)) q with hF
  have hFc : Continuous F := by
    exact continuous_coord _ (hW.comp continuous_par)
  have hF0 : ∀ q, F q ≠ 0 := fun q => coord_ne_zero _ _ (ht _) (h0 _)
  have hsc : IsSimplyConnected (Set.univ : Set (ℝ × ℝ)) := by
    have : ContractibleSpace (Set.univ : Set (ℝ × ℝ)) :=
      (convex_univ (𝕜 := ℝ)).contractibleSpace Set.univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨G, hGc, hG⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hFc.continuousOn (by rintro ⟨q, -, hq⟩; exact hF0 q hq)
  rw [continuousOn_univ] at hGc
  have hG' : ∀ q, Complex.exp (G q) = F q := fun q => hG (Set.mem_univ q)
  have hper : ∀ a, F (a, 2 * Real.pi) = F (a, 0) := by
    intro a
    have : par (a, 2 * Real.pi) = par (a, 0) := by
      apply Subtype.ext; simp [par]
    simp only [hF, this]
    simp [coord]
  have hD := const_of_exp_eq_one (fun a : ℝ => G (a, 2 * Real.pi) - G (a, 0)) (by fun_prop)
    (fun a => by
      show Complex.exp (G (a, 2 * Real.pi) - G (a, 0)) = 1
      rw [Complex.exp_sub, hG', hG', hper, div_self (hF0 _)])
    (Real.pi / 2) (-(Real.pi / 2))
  have hN : ∀ θ, par (Real.pi / 2, θ) = par (Real.pi / 2, 0) := by
    intro θ; apply Subtype.ext; simp [par]
  have hS : ∀ θ, par (-(Real.pi / 2), θ) = par (-(Real.pi / 2), 0) := by
    intro θ; apply Subtype.ext; simp [par]
  have w1 := winding (fun θ => G (Real.pi / 2, θ)) (by fun_prop) Complex.I
    (F (Real.pi / 2, 0)) (fun θ => by
      rw [hG']
      have s := Real.sin_sq_add_cos_sq θ
      simp only [hF, hN θ]
      rw [exp_I_mul]
      apply Complex.ext <;> simp [coord]
      · linear_combination ((W (par (Real.pi / 2, 0))).1.im) * s
      · linear_combination (-(W (par (Real.pi / 2, 0))).1.re) * s) (hF0 _)
  have w2 := winding (fun θ => G (-(Real.pi / 2), θ)) (by fun_prop) (-Complex.I)
    (F (-(Real.pi / 2), 0)) (fun θ => by
      rw [hG']
      have s := Real.sin_sq_add_cos_sq θ
      simp only [hF, hS θ]
      rw [show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring, exp_I_mul]
      apply Complex.ext <;> simp [coord]
      · linear_combination ((W (par (-(Real.pi / 2), 0))).1.im) * s
      · linear_combination ((W (par (-(Real.pi / 2), 0))).1.re) * s) (hF0 _)
  rw [w1, w2] at hD
  have := congrArg Complex.im hD
  simp at this
  linarith [Real.pi_pos]

lemma part3 : ¬ ∃ V : Sphere → Ambient, Continuous V ∧ ∀ p, Tangent p (V p) ∧ V p ≠ 0 := by
  rintro ⟨V, hV, h⟩
  refine hairy (fun p => (V p).1) (by fun_prop) (fun p => (h p).1.2) (fun p hp => (h p).2 ?_)
  exact Prod.ext hp (h p).1.1

/-! ### Part 4: no Lagrangian structure -/

lemma upd (u v w : Ambient) : Function.update ![u, v] 0 w = ![w, v] := by
  funext i; fin_cases i <;> rfl

lemma pairing_add_left (σ : TwoForm) (u u' v : Ambient) :
    pairing σ (u + u') v = pairing σ u v + pairing σ u' v := by
  have := σ.map_update_add ![u, v] 0 u u'
  rwa [upd, upd, upd] at this

lemma pairing_smul_left (σ : TwoForm) (c : ℝ) (u v : Ambient) :
    pairing σ (c • u) v = c * pairing σ u v := by
  have := σ.map_update_smul ![u, v] 0 c u
  rwa [upd, upd] at this

lemma pairing_swap (σ : TwoForm) (u v : Ambient) : pairing σ u v = - pairing σ v u := by
  have := σ.map_swap ![v, u] (i := 0) (j := 1) (by decide)
  have h : (![v, u] ∘ Equiv.swap (0 : Fin 2) 1) = ![u, v] := by
    funext i; fin_cases i <;> simp
  rw [h] at this
  exact this

lemma pairing_add_right (σ : TwoForm) (u v v' : Ambient) :
    pairing σ u (v + v') = pairing σ u v + pairing σ u v' := by
  rw [pairing_swap, pairing_add_left, pairing_swap σ v, pairing_swap σ v']; ring

lemma pairing_smul_right (σ : TwoForm) (c : ℝ) (u v : Ambient) :
    pairing σ u (c • v) = c * pairing σ u v := by
  rw [pairing_swap, pairing_smul_left, pairing_swap σ v]; ring

/-- The two-dimensional tangent plane contains a nonzero vector killed by a functional. -/
lemma exists_tangent_kernel (p : Sphere) (f : ℂ × ℝ → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x) :
    ∃ u : ℂ × ℝ, u ≠ 0 ∧ dot p.val u = 0 ∧ f u = 0 := by
  -- write f as the scalar product with g; the cross product of p and g is then in the kernel
  set g : ℂ × ℝ := (⟨f (1, 0), f (Complex.I, 0)⟩, f (0, 1)) with hg
  have hf : ∀ u, f u = dot g u := by
    intro u
    have : u = u.1.re • ((1 : ℂ), (0 : ℝ)) + (u.1.im • (Complex.I, (0 : ℝ))
        + u.2 • ((0 : ℂ), (1 : ℝ))) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    conv_lhs => rw [this]
    rw [hadd, hadd, hsmul, hsmul, hsmul]
    simp only [dot, hg]
    ring
  by_cases hc : g = dot p.val g • p.val
  · -- any nonzero tangent vector works
    have hall : ∀ u, dot p.val u = 0 → f u = 0 := by
      intro u hu
      rw [hf, hc]
      have : dot (dot p.val g • p.val) u = dot p.val g * dot p.val u := by
        simp [dot]; ring
      rw [this, hu, mul_zero]
    by_cases hz : p.val.1 = 0
    · refine ⟨(1, 0), by simp, ?_, ?_⟩
      · simp [dot, hz]
      · exact hall _ (by simp [dot, hz])
    · have ht : dot p.val (Complex.I * p.val.1, 0) = 0 := by simp [dot]; ring
      exact ⟨(Complex.I * p.val.1, 0), by simp [hz], ht, hall _ ht⟩
  · refine ⟨(⟨p.val.1.im * g.2 - p.val.2 * g.1.im, p.val.2 * g.1.re - p.val.1.re * g.2⟩,
      p.val.1.re * g.1.im - p.val.1.im * g.1.re), ?_, ?_, ?_⟩
    · intro h
      apply hc
      have h1 := congrArg (fun z : ℂ × ℝ => z.1.re) h
      have h2 := congrArg (fun z : ℂ × ℝ => z.1.im) h
      have h3 := congrArg (fun z : ℂ × ℝ => z.2) h
      simp only [Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im] at h1 h2 h3
      have hs := dot_self p
      unfold dot at hs
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
        simp only [dot, Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im,
          smul_eq_mul]
      · linear_combination (-g.1.re) * hs - p.val.1.im * h3 + p.val.2 * h2
      · linear_combination (-g.1.im) * hs + p.val.1.re * h3 - p.val.2 * h1
      · linear_combination (-g.2) * hs - p.val.1.re * h2 + p.val.1.im * h1
    · simp only [dot]; ring
    · rw [hf]; simp only [dot]; ring

lemma part4 : ¬ ∃ σ : Sphere → TwoForm,
    Continuous σ ∧ (∀ p, Nondegenerate (σ p)) ∧
      ∀ p u v, Tangent p u → Tangent p v → pairing (σ p) u v = 0 := by
  rintro ⟨σ, hσ, hnd, hiso⟩
  let e4 : Ambient := (0, 1)
  let g : Sphere → ℂ × ℝ := fun p =>
    (⟨pairing (σ p) ((1, 0), 0) e4, pairing (σ p) ((Complex.I, 0), 0) e4⟩,
      pairing (σ p) ((0, 1), 0) e4)
  have hpc : ∀ u v, Continuous fun p => pairing (σ p) u v := fun u v =>
    (ContinuousAlternatingMap.apply ℝ Ambient ℝ ![u, v]).continuous.comp hσ
  have hg : Continuous g := (continuous_mk' (hpc _ _) (hpc _ _)).prodMk (hpc _ _)
  have hgu : ∀ p (u : ℂ × ℝ), pairing (σ p) (u, 0) e4 = dot (g p) u := by
    intro p u
    have : ((u, 0) : Ambient) = u.1.re • (((1 : ℂ), (0 : ℝ)), (0 : ℝ))
        + (u.1.im • ((Complex.I, (0 : ℝ)), (0 : ℝ))
        + u.2 • (((0 : ℂ), (1 : ℝ)), (0 : ℝ))) := by
      refine Prod.ext (Prod.ext (Complex.ext ?_ ?_) ?_) ?_ <;> simp
    rw [this]
    rw [pairing_add_left, pairing_add_left, pairing_smul_left, pairing_smul_left,
      pairing_smul_left]
    simp only [dot, g]
    ring
  refine hairy (fun p => g p - dot p.val (g p) • p.val) ?_ ?_ ?_
  · have : Continuous fun p : Sphere => dot p.val (g p) := by unfold dot; fun_prop
    fun_prop
  · intro p
    rw [dot_sub_smul, dot_self]; ring
  · intro p h
    have hgp : g p = dot p.val (g p) • p.val := sub_eq_zero.1 h
    obtain ⟨u, hu0, hut, huf⟩ := exists_tangent_kernel p
      (fun x => pairing (σ p) (x, 0) (p.val, 0))
      (fun x y => by
        rw [← pairing_add_left]; simp)
      (fun c x => by
        rw [← pairing_smul_left]; simp)
    apply hu0
    have hzero : ((u, 0) : Ambient) = 0 := by
      apply hnd p
      intro v
      obtain ⟨c, hc, -⟩ := part2 p v
      have hv : v = (v - (c.1 • ((p.val, 0) : Ambient) + c.2 • ((0, 1) : Ambient)))
          + (c.1 • ((p.val, 0) : Ambient) + c.2 • ((0, 1) : Ambient)) := by abel
      rw [hv, pairing_add_right, pairing_add_right, pairing_smul_right, pairing_smul_right,
        hiso p _ _ ⟨rfl, hut⟩ hc]
      have h4 : pairing (σ p) (u, 0) (0, 1) = 0 := by
        have := hgu p u
        rw [hgp] at this
        have h5 : dot (dot p.val (g p) • p.val) u = dot p.val (g p) * dot p.val u := by
          simp [dot]; ring
        rw [h5, hut, mul_zero] at this
        exact this
      rw [h4, huf]; ring
    exact congrArg Prod.fst hzero

end X411W2

theorem OMA.solution : type_of% @OMA.S_mo_446459.main :=
  ⟨X411W2.part1, X411W2.part2, X411W2.part3, X411W2.part4⟩
