import OMAStatements.S_mo_359553

open OMA.S_mo_359553

namespace OMA359

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev V := E3 × E3 × E3

noncomputable def Nn (x : V) : ℝ := ‖x.1‖ ^ 2 + ‖x.2.1‖ ^ 2 + ‖x.2.2‖ ^ 2

noncomputable def Bf (x z : V) : ℝ :=
  inner ℝ x.1 z.1 + inner ℝ x.2.1 z.2.1 + inner ℝ x.2.2 z.2.2

def Fv (a b : ℝ) (y : V) : V := (a • y.2.1 + b • y.2.2, (-a) • y.1, (-b) • y.1)

lemma Nn_nonneg (x : V) : 0 ≤ Nn x := by unfold Nn; positivity

lemma Nn_eq_zero {x : V} (h : Nn x = 0) : x = 0 := by
  unfold Nn at h
  have h1 : ‖x.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]
  have h2 : ‖x.2.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]
  have h3 : ‖x.2.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]
  have e1 : x.1 = 0 := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h1)
  have e2 : x.2.1 = 0 := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h2)
  have e3 : x.2.2 = 0 := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h3)
  exact Prod.ext e1 (Prod.ext e2 e3)

lemma Fv_smul (a b c : ℝ) (y : V) : Fv a b (c • y) = c • Fv a b y := by
  simp only [Fv, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm c a, smul_comm c b,
    smul_comm c (-a), smul_comm c (-b)]

lemma Fv_sub (a b : ℝ) (y z : V) : Fv a b y - Fv a b z = Fv a b (y - z) := by
  unfold Fv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sub, Prod.snd_sub, smul_sub]; abel
  · simp only [Prod.snd_sub, Prod.fst_sub, smul_sub]
  · simp only [Prod.snd_sub, Prod.fst_sub, smul_sub]

lemma Bf_Fv_self (a b : ℝ) (y : V) : Bf y (Fv a b y) = 0 := by
  simp only [Bf, Fv, inner_add_right, inner_smul_right,
    real_inner_comm y.1 y.2.1, real_inner_comm y.1 y.2.2]
  ring

lemma norm_Fv_le (a b : ℝ) (y : V) : ‖Fv a b y‖ ≤ (|a| + |b|) * ‖y‖ := by
  have h1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have h2 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
  have h3 : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le y.2).trans (norm_snd_le y)
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  simp only [Fv, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · calc ‖a • y.2.1 + b • y.2.2‖ ≤ ‖a • y.2.1‖ + ‖b • y.2.2‖ := norm_add_le _ _
      _ = |a| * ‖y.2.1‖ + |b| * ‖y.2.2‖ := by simp [norm_smul]
      _ ≤ (|a| + |b|) * ‖y‖ := by nlinarith [mul_le_mul_of_nonneg_left h2 ha,
          mul_le_mul_of_nonneg_left h3 hb]
  · calc ‖(-a) • y.1‖ = |a| * ‖y.1‖ := by simp [norm_smul]
      _ ≤ (|a| + |b|) * ‖y‖ := by nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg hb (norm_nonneg y)]
  · calc ‖(-b) • y.1‖ = |b| * ‖y.1‖ := by simp [norm_smul]
      _ ≤ (|a| + |b|) * ‖y‖ := by nlinarith [mul_le_mul_of_nonneg_left h1 hb, mul_nonneg ha (norm_nonneg y)]

lemma norm_sq_le_Nn (x : V) : ‖x‖ ^ 2 ≤ Nn x := by
  unfold Nn
  have : ‖x‖ = ‖x.1‖ ∨ ‖x‖ = ‖x.2.1‖ ∨ ‖x‖ = ‖x.2.2‖ := by
    simp only [Prod.norm_def]
    rcases max_choice ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖) with h | h
    · exact Or.inl h
    · rw [h]; rcases max_choice ‖x.2.1‖ ‖x.2.2‖ with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  rcases this with h | h | h <;> rw [h] <;> nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]

lemma const_of_deriv_zero {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Set.Icc 0 1) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = g 0 := by
  have hc : ContinuousOn g (Set.Icc 0 1) := fun t ht => (hg t ht).continuousWithinAt
  exact constant_of_has_deriv_right_zero hc
    (fun t ht => (hg t (Set.mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))

lemma hd_fst {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {y : ℝ → F × G} {y' : F × G} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u => (y u).1) y'.1 s t :=
  (ContinuousLinearMap.fst ℝ F G).hasFDerivAt.comp_hasDerivWithinAt t h

lemma hd_snd {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {y : ℝ → F × G} {y' : F × G} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u => (y u).2) y'.2 s t :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivWithinAt t h

lemma hd_Nn {y : ℝ → V} {y' : V} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u => Nn (y u)) (2 * Bf (y t) y') s t := by
  have h1 := (hd_fst h).norm_sq
  have h2 := (hd_fst (hd_snd h)).norm_sq
  have h3 := (hd_snd (hd_snd h)).norm_sq
  have := (h1.add h2).add h3
  refine HasDerivWithinAt.congr_deriv (f := fun u => Nn (y u)) this ?_
  unfold Bf
  ring

lemma Nn_const {y y' : ℝ → V}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Set.Icc 0 1) t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, Bf (y t) (y' t) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Nn (y t) = Nn (y 0) := by
  apply const_of_deriv_zero
  intro t ht
  have := hd_Nn (hy t ht)
  rwa [hb t ht, mul_zero] at this


lemma gram (a b : ℝ → ℝ) (γ e₁ e₂ : ℝ → E3)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ (a t • e₁ t + b t • e₂ t) (Set.Icc 0 1) t)
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt e₁ ((-a t) • γ t) (Set.Icc 0 1) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt e₂ ((-b t) • γ t) (Set.Icc 0 1) t)
    (i1 : inner ℝ (γ 0) (γ 0) = 1) (i2 : inner ℝ (e₁ 0) (e₁ 0) = 1) (i3 : inner ℝ (e₂ 0) (e₂ 0) = 1)
    (i4 : inner ℝ (γ 0) (e₁ 0) = 0) (i5 : inner ℝ (γ 0) (e₂ 0) = 0)
    (i6 : inner ℝ (e₁ 0) (e₂ 0) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, inner ℝ (γ t) (γ t) = 1 ∧ inner ℝ (e₁ t) (e₁ t) = 1 ∧
      inner ℝ (e₂ t) (e₂ t) = 1 ∧ inner ℝ (γ t) (e₁ t) = 0 ∧ inner ℝ (γ t) (e₂ t) = 0 ∧
      inner ℝ (e₁ t) (e₂ t) = 0 := by
  set Φ : ℝ → ℝ := fun t =>
    (inner ℝ (γ t) (γ t) - 1) * (inner ℝ (γ t) (γ t) - 1) +
    (inner ℝ (e₁ t) (e₁ t) - 1) * (inner ℝ (e₁ t) (e₁ t) - 1) +
    (inner ℝ (e₂ t) (e₂ t) - 1) * (inner ℝ (e₂ t) (e₂ t) - 1) +
    2 * (inner ℝ (γ t) (e₁ t) * inner ℝ (γ t) (e₁ t) +
      inner ℝ (γ t) (e₂ t) * inner ℝ (γ t) (e₂ t) +
      inner ℝ (e₁ t) (e₂ t) * inner ℝ (e₁ t) (e₂ t)) with hΦ
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ 0 (Set.Icc 0 1) t := by
    intro t ht
    have g1 := (hγ t ht).inner ℝ (hγ t ht)
    have g2 := (h1 t ht).inner ℝ (h1 t ht)
    have g3 := (h2 t ht).inner ℝ (h2 t ht)
    have g4 := (hγ t ht).inner ℝ (h1 t ht)
    have g5 := (hγ t ht).inner ℝ (h2 t ht)
    have g6 := (h1 t ht).inner ℝ (h2 t ht)
    have k := ((((g1.sub_const 1).mul (g1.sub_const 1)).add ((g2.sub_const 1).mul (g2.sub_const 1))).add
      ((g3.sub_const 1).mul (g3.sub_const 1))).add (((g4.mul g4).add (g5.mul g5)).add (g6.mul g6)
        |>.const_mul 2)
    refine HasDerivWithinAt.congr_deriv (f := Φ) k ?_
    have c1 : inner ℝ (e₁ t) (γ t) = inner ℝ (γ t) (e₁ t) := real_inner_comm _ _
    have c2 : inner ℝ (e₂ t) (γ t) = inner ℝ (γ t) (e₂ t) := real_inner_comm _ _
    have c3 : inner ℝ (e₂ t) (e₁ t) = inner ℝ (e₁ t) (e₂ t) := real_inner_comm _ _
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, c1, c2, c3, RCLike.conj_to_real]
    ring
  have hc := const_of_deriv_zero hder
  intro t ht
  have h0 : Φ 0 = 0 := by
    simp only [hΦ, i1, i2, i3, i4, i5, i6]; norm_num
  have hΦt : Φ t = 0 := by rw [hc t ht, h0]
  simp only [hΦ] at hΦt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg (inner ℝ (γ t) (γ t) - 1),
    mul_self_nonneg (inner ℝ (e₁ t) (e₁ t) - 1), mul_self_nonneg (inner ℝ (e₂ t) (e₂ t) - 1),
    mul_self_nonneg (inner ℝ (γ t) (e₁ t)), mul_self_nonneg (inner ℝ (γ t) (e₂ t)),
    mul_self_nonneg (inner ℝ (e₁ t) (e₂ t))]


lemma Bf_smul (c : ℝ) (x z : V) : Bf x (c • z) = c * Bf x z := by
  simp only [Bf, Prod.smul_fst, Prod.smul_snd, inner_smul_right]
  ring

noncomputable def phi (x : V) : V := (4 / (1 + Nn x)) • x

lemma norm_phi_le (x : V) : ‖phi x‖ ≤ 2 := by
  have h0 := Nn_nonneg x
  have h1 := norm_sq_le_Nn x
  have hpos : 0 < 1 + Nn x := by linarith
  unfold phi
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (‖x‖ - 1)]

lemma contDiff_Nn : ContDiff ℝ 1 Nn := by
  unfold Nn
  have h1 : ContDiff ℝ 1 (fun x : V => ‖x.1‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h2 : ContDiff ℝ 1 (fun x : V => ‖x.2.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ 1 (fun x : V => ‖x.2.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)
  exact (h1.add h2).add h3

lemma contDiff_phi : ContDiff ℝ 1 phi := by
  unfold phi
  have hc : ContDiff ℝ 1 (fun x : V => 4 / (1 + Nn x)) := by
    refine contDiff_const.div (contDiff_const.add contDiff_Nn) ?_
    intro x
    have := Nn_nonneg x
    linarith
  exact hc.smul (contDiff_id : ContDiff ℝ 1 (fun x : V => x))

lemma exists_flow (a b : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc 0 1))
    (hb : ContinuousOn b (Set.Icc 0 1)) (x₀ : V) (hx₀ : Nn x₀ = 3) :
    ∃ α : ℝ → V, α 0 = x₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt α (Fv (a t) (b t) (α t)) (Set.Icc 0 1) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.abs.add hb.abs)
  set M : NNReal := C.toNNReal with hMdef
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |a t| + |b t| ≤ (M : ℝ) := by
    intro t ht
    have := hC t ht
    simp only [Pi.add_apply, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by positivity)] at this
    exact this.trans (Real.le_coe_toNNReal C)
  obtain ⟨Kφ, hKφ⟩ := ContDiffOn.exists_lipschitzOnWith (s := Metric.closedBall x₀ ((M * 2 : NNReal) : ℝ))
    contDiff_phi.contDiffOn one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  let f : ℝ → V → V := fun t x => Fv (a t) (b t) (phi x)
  have hPL : IsPicardLindelof f (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) x₀ (M * 2) 0 (M * 2) (M * Kφ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro x hx y hy
      have h1 := hKφ.dist_le_mul x hx y hy
      have h2 := norm_Fv_le (a t) (b t) (phi x - phi y)
      have h3 := hM t ht
      simp only [dist_eq_norm] at h1 ⊢
      simp only [f]
      rw [Fv_sub]
      calc ‖Fv (a t) (b t) (phi x - phi y)‖ ≤ (|a t| + |b t|) * ‖phi x - phi y‖ := h2
        _ ≤ M * ‖phi x - phi y‖ := by gcongr
        _ ≤ M * (Kφ * ‖x - y‖) := by gcongr
        _ = ((M * Kφ : NNReal) : ℝ) * ‖x - y‖ := by push_cast; ring
    · intro x hx
      have : ContinuousOn (fun t => Fv (a t) (b t) (phi x)) (Set.Icc 0 1) := by
        unfold Fv
        fun_prop
      exact this
    · intro t ht x hx
      have h2 := norm_Fv_le (a t) (b t) (phi x)
      have h3 := hM t ht
      have h4 := norm_phi_le x
      simp only [f]
      push_cast
      calc ‖Fv (a t) (b t) (phi x)‖ ≤ (|a t| + |b t|) * ‖phi x‖ := h2
        _ ≤ M * 2 := by
          have := abs_nonneg (a t)
          have := abs_nonneg (b t)
          nlinarith [norm_nonneg (phi x)]
    · simp
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0' : α 0 = x₀ := hα0
  have hbf : ∀ t ∈ Set.Icc (0 : ℝ) 1, Bf (α t) (f t (α t)) = 0 := by
    intro t ht
    simp only [f, phi, Fv_smul, Bf_smul, Bf_Fv_self, mul_zero]
  have hN := Nn_const hα hbf
  refine ⟨α, hα0', fun t ht => ?_⟩
  have hNt : Nn (α t) = 3 := by rw [hN t ht, hα0', hx₀]
  have : phi (α t) = α t := by
    simp only [phi, hNt]; norm_num
  have h := hα t ht
  simpa only [f, this] using h


lemma norm_eq_one_of_inner {x : E3} (h : inner ℝ x x = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp h

lemma inner_self_of_norm {x : E3} (h : ‖x‖ = 1) : inner ℝ x x = 1 := by
  rw [real_inner_self_eq_norm_sq, h]; norm_num

lemma horiz_ode (w : ℝ → EuclideanSpace ℝ (Fin 2)) (γ e₁ e₂ : ℝ → E3)
    (h : IsHorizontalLift w γ e₁ e₂) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => ((γ s, e₁ s, e₂ s) : V))
      (Fv (derivWithin w (Set.Icc 0 1) t 0) (derivWithin w (Set.Icc 0 1) t 1) (γ t, e₁ t, e₂ t))
      (Set.Icc 0 1) t := by
  obtain ⟨hn, hd, hc⟩ := h
  intro t ht
  obtain ⟨c₁, c₂, d₁, d₂⟩ := hc t ht
  obtain ⟨n1, n2, n3, o1, o2, o3⟩ := hn t ht
  have hg := hd t ht
  have u1 := (uniqueDiffOn_Icc zero_lt_one) t ht
  have s1 := hg.inner ℝ d₁
  have s2 := hg.inner ℝ d₂
  have z1 : HasDerivWithinAt (fun s => inner ℝ (γ s) (e₁ s)) 0 (Set.Icc 0 1) t :=
    (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ)).congr
      (fun s hs => (hn s hs).2.2.2.1) o1
  have z2 : HasDerivWithinAt (fun s => inner ℝ (γ s) (e₂ s)) 0 (Set.Icc 0 1) t :=
    (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ)).congr
      (fun s hs => (hn s hs).2.2.2.2.1) o2
  have eq1 := u1.eq_deriv _ s1 z1
  have eq2 := u1.eq_deriv _ s2 z2
  have i1 := inner_self_of_norm n1
  have i2 := inner_self_of_norm n2
  have i3 := inner_self_of_norm n3
  have c3 : inner ℝ (e₂ t) (e₁ t) = 0 := by rw [real_inner_comm]; exact o3
  simp only [inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real, i1, i2, i3, c3,
    o3] at eq1 eq2
  have hc₁ : c₁ = -(derivWithin w (Set.Icc 0 1) t 0) := by linarith
  have hc₂ : c₂ = -(derivWithin w (Set.Icc 0 1) t 1) := by linarith
  rw [hc₁] at d₁
  rw [hc₂] at d₂
  exact hg.prodMk (d₁.prodMk d₂)

lemma unique_lift (w : ℝ → EuclideanSpace ℝ (Fin 2)) (α : ℝ → V) (γ e₁ e₂ : ℝ → E3)
    (hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt α
      (Fv (derivWithin w (Set.Icc 0 1) t 0) (derivWithin w (Set.Icc 0 1) t 1) (α t))
      (Set.Icc 0 1) t)
    (h : IsHorizontalLift w γ e₁ e₂) (h0 : (γ 0, e₁ 0, e₂ 0) = α 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t, e₁ t, e₂ t) = α t := by
  have hy := horiz_ode w γ e₁ e₂ h
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => ((γ s, e₁ s, e₂ s) : V) - α s)
      (Fv (derivWithin w (Set.Icc 0 1) t 0) (derivWithin w (Set.Icc 0 1) t 1)
        (((γ t, e₁ t, e₂ t) : V) - α t)) (Set.Icc 0 1) t := by
    intro t ht
    have := (hy t ht).sub (hα t ht)
    rwa [Fv_sub] at this
  have hN := Nn_const hD (fun t _ => Bf_Fv_self _ _ _)
  intro t ht
  have h1 : Nn (((γ t, e₁ t, e₂ t) : V) - α t) = 0 := by
    rw [hN t ht]
    simp only [h0, sub_self]
    unfold Nn; simp
  exact sub_eq_zero.mp (Nn_eq_zero h1)


lemma energy_eq (x y : E3) (a b : ℝ)
    (h1 : ‖x‖ = 1) (h2 : ‖y‖ = 1) (h3 : inner ℝ x y = 0)
    (v : EuclideanSpace ℝ (Fin 2)) (hv0 : v 0 = a) (hv1 : v 1 = b) :
    ‖a • x + b • y‖ = ‖v‖ := by
  have hx := inner_self_of_norm h1
  have hy := inner_self_of_norm h2
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm]; exact h3
  have e1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hx, hy, h3, hyx]
    ring
  have e2 : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0, hv1]
    simp [sq_abs]
  have := e1.trans e2.symm
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

end OMA359

theorem OMA.solution : type_of% @OMA.S_mo_359553.main := by
  intro w hw p a₁ a₂ hp h1 h2 i1 i2 i3
  have hS : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu : ContinuousOn (derivWithin w (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hw.continuousOn_derivWithin hS le_rfl
  have ha : ContinuousOn (fun t => derivWithin w (Set.Icc 0 1) t 0) (Set.Icc 0 1) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hu
  have hb : ContinuousOn (fun t => derivWithin w (Set.Icc 0 1) t 1) (Set.Icc 0 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hu
  have hN : OMA359.Nn ((p, a₁, a₂) : OMA359.V) = 3 := by
    simp [OMA359.Nn, hp, h1, h2]; norm_num
  obtain ⟨α, hα0, hα⟩ := OMA359.exists_flow _ _ ha hb _ hN
  have hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (α s).1)
      (derivWithin w (Set.Icc 0 1) t 0 • (α t).2.1 + derivWithin w (Set.Icc 0 1) t 1 • (α t).2.2)
      (Set.Icc 0 1) t := fun t ht => OMA359.hd_fst (hα t ht)
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (α s).2.1)
      ((-derivWithin w (Set.Icc 0 1) t 0) • (α t).1) (Set.Icc 0 1) t :=
    fun t ht => OMA359.hd_fst (OMA359.hd_snd (hα t ht))
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => (α s).2.2)
      ((-derivWithin w (Set.Icc 0 1) t 1) • (α t).1) (Set.Icc 0 1) t :=
    fun t ht => OMA359.hd_snd (OMA359.hd_snd (hα t ht))
  have hα0' : (α 0).1 = p ∧ (α 0).2.1 = a₁ ∧ (α 0).2.2 = a₂ := by
    rw [hα0]; exact ⟨rfl, rfl, rfl⟩
  have hg := OMA359.gram _ _ (fun s => (α s).1) (fun s => (α s).2.1) (fun s => (α s).2.2)
    hγ hd1 hd2
    (by simp only [hα0'.1]; exact OMA359.inner_self_of_norm hp)
    (by simp only [hα0'.2.1]; exact OMA359.inner_self_of_norm h1)
    (by simp only [hα0'.2.2]; exact OMA359.inner_self_of_norm h2)
    (by simp only [hα0'.1, hα0'.2.1]; exact i1)
    (by simp only [hα0'.1, hα0'.2.2]; exact i2)
    (by simp only [hα0'.2.1, hα0'.2.2]; exact i3)
  have hlift : IsHorizontalLift w (fun s => (α s).1) (fun s => (α s).2.1) (fun s => (α s).2.2) := by
    refine ⟨?_, hγ, ?_⟩
    · intro t ht
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg t ht
      exact ⟨OMA359.norm_eq_one_of_inner g1, OMA359.norm_eq_one_of_inner g2,
        OMA359.norm_eq_one_of_inner g3, g4, g5, g6⟩
    · intro t ht
      exact ⟨_, _, hd1 t ht, hd2 t ht⟩
  refine ⟨fun s => (α s).1, fun s => (α s).2.1, fun s => (α s).2.2, ⟨hα0'.1, hα0'.2.1, hα0'.2.2⟩,
    hlift, ?_, ?_⟩
  · intro t ht
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg t ht
    have hder := (hγ t ht).derivWithin (hS t ht)
    rw [hder]
    exact OMA359.energy_eq _ _ _ _ (OMA359.norm_eq_one_of_inner g2)
      (OMA359.norm_eq_one_of_inner g3) g6 _ rfl rfl
  · intro γ' e₁' e₂' j0 j1 j2 hl t ht
    have := OMA359.unique_lift w α γ' e₁' e₂' hα hl (by rw [hα0, j0, j1, j2]) t ht
    exact ⟨congrArg Prod.fst this, congrArg (fun z => z.2.1) this, congrArg (fun z => z.2.2) this⟩
