import OMAStatements.S_mo_167541
import Mathlib

theorem OMA.W227.intConstAux (f : ℝ → ℝ) (hf : Continuous f) (hint : ∀ x, ∃ n : ℤ, f x = n)
    (a b : ℝ) (hab : a ≤ b) (hle : f a ≤ f b) : f a = f b := by
  by_contra hne
  have hlt : f a < f b := lt_of_le_of_ne hle hne
  obtain ⟨na, hna⟩ := hint a
  obtain ⟨nb, hnb⟩ := hint b
  have hn : na < nb := by
    have : (na : ℝ) < nb := by rw [← hna, ← hnb]; exact hlt
    exact_mod_cast this
  have hmem : (na : ℝ) + 1 / 2 ∈ Set.Icc (f a) (f b) := by
    rw [hna, hnb]
    have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hn
    constructor <;> linarith
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab hf.continuousOn hmem
  obtain ⟨nc, hnc⟩ := hint c
  rw [hnc] at hc
  have h2 : ((2 * nc : ℤ) : ℝ) = ((2 * na + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : 2 * nc = 2 * na + 1 := by exact_mod_cast h2
  omega

theorem OMA.W227.intConst (f : ℝ → ℝ) (hf : Continuous f) (hint : ∀ x, ∃ n : ℤ, f x = n)
    (a b : ℝ) : f a = f b := by
  have hneg : ∀ x, ∃ n : ℤ, -f x = n := fun x => by
    obtain ⟨n, hn⟩ := hint x; exact ⟨-n, by rw [hn]; push_cast; ring⟩
  have key2 : ∀ a b, a ≤ b → f a = f b := by
    intro a b hab
    rcases le_total (f a) (f b) with h | h
    · exact OMA.W227.intConstAux f hf hint a b hab h
    · have := OMA.W227.intConstAux (fun x => -f x) hf.neg hneg a b hab (by linarith)
      linarith
  rcases le_total a b with h | h
  · exact key2 a b h
  · exact (key2 b a h).symm

theorem OMA.W227.expConst (c : ℝ → ℂ) (hc : Continuous c) (h1 : ∀ x, Complex.exp (c x) = 1)
    (a b : ℝ) : c a = c b := by
  have hn : ∀ x, ∃ n : ℤ, c x = n * (2 * Real.pi * Complex.I) := fun x =>
    Complex.exp_eq_one_iff.1 (h1 x)
  have hre : ∀ x, (c x).re = 0 := by
    intro x; obtain ⟨n, hn⟩ := hn x; rw [hn]; simp
  have him : ∀ x, ∃ n : ℤ, (c x).im / (2 * Real.pi) = n := by
    intro x; obtain ⟨n, hn⟩ := hn x; refine ⟨n, ?_⟩; rw [hn]; simp
  have := OMA.W227.intConst (fun x => (c x).im / (2 * Real.pi))
    ((Complex.continuous_im.comp hc).div_const _) him a b
  apply Complex.ext
  · rw [hre, hre]
  · have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp at this
    exact this

theorem OMA.W227.logLift (h : ℝ × ℝ → ℂ) (_hc : Continuous h) (hne : ∀ p, h p ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ p, Complex.exp (L p) = h p := by
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨h p, hne p⟩, by fun_prop⟩
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.log (h 0)) (Subtype.ext (Complex.exp_log (hne 0)))
  refine ⟨F, F.continuous, fun p => ?_⟩
  have := congrArg (fun g => (g p : ℂ)) hF
  simpa [f] using this

/-- The winding of a nonvanishing function on a strip, constant in the angle at a = 1, vanishes. -/
theorem OMA.W227.windZero (h : ℝ × ℝ → ℂ) (hc : Continuous h) (hne : ∀ p, h p ≠ 0)
    (hper : ∀ a, h (a, 2 * Real.pi) = h (a, 0)) (a0 : ℝ) (hconst : ∀ θ, h (a0, θ) = h (a0, 0))
    (L : ℝ × ℝ → ℂ) (hL : Continuous L) (hLe : ∀ p, Complex.exp (L p) = h p) :
    ∀ a, L (a, 2 * Real.pi) = L (a, 0) := by
  have k1 : ∀ a, Complex.exp (L (a, 2 * Real.pi) - L (a, 0)) = 1 := by
    intro a; rw [Complex.exp_sub, hLe, hLe, hper, div_self (hne _)]
  have kc : Continuous fun a => L (a, 2 * Real.pi) - L (a, 0) := by fun_prop
  have k0 : L (a0, 2 * Real.pi) - L (a0, 0) = 0 := by
    have := OMA.W227.expConst (fun θ => L (a0, θ) - L (a0, 0)) (by fun_prop)
      (fun θ => by rw [Complex.exp_sub, hLe, hLe, hconst, div_self (hne _)]) (2 * Real.pi) 0
    simpa using this
  intro a
  have := OMA.W227.expConst _ kc k1 a a0
  rw [k0] at this
  exact sub_eq_zero.1 this

theorem OMA.W227.contTube : Continuous OMA.S_mo_167541.tube := by
  unfold OMA.S_mo_167541.tube
  have : Continuous fun r : unitInterval => Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) :=
    Real.continuous_sqrt.comp (by fun_prop)
  fun_prop

noncomputable def OMA.W227.pt (r : unitInterval) (θ : ℝ) : OMA.S_mo_167541.X :=
  ⟨OMA.S_mo_167541.tube (r, Circle.exp θ), ⟨(r, Circle.exp θ), rfl⟩⟩

theorem OMA.W227.contPt (g : ℝ → unitInterval) (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ => OMA.W227.pt (g p.1) p.2 := by
  unfold OMA.W227.pt
  apply Continuous.subtype_mk
  exact OMA.W227.contTube.comp ((hg.comp continuous_fst).prodMk (Circle.exp.continuous.comp continuous_snd))

theorem OMA.W227.pt_fst (r : unitInterval) (θ : ℝ) : (OMA.W227.pt r θ).1.1 = r := rfl

theorem OMA.W227.pt_snd (r : unitInterval) (θ : ℝ) : (OMA.W227.pt r θ).1.2 =
    (Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) : ℂ) * Complex.exp (θ * Complex.I) := by
  simp [OMA.W227.pt, OMA.S_mo_167541.tube, Circle.coe_exp]

theorem OMA.W227.noSection (s1 s2 : OMA.S_mo_167541.X → ℂ) (h1c : Continuous s1)
    (h2c : Continuous s2) (hnz : ∀ x, s1 x ≠ 0 ∨ s2 x ≠ 0)
    (e1 : ∀ x : OMA.S_mo_167541.X, (starRingEnd ℂ) x.1.2 * s2 x = (1 - (x.1.1 : ℂ)) * s1 x)
    (e2 : ∀ x : OMA.S_mo_167541.X, x.1.2 * s1 x = (x.1.1 : ℂ) * s2 x) : False := by
  let up : ℝ → unitInterval := fun a => Set.projIcc 0 1 zero_le_one (max (1/2) a)
  let lo : ℝ → unitInterval := fun a => Set.projIcc 0 1 zero_le_one (min (1/2) a)
  have upc : Continuous up := continuous_projIcc.comp (by fun_prop)
  have loc : Continuous lo := continuous_projIcc.comp (by fun_prop)
  have up_ge : ∀ a, (1/2 : ℝ) ≤ (up a : ℝ) := by
    intro a
    simp only [up, Set.coe_projIcc]
    apply le_max_of_le_right
    apply le_min (by norm_num) (le_max_left _ _)
  have lo_le : ∀ a, (lo a : ℝ) ≤ 1/2 := by
    intro a
    simp only [lo, Set.coe_projIcc]
    apply max_le (by norm_num)
    exact (min_le_right _ _).trans (min_le_left _ _)
  have up1 : (up 1 : ℝ) = 1 := by simp [up]
  have lo0 : (lo 0 : ℝ) = 0 := by simp [lo]
  have uphalf : up (1/2) = lo (1/2) := by
    apply Subtype.ext; simp [up, lo]
  have uphalfv : (up (1/2) : ℝ) = 1/2 := by
    simp only [up, Set.coe_projIcc, max_self]; norm_num
  let H1 : ℝ × ℝ → ℂ := fun p => s1 (OMA.W227.pt (up p.1) p.2)
  let H2 : ℝ × ℝ → ℂ := fun p => s2 (OMA.W227.pt (lo p.1) p.2)
  have H1c : Continuous H1 := h1c.comp (OMA.W227.contPt up upc)
  have H2c : Continuous H2 := h2c.comp (OMA.W227.contPt lo loc)
  have H1ne : ∀ p, H1 p ≠ 0 := by
    intro p h0
    have hs2 := e2 (OMA.W227.pt (up p.1) p.2)
    simp only [H1] at h0
    rw [h0, mul_zero, OMA.W227.pt_fst] at hs2
    have hne : ((up p.1 : ℝ) : ℂ) ≠ 0 := by
      have := up_ge p.1
      exact_mod_cast (show (up p.1 : ℝ) ≠ 0 by linarith)
    have : s2 (OMA.W227.pt (up p.1) p.2) = 0 := by
      rcases mul_eq_zero.1 hs2.symm with h | h
      · exact absurd h hne
      · exact h
    rcases hnz (OMA.W227.pt (up p.1) p.2) with h | h
    · exact h h0
    · exact h this
  have H2ne : ∀ p, H2 p ≠ 0 := by
    intro p h0
    have hs1 := e1 (OMA.W227.pt (lo p.1) p.2)
    simp only [H2] at h0
    rw [h0, mul_zero, OMA.W227.pt_fst] at hs1
    have hne : (1 - ((lo p.1 : ℝ) : ℂ)) ≠ 0 := by
      have := lo_le p.1
      have : (1 - (lo p.1 : ℝ)) ≠ 0 := by linarith
      exact_mod_cast this
    have : s1 (OMA.W227.pt (lo p.1) p.2) = 0 := by
      rcases mul_eq_zero.1 hs1.symm with h | h
      · exact absurd h hne
      · exact h
    rcases hnz (OMA.W227.pt (lo p.1) p.2) with h | h
    · exact h this
    · exact h h0
  have ptper : ∀ r : unitInterval, OMA.W227.pt r (2 * Real.pi) = OMA.W227.pt r 0 := by
    intro r; simp [OMA.W227.pt]
  have H1per : ∀ a, H1 (a, 2 * Real.pi) = H1 (a, 0) := by
    intro a; simp only [H1]; rw [ptper]
  have H2per : ∀ a, H2 (a, 2 * Real.pi) = H2 (a, 0) := by
    intro a; simp only [H2]; rw [ptper]
  have H1const : ∀ θ, H1 (1, θ) = H1 (1, 0) := by
    intro θ; simp only [H1]
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · rw [OMA.W227.pt_snd, OMA.W227.pt_snd, up1]; simp
  have H2const : ∀ θ, H2 (0, θ) = H2 (0, 0) := by
    intro θ; simp only [H2]
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · rw [OMA.W227.pt_snd, OMA.W227.pt_snd, lo0]; simp
  have Hhalf : ∀ θ, H2 (1/2, θ) = Complex.exp (θ * Complex.I) * H1 (1/2, θ) := by
    intro θ
    simp only [H1, H2]
    rw [← uphalf]
    have := e2 (OMA.W227.pt (up (1/2)) θ)
    rw [OMA.W227.pt_snd, OMA.W227.pt_fst, uphalfv] at this
    have hs : Real.sqrt ((1/2 : ℝ) * (1 - 1/2)) = 1/2 := by
      rw [show (1/2 : ℝ) * (1 - 1/2) = (1/2)^2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs] at this
    push_cast at this
    linear_combination (-2 : ℂ) * this
  obtain ⟨L1, L1c, L1e⟩ := OMA.W227.logLift H1 H1c H1ne
  obtain ⟨L2, L2c, L2e⟩ := OMA.W227.logLift H2 H2c H2ne
  have w1 := OMA.W227.windZero H1 H1c H1ne H1per 1 H1const L1 L1c L1e (1/2)
  have w2 := OMA.W227.windZero H2 H2c H2ne H2per 0 H2const L2 L2c L2e (1/2)
  have hc := OMA.W227.expConst (fun θ => L2 (1/2, θ) - θ * Complex.I - L1 (1/2, θ))
    (by fun_prop)
    (fun θ => by
      rw [Complex.exp_sub, Complex.exp_sub, L1e, L2e, Hhalf]
      field_simp [H1ne (1/2, θ)]
      exact div_self (H1ne _))
    (2 * Real.pi) 0
  rw [w1, w2] at hc
  have : (2 * Real.pi : ℂ) * Complex.I = 0 := by push_cast at hc ⊢; linear_combination -hc
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at this

theorem OMA.W227.conjSymm {R : Type*} [Monoid R] [StarMul R] {p q : R}
    (h : OMA.S_mo_167541.ConjEq p q) : OMA.S_mo_167541.ConjEq q p := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨star u, ?_⟩
  rw [Unitary.coe_star, star_star]
  calc p = (star (u : R) * u) * p * (star (u : R) * u) := by
        rw [Unitary.coe_star_mul_self]; simp
    _ = star (u : R) * (u * p * star (u : R)) * u := by simp only [mul_assoc]

theorem OMA.W227.conjTrans {R : Type*} [Monoid R] [StarMul R] {p q r : R}
    (h1 : OMA.S_mo_167541.ConjEq p q) (h2 : OMA.S_mo_167541.ConjEq q r) :
    OMA.S_mo_167541.ConjEq p r := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  refine ⟨v * u, ?_⟩
  simp only [Submonoid.coe_mul, star_mul, mul_assoc]

theorem OMA.W227.conjZero {R : Type*} [Ring R] [StarMul R] {q : R}
    (h : OMA.S_mo_167541.ConjEq 0 q) : q = 0 := by
  obtain ⟨u, rfl⟩ := h; simp

theorem OMA.W227.conjOne {R : Type*} [Ring R] [StarMul R] {q : R}
    (h : OMA.S_mo_167541.ConjEq 1 q) : q = 1 := by
  obtain ⟨u, rfl⟩ := h; simp

theorem OMA.W227.pigeon {R : Type*} [Monoid R] [StarMul R] (c : Fin 4 → R)
    (hc : ∀ j, IsStarProjection (c j))
    (hn : ∀ j k : Fin 4, j < k → ¬ OMA.S_mo_167541.ConjEq (c j) (c k)) :
    ¬ OMA.S_mo_167541.AtMostClasses R 3 := by
  rintro ⟨reps, _, h⟩
  choose f hf using fun j => h (c j) (hc j)
  have hinj : Function.Injective f := by
    intro j k hjk
    have hjk' : OMA.S_mo_167541.ConjEq (c j) (c k) :=
      OMA.W227.conjTrans (OMA.W227.conjSymm (hf j)) (hjk ▸ hf k)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hn j k hlt hjk'
    · exact hn k j hlt (OMA.W227.conjSymm hjk')
  have := Fintype.card_le_of_injective f hinj
  simp at this

theorem OMA.W227.normX (x : OMA.S_mo_167541.X) :
    (starRingEnd ℂ) x.1.2 * x.1.2 = (x.1.1 : ℂ) * (1 - (x.1.1 : ℂ)) := by
  obtain ⟨⟨r, z⟩, hx⟩ := x.2
  rw [← hx]
  simp only [OMA.S_mo_167541.tube]
  have hz : (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe]; simp
  have hs : (Real.sqrt ((r : ℝ) * (1 - (r : ℝ))))^2 = (r : ℝ) * (1 - (r : ℝ)) :=
    Real.sq_sqrt (mul_nonneg r.2.1 (sub_nonneg.2 r.2.2))
  rw [map_mul, Complex.conj_ofReal]
  have hs' : ((Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) : ℂ))^2 = (r : ℂ) * (1 - (r : ℂ)) := by
    exact_mod_cast hs
  linear_combination (Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) : ℂ)^2 * hz + hs'

noncomputable def OMA.W227.Pm : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat) :=
  ⟨fun x => Matrix.of ![![(x.1.1 : ℂ), (starRingEnd ℂ) x.1.2], ![x.1.2, 1 - (x.1.1 : ℂ)]], by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩

theorem OMA.W227.Pm_apply (x : OMA.S_mo_167541.X) : OMA.W227.Pm x =
    Matrix.of ![![(x.1.1 : ℂ), (starRingEnd ℂ) x.1.2], ![x.1.2, 1 - (x.1.1 : ℂ)]] := rfl

theorem OMA.W227.Pm_proj : IsStarProjection OMA.W227.Pm := by
  constructor
  · show OMA.W227.Pm * OMA.W227.Pm = OMA.W227.Pm
    ext x i j
    have h := OMA.W227.normX x
    rw [ContinuousMap.mul_apply, OMA.W227.Pm_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination h | linear_combination -h | ring
  · show star OMA.W227.Pm = OMA.W227.Pm
    ext x i j
    rw [ContinuousMap.star_apply, OMA.W227.Pm_apply, Matrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp

theorem OMA.W227.notConjEP :
    ¬ OMA.S_mo_167541.ConjEq (ContinuousMap.const OMA.S_mo_167541.X (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]))
      OMA.W227.Pm := by
  rintro ⟨u, hu⟩
  have hPu : OMA.W227.Pm * (u : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat)) =
      (u : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat)) *
        ContinuousMap.const OMA.S_mo_167541.X (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]) := by
    rw [hu, mul_assoc, Unitary.coe_star_mul_self, mul_one]
  have hsu := Unitary.coe_star_mul_self u
  let U : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat) := u
  have Uc : ∀ i j, Continuous fun x => U x i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp U.continuous)
  apply OMA.W227.noSection (fun x => U x 0 0) (fun x => U x 1 0) (Uc 0 0) (Uc 1 0)
  · intro x
    by_contra hcon
    push_neg at hcon
    have := congrArg (fun f : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat) => f x 0 0) hsu
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.star_apply, ContinuousMap.one_apply] at this
    change star (U x 0 0) * U x 0 0 + star (U x 1 0) * U x 1 0 = (1 : OMA.S_mo_167541.Mat) 0 0 at this
    rw [hcon.1, hcon.2] at this
    simp at this
  · intro x
    have := congrArg (fun f : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat) => f x 0 0) hPu
    simp only [ContinuousMap.mul_apply, OMA.W227.Pm_apply, Matrix.mul_apply, Fin.sum_univ_two,
      ContinuousMap.const_apply] at this
    simp at this
    change _ = U x 0 0 at this
    linear_combination this
  · intro x
    have := congrArg (fun f : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat) => f x 1 0) hPu
    simp only [ContinuousMap.mul_apply, OMA.W227.Pm_apply, Matrix.mul_apply, Fin.sum_univ_two,
      ContinuousMap.const_apply] at this
    simp at this
    change _ = U x 1 0 at this
    linear_combination this

theorem OMA.W227.matDiag (p : OMA.S_mo_167541.Mat) (hp : IsStarProjection p) :
    ∃ U : unitary OMA.S_mo_167541.Mat, ∃ μ : Fin 2 → ℂ, (∀ i, μ i = 0 ∨ μ i = 1) ∧
      p = (U : OMA.S_mo_167541.Mat) * Matrix.diagonal μ * star (U : OMA.S_mo_167541.Mat) := by
  have hA : p.IsHermitian := hp.isSelfAdjoint
  let U : unitary OMA.S_mo_167541.Mat := hA.eigenvectorUnitary
  let μ : Fin 2 → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have hspec : p = (U : OMA.S_mo_167541.Mat) * Matrix.diagonal μ * star (U : OMA.S_mo_167541.Mat) := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨U, μ, ?_, hspec⟩
  have hD : Matrix.diagonal μ = star (U : OMA.S_mo_167541.Mat) * p * U := by
    rw [hspec]
    have h1 : star (U : OMA.S_mo_167541.Mat) * (U : OMA.S_mo_167541.Mat) = 1 :=
      Unitary.star_mul_self_of_mem U.2
    calc Matrix.diagonal μ = (star (U : OMA.S_mo_167541.Mat) * U) * Matrix.diagonal μ *
          (star (U : OMA.S_mo_167541.Mat) * U) := by rw [h1]; simp
      _ = _ := by simp only [mul_assoc]
  have hDD : Matrix.diagonal μ * Matrix.diagonal μ = Matrix.diagonal μ := by
    rw [hD]
    have h1 : (U : OMA.S_mo_167541.Mat) * star (U : OMA.S_mo_167541.Mat) = 1 :=
      Unitary.mul_star_self_of_mem U.2
    have hpp : p * p = p := hp.isIdempotentElem
    calc star (U : OMA.S_mo_167541.Mat) * p * U * (star (U : OMA.S_mo_167541.Mat) * p * U)
        = star (U : OMA.S_mo_167541.Mat) * p * ((U : OMA.S_mo_167541.Mat) * star (U : OMA.S_mo_167541.Mat)) * p * U := by
          simp only [mul_assoc]
      _ = star (U : OMA.S_mo_167541.Mat) * p * U := by rw [h1, mul_one, mul_assoc _ p p, hpp]
  intro i
  have := congrArg (fun M : OMA.S_mo_167541.Mat => M i i) hDD
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  have h2 : μ i * (μ i - 1) = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

noncomputable def OMA.W227.Em : OMA.S_mo_167541.Mat := Matrix.of ![![(1 : ℂ), 0], ![0, 0]]

theorem OMA.W227.Em_proj : IsStarProjection OMA.W227.Em := by
  constructor
  · show OMA.W227.Em * OMA.W227.Em = OMA.W227.Em
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [OMA.W227.Em]
  · show star OMA.W227.Em = OMA.W227.Em
    ext i j
    rw [Matrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [OMA.W227.Em]

theorem OMA.W227.matClasses : OMA.S_mo_167541.AtMostClasses OMA.S_mo_167541.Mat 3 := by
  refine ⟨![0, 1, OMA.W227.Em], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact IsStarProjection.zero _
    · exact IsStarProjection.one _
    · exact OMA.W227.Em_proj
  · intro p hp
    obtain ⟨U, μ, hμ, hpU⟩ := OMA.W227.matDiag p hp
    rcases hμ 0 with h0 | h0 <;> rcases hμ 1 with h1 | h1
    · refine ⟨0, U, ?_⟩
      rw [hpU]; congr 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
    · let S : OMA.S_mo_167541.Mat := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
      have hS : S ∈ unitary OMA.S_mo_167541.Mat := by
        rw [Unitary.mem_iff]
        constructor <;>
        · ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply]
          fin_cases i <;> fin_cases j <;> simp [S]
      refine ⟨2, U * ⟨S, hS⟩, ?_⟩
      rw [hpU]
      simp only [Submonoid.coe_mul, star_mul, mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      rw [mul_assoc]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
      fin_cases i <;> fin_cases j <;> simp [S, OMA.W227.Em, h0, h1]
    · refine ⟨2, U, ?_⟩
      rw [hpU]; congr 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, OMA.W227.Em]
    · refine ⟨1, U, ?_⟩
      rw [hpU]; congr 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]

theorem OMA.W227.scalarClasses [ConnectedSpace OMA.S_mo_167541.X] :
    OMA.S_mo_167541.AtMostClasses C(OMA.S_mo_167541.X, ℂ) 2 := by
  refine ⟨![0, 1], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact IsStarProjection.zero _
    · exact IsStarProjection.one _
  · intro p hp
    have hpp : p * p = p := hp.isIdempotentElem
    have h01 : ∀ x, p x = 0 ∨ p x = 1 := by
      intro x
      have := congrArg (fun f : C(OMA.S_mo_167541.X, ℂ) => f x) hpp
      simp only [ContinuousMap.mul_apply] at this
      have h2 : p x * (p x - 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 h2 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    have hcl : IsClopen {x | p x = 1} := by
      constructor
      · exact isClosed_eq p.continuous continuous_const
      · have : {x | p x = 1} = {x | p x = 0}ᶜ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
          rcases h01 x with h | h <;> simp [h]
        rw [this]
        exact (isClosed_eq p.continuous continuous_const).isOpen_compl
    rcases isClopen_iff.1 hcl with h | h
    · refine ⟨0, 1, ?_⟩
      ext x
      have hx : x ∉ {x | p x = 1} := by rw [h]; exact fun h => h
      rcases h01 x with h' | h'
      · simp [h']
      · exact absurd h' hx
    · refine ⟨1, 1, ?_⟩
      ext x
      have hx : x ∈ {x | p x = 1} := by rw [h]; trivial
      simp only [Set.mem_setOf_eq] at hx
      simp [hx]

theorem OMA.W227.final167541 : Nonempty OMA.S_mo_167541.X ∧ CompactSpace OMA.S_mo_167541.X ∧
    ConnectedSpace OMA.S_mo_167541.X ∧
    OMA.S_mo_167541.AtMostClasses C(OMA.S_mo_167541.X, ℂ) 2 ∧
    OMA.S_mo_167541.AtMostClasses OMA.S_mo_167541.Mat 3 ∧
    ¬ OMA.S_mo_167541.AtMostClasses C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat) 3 := by
  have hcomp : CompactSpace OMA.S_mo_167541.X :=
    isCompact_iff_compactSpace.1 (isCompact_range OMA.W227.contTube)
  have hconn : ConnectedSpace OMA.S_mo_167541.X :=
    isConnected_iff_connectedSpace.1 (isConnected_range OMA.W227.contTube)
  refine ⟨⟨OMA.W227.pt 0 0⟩, hcomp, hconn, OMA.W227.scalarClasses, OMA.W227.matClasses, ?_⟩
  let E : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat) :=
    ContinuousMap.const OMA.S_mo_167541.X (Matrix.of ![![(1 : ℂ), 0], ![0, 0]])
  have hE : IsStarProjection E := by
    constructor
    · show E * E = E
      ext x i j
      rw [ContinuousMap.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [E]
    · show star E = E
      ext x i j
      rw [ContinuousMap.star_apply, Matrix.star_apply]
      fin_cases i <;> fin_cases j <;> simp [E]
  let x0 := OMA.W227.pt 0 0
  have hx0 : OMA.W227.Pm x0 = Matrix.of ![![(0 : ℂ), 0], ![0, 1]] := by
    rw [OMA.W227.Pm_apply]
    have h1 : x0.1.1 = 0 := rfl
    have h2 : x0.1.2 = 0 := by rw [OMA.W227.pt_snd]; simp
    rw [h1, h2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have ev : ∀ (f g : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat)) (i j : Fin 2),
      f x0 i j ≠ g x0 i j → f ≠ g := by
    intro f g i j h hfg; exact h (by rw [hfg])
  have hP1 : OMA.W227.Pm x0 0 0 = 0 := by rw [hx0]; simp
  have hP2 : OMA.W227.Pm x0 1 1 = 1 := by rw [hx0]; simp
  apply OMA.W227.pigeon ![0, 1, E, OMA.W227.Pm]
  · intro j
    fin_cases j
    · exact IsStarProjection.zero _
    · exact IsStarProjection.one _
    · exact hE
    · exact OMA.W227.Pm_proj
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> simp at hjk <;> intro hc
    · exact ev (1 : C(OMA.S_mo_167541.X, OMA.S_mo_167541.Mat)) 0 0 0 (by simp)
        (OMA.W227.conjZero hc)
    · exact ev E 0 0 0 (by simp [E]) (OMA.W227.conjZero hc)
    · exact ev OMA.W227.Pm 0 1 1 (by rw [hP2]; simp) (OMA.W227.conjZero hc)
    · exact ev E 1 1 1 (by simp [E]) (OMA.W227.conjOne hc)
    · exact ev OMA.W227.Pm 1 0 0 (by rw [hP1]; simp) (OMA.W227.conjOne hc)
    · exact OMA.W227.notConjEP hc

theorem OMA.solution : type_of% @OMA.S_mo_167541.main := OMA.W227.final167541
