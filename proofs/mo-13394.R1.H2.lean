import OMAReductions.R_mo_13394_R1
import Mathlib

/-!
Step mo-13394.R1.H2: Pietsch factorization at p = 2.

Statement: a bounded operator L : X -> Y between real Banach spaces that is absolutely
2-summing factors as L = p o q through a real Hilbert space H, where q : X -> H has dense
range and is itself 2-summing.

Proof (measure free version of the Pietsch domination theorem).
Let B be the closed unit ball of the dual of X and E the Banach space of bounded continuous
real functions on B. For x, y in X let ev2 x y in E be the function t |-> t x * t y.
* P = functions bounded below by a positive constant: an open convex set.
* S = functions of the form sum_i (|L x_i|^2 - C * (t x_i)^2): a convex cone, disjoint
  from P by the 2-summing hypothesis.
The geometric Hahn-Banach theorem gives a continuous linear functional f on E that is
negative on P and nonnegative on S. Then -f is a positive functional, and
b(x, y) = -f (ev2 x y) is a positive semidefinite symmetric bilinear form on X with
|L x|^2 * (-f 1) <= C * b(x, x) and sum_i b(x_i, x_i) <= (-f 1) * sup_t sum_i (t x_i)^2.
H is the Hausdorff completion of X with the seminorm of b, q is the canonical map and
p is the extension of L by continuity.
-/

namespace A9Pietsch

/-- Elementary: from a^2 <= D * b^2 deduce a <= (D + 1) * b. -/
theorem le_of_sq_le (a b D : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h : a ^ 2 ≤ D * b ^ 2) : a ≤ (D + 1) * b := by
  by_contra hcon
  have hlt : (D + 1) * b < a := not_le.mp hcon
  have h1 : 0 ≤ (D + 1) * b := mul_nonneg (by linarith) hb
  have h2 : ((D + 1) * b) ^ 2 < a ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hlt) (lt_of_le_of_lt h1 hlt),
      mul_nonneg h1 (sub_nonneg.2 hlt.le)]
  have h3 : D * b ^ 2 ≤ ((D + 1) * b) ^ 2 := by
    nlinarith [mul_nonneg hD (sq_nonneg b), sq_nonneg b,
      mul_nonneg (mul_nonneg hD hD) (sq_nonneg b)]
  linarith

/-- Hilbert space attached to a positive semidefinite form, with the factorization of a
linear map dominated by the form. -/
theorem factor_core (V Y : Type) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (c : PreInnerProductSpace.Core ℝ V) (L : V →ₗ[ℝ] Y) (D : ℝ) (hD : 0 ≤ D)
    (hL : ∀ v, ‖L v‖ ^ 2 ≤ D * c.inner v v) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (j : V →ₗ[ℝ] H) (p : H →L[ℝ] Y),
      DenseRange j ∧ (∀ v, p (j v) = L v) ∧ ∀ v, ‖j v‖ ^ 2 = c.inner v v := by
  let _i1 : SeminormedAddCommGroup V :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := V) (c := c)
  let _i2 : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  have hn : ∀ v : V, ‖v‖ ^ 2 = c.inner v v := fun v => by
    have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) v
    exact h
  let Lc : V →L[ℝ] Y := L.mkContinuous (D + 1) (fun v => by
    apply le_of_sq_le _ _ D (norm_nonneg _) (norm_nonneg _) hD
    rw [hn v]
    exact hL v)
  let e : V →L[ℝ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have he1 : DenseRange e :=
    show DenseRange ((↑) : V → UniformSpace.Completion V) from
      UniformSpace.Completion.denseRange_coe
  have he2 : IsUniformInducing e :=
    show IsUniformInducing ((↑) : V → UniformSpace.Completion V) from
      UniformSpace.Completion.isUniformInducing_coe V
  refine ⟨UniformSpace.Completion V, inferInstance, inferInstance, inferInstance,
    (e : V →ₗ[ℝ] UniformSpace.Completion V), Lc.extend e, he1, ?_, ?_⟩
  · intro v
    exact ContinuousLinearMap.extend_eq Lc he1 he2 v
  · intro v
    show ‖(v : UniformSpace.Completion V)‖ ^ 2 = _
    rw [UniformSpace.Completion.norm_coe, hn]

/-- The closed unit ball of the dual, as a type. -/
abbrev Ball (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Type :=
  {f : X →L[ℝ] ℝ // ‖f‖ ≤ 1}

section basics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem ball_abs_le (t : Ball X) (x : X) : |t.1 x| ≤ ‖x‖ := by
  have h := t.1.le_opNorm x
  rw [Real.norm_eq_abs] at h
  calc |t.1 x| ≤ ‖t.1‖ * ‖x‖ := h
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right t.2 (norm_nonneg x)
    _ = ‖x‖ := one_mul _

theorem ball_mul_le (t : Ball X) (x : X) : t.1 x * t.1 x ≤ ‖x‖ ^ 2 := by
  have h := abs_le.mp (ball_abs_le t x)
  nlinarith [mul_nonneg (sub_nonneg.2 h.2) (by linarith [h.1] : (0 : ℝ) ≤ ‖x‖ + t.1 x)]

/-- The bounded continuous function t |-> t x * t y on the dual ball. -/
noncomputable def ev2 (x y : X) : BoundedContinuousFunction (Ball X) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ball X => t.1 x * t.1 y)
    (by fun_prop)
    (‖x‖ * ‖y‖)
    (fun t => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ball_abs_le t x) (ball_abs_le t y) (abs_nonneg _) (norm_nonneg _))

theorem ev2_apply (x y : X) (t : Ball X) : ev2 x y t = t.1 x * t.1 y := rfl

theorem ev2_comm (x y : X) : ev2 x y = ev2 y x := by
  ext t
  rw [ev2_apply, ev2_apply, mul_comm]

theorem ev2_add_left (x y z : X) : ev2 (x + y) z = ev2 x z + ev2 y z := by
  ext t
  show t.1 (x + y) * t.1 z = t.1 x * t.1 z + t.1 y * t.1 z
  rw [map_add]
  ring

theorem ev2_smul_left (r : ℝ) (x y : X) : ev2 (r • x) y = r • ev2 x y := by
  ext t
  show t.1 (r • x) * t.1 y = r * (t.1 x * t.1 y)
  rw [map_smul, smul_eq_mul]
  ring

/-- Evaluation at a point of the ball, as a linear map. -/
noncomputable def evl (t : Ball X) : BoundedContinuousFunction (Ball X) ℝ →ₗ[ℝ] ℝ where
  toFun g := g t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sum_ev2_apply {ι : Type} (s : Finset ι) (x : ι → X) (t : Ball X) :
    (∑ i ∈ s, ev2 (x i) (x i)) t = ∑ i ∈ s, (t.1 (x i)) ^ 2 := by
  show evl t (∑ i ∈ s, ev2 (x i) (x i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    show t.1 (x i) * t.1 (x i) = _
    ring)

variable (X) in
/-- The constant function one. -/
noncomputable def one1 : BoundedContinuousFunction (Ball X) ℝ :=
  BoundedContinuousFunction.const (Ball X) (1 : ℝ)

variable (X) in
/-- Functions bounded below by a positive constant. -/
abbrev Pset : Set (BoundedContinuousFunction (Ball X) ℝ) :=
  {g | ∃ ε : ℝ, 0 < ε ∧ ∀ t : Ball X, ε ≤ g t}

theorem Pset_convex : Convex ℝ (Pset X) := by
  rintro g ⟨ε₁, hε₁, h1⟩ k ⟨ε₂, hε₂, h2⟩ a b ha hb hab
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t => ?_⟩
  show min ε₁ ε₂ ≤ a * g t + b * k t
  have e : min ε₁ ε₂ = a * min ε₁ ε₂ + b * min ε₁ ε₂ := by rw [← add_mul, hab, one_mul]
  have i1 : a * min ε₁ ε₂ ≤ a * g t :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (h1 t)) ha
  have i2 : b * min ε₁ ε₂ ≤ b * k t :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (h2 t)) hb
  linarith

theorem Pset_isOpen : IsOpen (Pset X) := by
  rw [Metric.isOpen_iff]
  rintro g ⟨ε, hε, h1⟩
  refine ⟨ε / 2, half_pos hε, fun k hk => ?_⟩
  refine ⟨ε / 2, half_pos hε, fun t => ?_⟩
  have hd : dist (k t) (g t) ≤ dist k g := BoundedContinuousFunction.dist_coe_le_dist t
  rw [Real.dist_eq] at hd
  have hlt : dist k g < ε / 2 := Metric.mem_ball.mp hk
  have h3 := abs_le.mp (hd.trans hlt.le)
  linarith [h1 t, h3.1]

theorem one_mem_P : one1 X ∈ Pset X :=
  ⟨1, one_pos, fun _ => by
    show (1 : ℝ) ≤ 1
    exact le_refl _⟩

end basics

section cone

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (C : ℝ)

/-- The test function attached to a finite family. -/
noncomputable def gfam (ι : Type) (s : Finset ι) (x : ι → X) :
    BoundedContinuousFunction (Ball X) ℝ :=
  ∑ i ∈ s, (‖L (x i)‖ ^ 2 • one1 X - C • ev2 (x i) (x i))

/-- The convex cone of test functions. -/
abbrev Sset : Set (BoundedContinuousFunction (Ball X) ℝ) :=
  {g | ∃ (ι : Type) (s : Finset ι) (x : ι → X), g = gfam L C ι s x}

theorem gfam_apply (ι : Type) (s : Finset ι) (x : ι → X) (t : Ball X) :
    gfam L C ι s x t = ∑ i ∈ s, (‖L (x i)‖ ^ 2 - C * (t.1 (x i) * t.1 (x i))) := by
  show evl t (gfam L C ι s x) = _
  unfold gfam
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show ‖L (x i)‖ ^ 2 * 1 - C * (t.1 (x i) * t.1 (x i)) = _
  ring

theorem zero_mem_S : (0 : BoundedContinuousFunction (Ball X) ℝ) ∈ Sset L C :=
  ⟨Empty, ∅, fun e => e.elim, by
    unfold gfam
    rw [Finset.sum_empty]⟩

theorem S_smul {r : ℝ} (hr : 0 ≤ r) {g : BoundedContinuousFunction (Ball X) ℝ}
    (hg : g ∈ Sset L C) : r • g ∈ Sset L C := by
  obtain ⟨ι, s, x, rfl⟩ := hg
  refine ⟨ι, s, fun i => Real.sqrt r • x i, ?_⟩
  unfold gfam
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ext t
  show r * (‖L (x i)‖ ^ 2 * 1 - C * (t.1 (x i) * t.1 (x i))) =
    ‖L (Real.sqrt r • x i)‖ ^ 2 * 1 -
      C * (t.1 (Real.sqrt r • x i) * t.1 (Real.sqrt r • x i))
  have h2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
  have h3 : ‖L (Real.sqrt r • x i)‖ ^ 2 = r * ‖L (x i)‖ ^ 2 := by
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  have h4 : t.1 (Real.sqrt r • x i) = Real.sqrt r * t.1 (x i) := by
    rw [map_smul, smul_eq_mul]
  rw [h3, h4]
  linear_combination (C * (t.1 (x i) * t.1 (x i))) * h2

theorem S_add {g k : BoundedContinuousFunction (Ball X) ℝ}
    (hg : g ∈ Sset L C) (hk : k ∈ Sset L C) : g + k ∈ Sset L C := by
  obtain ⟨ι₁, s₁, x₁, rfl⟩ := hg
  obtain ⟨ι₂, s₂, x₂, rfl⟩ := hk
  refine ⟨ι₁ ⊕ ι₂, s₁.disjSum s₂, Sum.elim x₁ x₂, ?_⟩
  unfold gfam
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

theorem Sset_convex : Convex ℝ (Sset L C) := by
  intro g hg k hk a b ha hb _
  exact S_add L C (S_smul L C ha hg) (S_smul L C hb hk)

theorem PS_disjoint (hC : 0 < C)
    (hsum : ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
        ∑ i ∈ s, ‖L (x i)‖ ^ 2 ≤ C * M) :
    Disjoint (Pset X) (Sset L C) := by
  rw [Set.disjoint_left]
  rintro g ⟨ε, hε, h1⟩ ⟨ι, s, x, rfl⟩
  have key : ∀ t : Ball X,
      ε ≤ (∑ i ∈ s, ‖L (x i)‖ ^ 2) - C * ∑ i ∈ s, (t.1 (x i)) ^ 2 := by
    intro t
    have h := h1 t
    rw [gfam_apply, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    have e : ∑ i ∈ s, t.1 (x i) * t.1 (x i) = ∑ i ∈ s, (t.1 (x i)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (sq _).symm)
    rw [e] at h
    exact h
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ i ∈ s, ‖L (x i)‖ ^ 2 := ⟨_, rfl⟩
  rw [← hA] at key
  obtain ⟨t0, ht0⟩ : ∃ t0 : Ball X, t0.1 = 0 := ⟨⟨0, by simp⟩, rfl⟩
  have h0 : ε ≤ A := by
    have h := key t0
    have hz : ∑ i ∈ s, (t0.1 (x i)) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [ht0]; simp)
    rw [hz, mul_zero, sub_zero] at h
    exact h
  have hC0 : C ≠ 0 := hC.ne'
  have hM : 0 ≤ (A - ε) / C := div_nonneg (by linarith) hC.le
  have hle := hsum ι s x ((A - ε) / C) hM (fun f hf => by
    have h : ε ≤ A - C * ∑ i ∈ s, (f (x i)) ^ 2 := key ⟨f, hf⟩
    rw [le_div_iff₀ hC]
    linarith)
  rw [← hA] at hle
  have hCM : C * ((A - ε) / C) = A - ε := by
    field_simp
  rw [hCM] at hle
  linarith

end cone

/-- Pietsch factorization, with a positive 2-summing constant. -/
theorem pietsch_core (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y)
    (C : ℝ) (hC : 0 < C)
    (hsum : ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
        ∑ i ∈ s, ‖L (x i)‖ ^ 2 ≤ C * M) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (q : X →L[ℝ] H) (p : H →L[ℝ] Y), DenseRange q ∧ L = p.comp q ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
        (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
          ∑ i ∈ s, ‖q (x i)‖ ^ 2 ≤ K * M := by
  obtain ⟨f, u, hfP, hfS⟩ := geometric_hahn_banach_open (Pset_convex (X := X))
    (Pset_isOpen (X := X)) (Sset_convex L C) (PS_disjoint L C hC hsum)
  have hu : u ≤ 0 := by
    have h := hfS 0 (zero_mem_S L C)
    rwa [map_zero] at h
  have hone : f (one1 X) < 0 := lt_of_lt_of_le (hfP _ one_mem_P) hu
  have hS0 : ∀ b ∈ Sset L C, 0 ≤ f b := by
    intro b hb
    by_contra hcon
    have hneg : f b < 0 := not_le.mp hcon
    have hne : f b ≠ 0 := hneg.ne
    have hr : 0 ≤ u / f b + 1 := by
      have h5 := div_nonneg_of_nonpos hu hneg.le
      linarith
    have h := hfS _ (S_smul L C hr hb)
    rw [map_smul, smul_eq_mul] at h
    have h3 : (u / f b + 1) * f b = u + f b := by
      rw [add_mul, one_mul, div_mul_cancel₀ u hne]
    linarith
  have hpos : ∀ g : BoundedContinuousFunction (Ball X) ℝ, (∀ t, 0 ≤ g t) → f g ≤ 0 := by
    intro g hg
    by_contra hcon
    have hneg : 0 < f g := not_le.mp hcon
    have hne2 : (2 * (-(f (one1 X)))) ≠ 0 := (by linarith : (0 : ℝ) < 2 * (-(f (one1 X)))).ne'
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = f g / (2 * (-(f (one1 X)))) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by
      rw [hε]
      exact div_pos hneg (by linarith)
    have hmul : ε * (2 * (-(f (one1 X)))) = f g := by
      rw [hε]
      exact div_mul_cancel₀ _ hne2
    have hmem : g + ε • one1 X ∈ Pset X := ⟨ε, hεpos, fun t => by
      show ε ≤ g t + ε * 1
      linarith [hg t]⟩
    have h := hfP _ hmem
    rw [map_add, map_smul, smul_eq_mul] at h
    linarith
  have hnn : ∀ x : X, 0 ≤ -(f (ev2 x x)) := fun x => by
    have h := hpos (ev2 x x) (fun t => by
      rw [ev2_apply]
      exact mul_self_nonneg _)
    linarith
  obtain ⟨c, hc⟩ : ∃ c : PreInnerProductSpace.Core ℝ X,
      ∀ x y : X, c.inner x y = -(f (ev2 x y)) :=
    ⟨{ inner := fun x y => -(f (ev2 x y))
       conj_inner_symm := fun x y => by
         show (starRingEnd ℝ) (-(f (ev2 y x))) = -(f (ev2 x y))
         rw [conj_trivial, ev2_comm]
       re_inner_nonneg := fun x => by
         show 0 ≤ RCLike.re (-(f (ev2 x x)))
         rw [RCLike.re_to_real]
         exact hnn x
       add_left := fun x y z => by
         show -(f (ev2 (x + y) z)) = -(f (ev2 x z)) + -(f (ev2 y z))
         rw [ev2_add_left, map_add]
         ring
       smul_left := fun x y r => by
         show -(f (ev2 (r • x) y)) = (starRingEnd ℝ) r * -(f (ev2 x y))
         rw [ev2_smul_left, map_smul, smul_eq_mul, conj_trivial]
         ring }, fun _ _ => rfl⟩
  have hdom : ∀ x : X, ‖L x‖ ^ 2 * (-(f (one1 X))) ≤ C * (-(f (ev2 x x))) := by
    intro x
    have hmem : (‖L x‖ ^ 2 • one1 X - C • ev2 x x) ∈ Sset L C :=
      ⟨Unit, {()}, fun _ => x, by
        unfold gfam
        rw [Finset.sum_singleton]⟩
    have h := hS0 _ hmem
    simp only [map_sub, map_smul, smul_eq_mul] at h
    linarith
  have hfone : (0 : ℝ) < -(f (one1 X)) := by linarith
  have hD : 0 ≤ C / (-(f (one1 X))) := div_nonneg hC.le hfone.le
  have hL : ∀ v : X, ‖(L : X →ₗ[ℝ] Y) v‖ ^ 2 ≤ C / (-(f (one1 X))) * c.inner v v := by
    intro v
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ hfone]
    exact hdom v
  obtain ⟨H, instH1, instH2, instH3, j, p, hdense, hpj, hnorm⟩ :=
    factor_core X Y c (L : X →ₗ[ℝ] Y) (C / (-(f (one1 X)))) hD hL
  have hbd : ∀ x : X, -(f (ev2 x x)) ≤ (-(f (one1 X))) * ‖x‖ ^ 2 := by
    intro x
    have h := hpos (‖x‖ ^ 2 • one1 X - ev2 x x) (fun t => by
      show 0 ≤ ‖x‖ ^ 2 * 1 - t.1 x * t.1 x
      linarith [ball_mul_le t x])
    simp only [map_sub, map_smul, smul_eq_mul] at h
    linarith
  have hN2 : ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ),
      (∀ t : Ball X, ∑ i ∈ s, (t.1 (x i)) ^ 2 ≤ M) →
      ∑ i ∈ s, -(f (ev2 (x i) (x i))) ≤ (-(f (one1 X))) * M := by
    intro ι s x M hM
    have h := hpos (M • one1 X - ∑ i ∈ s, ev2 (x i) (x i)) (fun t => by
      show 0 ≤ M * 1 - (∑ i ∈ s, ev2 (x i) (x i)) t
      rw [sum_ev2_apply]
      linarith [hM t])
    simp only [map_sub, map_smul, map_sum, smul_eq_mul] at h
    rw [Finset.sum_neg_distrib]
    linarith
  let q : X →L[ℝ] H := j.mkContinuous (-(f (one1 X)) + 1) (fun x =>
    le_of_sq_le _ _ _ (norm_nonneg _) (norm_nonneg _) hfone.le (by
      rw [hnorm, hc]
      exact hbd x))
  refine ⟨H, instH1, instH2, instH3, q, p, hdense, ?_, -(f (one1 X)), hfone.le, ?_⟩
  · ext x
    show L x = p (j x)
    exact (hpj x).symm
  · intro ι s x M _ hx
    calc ∑ i ∈ s, ‖q (x i)‖ ^ 2 = ∑ i ∈ s, -(f (ev2 (x i) (x i))) :=
          Finset.sum_congr rfl (fun i _ => by
            show ‖j (x i)‖ ^ 2 = _
            rw [hnorm, hc])
      _ ≤ (-(f (one1 X))) * M := hN2 ι s x M (fun t => hx t.1 t.2)

end A9Pietsch

theorem OMA.solution : OMA.R_mo_13394_R1.H2 := by
  intro X Y instX1 instX2 instX3 instY1 instY2 instY3 L hL
  obtain ⟨C, hC, hsum⟩ := hL
  exact A9Pietsch.pietsch_core X Y L (C + 1) (by linarith)
    (fun ι s x M hM hf => (hsum ι s x M hM hf).trans
      (mul_le_mul_of_nonneg_right (by linarith) hM))
