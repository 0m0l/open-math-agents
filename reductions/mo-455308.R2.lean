import OMAStatements.S_mo_455308

/-!
Credit: @bigdegenenergy

The special case is the first Dirichlet mode of the unit-interval heat
 equation. The singleton coordinate condition expresses dimension one,
 but the input data must also agree with the unit heat equation and the
 specified mode on the closed cylinder. No restrictions are imposed off
 the cylinder. Both compatibility and existence hold in this case.
-/

namespace OMA.R_mo_455308_R2

open Set Filter
open scoped ContDiff Topology
open OMA.S_mo_455308 (Point ScalarField Coefficients SmoothBoundary UniformlyParabolic
  spatial dx Compatible)

/-- The explicit sine-mode solution, together with corner compatibility. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Point n)) (T : ℝ) (A : Coefficients n)
    (f : ScalarField n) (g : Point n → ℝ) (i : Fin n) (amp : ℝ),
    let Q := closure U ×ˢ Icc 0 T
    0 < T → (∀ j : Fin n, j = i) → U = (fun x : Point n => x i) ⁻¹' Ioo 0 1 →
    EqOn (A.a i i) (fun _ => 1) Q → EqOn (A.b i) (fun _ => 0) Q →
    EqOn A.c (fun _ => 0) Q → EqOn f (fun _ => 0) Q →
    EqOn g (fun x => amp * Real.sin (Real.pi * x i)) (closure U) →
    let u : ScalarField n := fun z =>
      (amp * Real.exp (-(Real.pi ^ 2) * z.2)) * Real.sin (Real.pi * z.1 i)
    Compatible U T A f g ∧ ContDiffOn ℝ ∞ u Q ∧
      (∀ x ∈ U, ∀ t ∈ Ioo 0 T,
        deriv (fun s => u (x, s)) t + spatial A t (fun y => u (y, t)) x = f (x, t)) ∧
      (∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u (x, t) = 0) ∧
      (∀ x ∈ U, u (x, 0) = g x)

/-- The admissible data outside the explicit heat-mode family. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (U : Set (Point n)) (T : ℝ),
    IsOpen U → Bornology.IsBounded U → SmoothBoundary U → 0 < T →
    ∀ (A : Coefficients n) (f : ScalarField n) (g : Point n → ℝ),
    let Q := closure U ×ˢ Icc 0 T
    UniformlyParabolic A Q →
    (∀ i j, ContDiffOn ℝ ∞ (A.a i j) Q) →
    (∀ i, ContDiffOn ℝ ∞ (A.b i) Q) →
    ContDiffOn ℝ ∞ A.c Q → ContDiffOn ℝ ∞ f Q → ContDiffOn ℝ ∞ g (closure U) →
    (¬ ∃ (i : Fin n) (amp : ℝ),
      (∀ j : Fin n, j = i) ∧ U = (fun x : Point n => x i) ⁻¹' Ioo 0 1 ∧
      EqOn (A.a i i) (fun _ => 1) Q ∧ EqOn (A.b i) (fun _ => 0) Q ∧
      EqOn A.c (fun _ => 0) Q ∧ EqOn f (fun _ => 0) Q ∧
      EqOn g (fun x => amp * Real.sin (Real.pi * x i)) (closure U)) →
    (Compatible U T A f g ↔
      ∃ u : ScalarField n, ContDiffOn ℝ ∞ u Q ∧
        (∀ x ∈ U, ∀ t ∈ Ioo 0 T,
          deriv (fun s => u (x, s)) t + spatial A t (fun y => u (y, t)) x = f (x, t)) ∧
        (∀ x ∈ frontier U, ∀ t ∈ Icc 0 T, u (x, t) = 0) ∧
        (∀ x ∈ U, u (x, 0) = g x))

theorem sine_dx {n : ℕ} (i : Fin n) (d : ℝ) (x : Point n) :
    dx i (fun y => d * Real.sin (Real.pi * y i)) x =
      (d * Real.pi) * Real.cos (Real.pi * x i) := by
  have h := ((Real.hasDerivAt_sin (Real.pi * x i)).comp (x i)
    ((hasDerivAt_id (x i)).const_mul Real.pi)).const_mul d
  have hh := HasDerivAt.comp_hasFDerivAt (f := fun z : Point n => z i) x h
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i x)
  simp only [Function.comp_def] at hh
  rw [dx, hh.fderiv]
  simp [Pi.single_eq_same, mul_assoc, mul_comm, mul_left_comm]

private theorem cosine_dx {n : ℕ} (i : Fin n) (d : ℝ) (x : Point n) :
    dx i (fun y => d * Real.cos (Real.pi * y i)) x =
      -(d * Real.pi) * Real.sin (Real.pi * x i) := by
  have h := ((Real.hasDerivAt_cos (Real.pi * x i)).comp (x i)
    ((hasDerivAt_id (x i)).const_mul Real.pi)).const_mul d
  have hh := HasDerivAt.comp_hasFDerivAt (f := fun z : Point n => z i) x h
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i x)
  simp only [Function.comp_def] at hh
  rw [dx, hh.fderiv]
  simp [Pi.single_eq_same, mul_assoc, mul_comm, mul_left_comm]

private theorem mode_spatial {n : ℕ} {U : Set (Point n)} {T : ℝ} {A : Coefficients n}
    {i : Fin n} (hi : ∀ j : Fin n, j = i) (hU : IsOpen U)
    (ha : EqOn (A.a i i) (fun _ => 1) (closure U ×ˢ Icc 0 T))
    (hb : EqOn (A.b i) (fun _ => 0) (closure U ×ˢ Icc 0 T))
    (hc : EqOn A.c (fun _ => 0) (closure U ×ˢ Icc 0 T))
    (d : ℝ) {x : Point n} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatial A t (fun y => d * Real.sin (Real.pi * y i)) x =
      (Real.pi ^ 2 * d) * Real.sin (Real.pi * x i) := by
  letI : Unique (Fin n) := ⟨⟨i⟩, hi⟩
  have hloc : (fun y => A.a i i (y, t) * dx i
      (fun z => d * Real.sin (Real.pi * z i)) y) =ᶠ[𝓝 x]
        (fun y => (d * Real.pi) * Real.cos (Real.pi * y i)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [ha (show (y,t) ∈ closure U ×ˢ Icc 0 T from ⟨subset_closure hy, ht⟩)]
    simp [sine_dx]
  have hd : dx i (fun y => A.a i i (y, t) * dx i
      (fun z => d * Real.sin (Real.pi * z i)) y) x =
      dx i (fun y => (d * Real.pi) * Real.cos (Real.pi * y i)) x := by
    unfold dx at *
    rw [hloc.fderiv_eq]
  have hxt : (x,t) ∈ closure U ×ˢ Icc 0 T := ⟨subset_closure hx, ht⟩
  unfold spatial
  simp only [Fintype.sum_unique]
  change -dx i (fun y => A.a i i (y, t) * dx i
    (fun z => d * Real.sin (Real.pi * z i)) y) x +
      A.b i (x,t) * dx i (fun z => d * Real.sin (Real.pi * z i)) x +
      A.c (x,t) * (d * Real.sin (Real.pi * x i)) = _
  rw [hd, cosine_dx, hb hxt, hc hxt]
  simp only [zero_mul, add_zero]
  ring

/-- Both assertions of the special case follow by direct differentiation. -/
theorem heat_mode : H1 := by
  intro n U T A f g i amp Q hT hi hU ha hb hc hf hg u
  have heval : ContDiff ℝ ∞ (fun x : Point n => x i) := contDiff_apply ℝ ℝ i
  have ho : IsOpen U := hU ▸ isOpen_Ioo.preimage heval.continuous
  have hsmooth : ContDiff ℝ ∞ (fun x : Point n => Real.sin (Real.pi * x i)) :=
    Real.contDiff_sin.comp (contDiff_const.mul heval)
  have hboundary : ∀ x ∈ frontier U, Real.sin (Real.pi * x i) = 0 := by
    intro x hx
    rw [hU] at hx
    have h' := heval.continuous.frontier_preimage_subset (Ioo (0 : ℝ) 1) hx
    change x i ∈ frontier (Ioo (0 : ℝ) 1) at h'
    rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)] at h'
    rcases (show x i = 0 ∨ x i = 1 by simpa using h') with h | h <;> simp [h, Real.sin_pi]
  let d : ℕ → ℝ := fun k => (-(Real.pi ^ 2)) ^ k * amp
  let v : ℕ → Point n → ℝ := fun k x => d k * Real.sin (Real.pi * x i)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨v, ?_, ?_, ?_⟩
    · intro x hx
      simpa [v, d] using (hg hx).symm
    · intro k
      exact ⟨(contDiff_const.mul hsmooth).continuous.continuousOn,
        fun x hx => mul_eq_zero_of_right _ (hboundary x hx)⟩
    · intro k x hx
      have hsp (j : ℕ) : EqOn (fun t => spatial A t (v j) x)
          (fun _ => (Real.pi ^ 2 * d j) * Real.sin (Real.pi * x i)) (Icc 0 T) :=
        fun _ ht => mode_spatial hi ho ha hb hc (d j) hx ht
      have hf0 : EqOn (fun t => f (x,t)) (fun _ => 0) (Icc 0 T) :=
        fun _ ht => hf (show (x,_) ∈ Q from ⟨subset_closure hx, ht⟩)
      rw [iteratedDerivWithin_congr hf0 h0, iteratedDerivWithin_fun_const_zero]
      rw [Finset.sum_eq_single k]
      · rw [iteratedDerivWithin_congr (hsp k) h0]
        simp [v, d, pow_succ]
        ring
      · intro j hj hjk
        rw [iteratedDerivWithin_congr (hsp j) h0, iteratedDerivWithin_const]
        have hjlt : j < k := by have := Finset.mem_range.mp hj; omega
        simp [Nat.ne_of_gt (Nat.sub_pos_of_lt hjlt)]
      · simp
  · exact ((contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_snd))).mul (hsmooth.comp contDiff_fst)).contDiffOn
  · intro x hx t ht
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hdt := (((Real.hasDerivAt_exp (-(Real.pi ^ 2) * t)).comp t
      ((hasDerivAt_id t).const_mul (-(Real.pi ^ 2)))).const_mul amp).mul_const
        (Real.sin (Real.pi * x i))
    simp only [Function.comp_def] at hdt
    change deriv (fun s => (amp * Real.exp (-(Real.pi ^ 2) * s)) *
      Real.sin (Real.pi * x i)) t + spatial A t (fun y =>
      (amp * Real.exp (-(Real.pi ^ 2) * t)) * Real.sin (Real.pi * y i)) x = f (x,t)
    rw [hdt.deriv, mode_spatial hi ho ha hb hc _ hx ht',
      hf (show (x,t) ∈ Q from ⟨subset_closure hx, ht'⟩)]
    ring
  · intro x hx t _
    simp [u, hboundary x hx]
  · intro x hx
    simpa [u] using (hg (subset_closure hx)).symm

/-- Split on membership in the heat-mode family. In that family both sides
of the equivalence hold; otherwise use the complementary hypothesis. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_455308.main := by
  intro h1 h2 n hn U T hU hbU hsU hT A f g Q hp ha hb hc hf hg
  classical
  by_cases h : ∃ (i : Fin n) (amp : ℝ),
    (∀ j : Fin n, j = i) ∧ U = (fun x : Point n => x i) ⁻¹' Ioo 0 1 ∧
    EqOn (A.a i i) (fun _ => 1) Q ∧ EqOn (A.b i) (fun _ => 0) Q ∧
    EqOn A.c (fun _ => 0) Q ∧ EqOn f (fun _ => 0) Q ∧
    EqOn g (fun x => amp * Real.sin (Real.pi * x i)) (closure U)
  · obtain ⟨i, amp, hi, hUi, hai, hbi, hci, hfi, hgi⟩ := h
    have hm := h1 n U T A f g i amp hT hi hUi hai hbi hci hfi hgi
    exact ⟨fun _ => ⟨_, hm.2⟩, fun _ => hm.1⟩
  · exact h2 n hn U T hU hbU hsU hT A f g hp ha hb hc hf hg h

end OMA.R_mo_455308_R2
