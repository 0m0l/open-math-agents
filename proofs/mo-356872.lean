import OMAStatements.S_mo_356872
import Mathlib

open OMA.S_mo_356872 MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap LineDeriv InnerProductSpace

noncomputable section

namespace OMA.S_mo_356872

private abbrev S := SchwartzMap R2 ℂ

private def e (j : Fin 2) : R2 := EuclideanSpace.single j 1

private def c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)

private theorem c_ne : c ≠ 0 := by
  unfold c
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

private abbrev D (v : R2) : S →L[ℂ] S := LineDeriv.lineDerivOpCLM ℂ S v

private def weight (v x : R2) : ℂ := c * (inner ℝ x v : ℂ)

private def M (v : R2) (f : S) : S :=
  c • SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) f

private theorem M_apply (v : R2) (f : S) (x : R2) :
    M v f x = weight v x * f x := by
  have hv : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  simp [M, weight, SchwartzMap.smulLeftCLM_apply_apply hv, mul_assoc, Complex.real_smul]

private theorem inv_D (v : R2) (f : S) : 𝓕⁻ (D v f) = M v (𝓕⁻ f) :=
  SchwartzMap.fourierInv_lineDerivOp_eq f v

private theorem hasFDerivAt_weight (v x : R2) :
    HasFDerivAt (weight v)
      (c • (Complex.ofRealCLM.comp ((innerSL ℝ).flip v))) x := by
  exact (Complex.ofRealCLM.comp ((innerSL ℝ).flip v)).hasFDerivAt.const_smul c

private theorem fderiv_M (v : R2) (f : S) (x u : R2) :
    fderiv ℝ (M v f : R2 → ℂ) x u =
      weight v x * fderiv ℝ (f : R2 → ℂ) x u + weight v u * f x := by
  have hf : (M v f : R2 → ℂ) = fun y => weight v y * f y := funext (M_apply v f)
  rw [hf]
  change fderiv ℝ (weight v * (f : R2 → ℂ)) x u = _
  rw [((hasFDerivAt_weight v x).mul (f.differentiable x).hasFDerivAt).fderiv]
  change weight v x * fderiv ℝ (f : R2 → ℂ) x u + f x * weight v u = _
  rw [mul_comm (f x)]

private theorem D_apply (v : R2) (f : S) (x : R2) :
    D v f x = fderiv ℝ (f : R2 → ℂ) x v :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv v f x

private theorem D_M (u v : R2) (f : S) :
    D u (M v f) = M v (D u f) + weight v u • f := by
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul, M_apply,
    D_apply, fderiv_M]

private def Represents (X : R2 → R2) (P : S → R2 → ℂ) : Prop :=
  ∀ f : S, ∃ h : S, (∀ x, h x = dirDeriv X f x) ∧
    (∀ ξ, (𝓕⁻ h : S) ξ = P (𝓕⁻ f) ξ)

private def fieldDeriv (v : R2) (X : R2 → R2) : R2 → R2 :=
  fun x => fderiv ℝ X x v

private theorem fieldDeriv_smooth (v : R2) {X : R2 → R2} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fieldDeriv v X) :=
  (hX.fderiv_right (by simp)).clm_apply contDiff_const

/-- The commutator with a constant directional derivative differentiates the vector field. -/
private theorem rep_comm {X : R2 → R2} {P : S → R2 → ℂ}
    (hX : ContDiff ℝ ∞ X) (hP : Represents X P) (v : R2) :
    Represents (fieldDeriv v X) (fun g ξ => weight v ξ * P g ξ - P (M v g) ξ) := by
  intro f
  obtain ⟨h, hphys, hfreq⟩ := hP f
  obtain ⟨h', hphys', hfreq'⟩ := hP (D v f)
  refine ⟨D v h - h', ?_, ?_⟩
  · intro x
    have h1 : (h : R2 → ℂ) = fun y => fderiv ℝ (f : R2 → ℂ) y (X y) :=
      funext hphys
    have h2 : (D v f : R2 → ℂ) = fun y => fderiv ℝ (f : R2 → ℂ) y v :=
      funext (D_apply v f)
    have hf' : ContDiff ℝ ∞ (fderiv ℝ (f : R2 → ℂ)) :=
      (f.smooth ⊤).fderiv_right (by simp)
    have hf := hf'.differentiable (by simp)
    have hsymm := (f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp) (x := x)
    simp only [sub_apply, D_apply, h1, hphys', dirDeriv, h2, fieldDeriv]
    rw [fderiv_clm_apply (hf x) (hX.differentiable (by simp) x),
      fderiv_clm_apply (hf x) (differentiableAt_const v)]
    simp [hsymm v (X x)]
  · intro ξ
    change (fourierInvCLM ℂ S (D v h - h')) ξ = _
    rw [map_sub]
    change ((𝓕⁻ (D v h) : S) - 𝓕⁻ h') ξ = _
    rw [sub_apply, inv_D, M_apply, hfreq, hfreq', inv_D]

private theorem exists_test (x : R2) : ∃ f : S, f x = 1 := by
  obtain ⟨f, -, hc, hs, -, hf⟩ := exists_contDiff_tsupport_subset
    (n := (⊤ : ℕ∞)) (s := Set.univ) (x := x) Filter.univ_mem
  -- Adapted from `fourier_L2_ae_eq_L1` in mo-403616.lean.
  let g : S := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)
  exact ⟨g, by change (f x : ℂ) = 1; rw [hf, Complex.ofReal_one]⟩

private theorem field_eq_zero {X : R2 → R2} (h : Represents X (fun _ _ => 0)) :
    ∀ x, X x = 0 := by
  have hz (f : S) (x : R2) : dirDeriv X f x = 0 := by
    obtain ⟨g, hp, hq⟩ := h f
    have hg : (𝓕⁻ g : S) = 0 := by
      ext y
      exact hq y
    have hgz : g = 0 := by
      simpa using congrArg (fun k : S => (𝓕 k : S)) hg
    rw [← hp, hgz]
    rfl
  intro x
  obtain ⟨f, hf⟩ := exists_test x
  have h1 := hz f x
  have h2 := hz (M (X x) f) x
  unfold dirDeriv at h1 h2
  rw [fderiv_M, h1, hf, mul_zero, zero_add, mul_one] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_left c_ne
  exact inner_self_eq_zero.mp (Complex.ofReal_eq_zero.mp h3)

/-- A differential operator conjugate to a vector field and of order zero vanishes at zero frequency. -/
private theorem multiplier_zero {X : R2 → R2} {b : R2 → ℂ}
    (hX : ContDiff ℝ ∞ X) (h : Represents X (fun g ξ => b ξ * g ξ)) :
    b 0 = 0 := by
  have hd (v : R2) : Represents (fieldDeriv v X) (fun _ _ => 0) := by
    have hh := rep_comm hX h v
    simpa only [M_apply, mul_left_comm (weight v _) (b _), sub_self] using hh
  have hderiv (x : R2) : fderiv ℝ X x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact field_eq_zero (hd v) x
  have hc (x : R2) : X x = X 0 :=
    is_const_of_fderiv_eq_zero (hX.differentiable (by simp)) hderiv x 0
  obtain ⟨g, hg⟩ := exists_test 0
  obtain ⟨f, hp, hq⟩ := h (𝓕 g)
  have hf : f = D (X 0) (𝓕 g) := by
    ext x
    rw [hp, dirDeriv, hc x, D_apply]
  have hq0 := hq 0
  rw [hf, inv_D, fourierInv_fourier_eq, M_apply] at hq0
  simpa [weight, hg] using hq0.symm

private def iterD (j : Fin 2) (n : ℕ) (g : S) : S :=
  ((D (e j) : S → S)^[n]) g

private theorem iterD_zero (j : Fin 2) (g : S) : iterD j 0 g = g := rfl

private theorem iterD_succ (j : Fin 2) (n : ℕ) (g : S) :
    iterD j (n + 1) g = D (e j) (iterD j n g) :=
  Function.iterate_succ_apply' (D (e j)) n g

private theorem iterD_coe (j : Fin 2) (n : ℕ) (g : S) :
    (iterD j n g : R2 → ℂ) = (partialDeriv j)^[n] (g : R2 → ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterD_succ, Function.iterate_succ_apply']
      have h : (D (e j) (iterD j n g) : R2 → ℂ) = partialDeriv j (iterD j n g) :=
        funext (D_apply (e j) (iterD j n g))
      rw [h, ih]

private theorem iterPartial_eq (a b : ℕ) (g : S) (x : R2) :
    iterPartialDeriv a b g x = iterD 0 a (iterD 1 b g) x := by
  unfold iterPartialDeriv
  rw [← iterD_coe 1, ← iterD_coe 0]

private theorem weight_e (j : Fin 2) : weight (e 0) (e j) = if j = 0 then c else 0 := by
  by_cases h : j = 0
  · simp [h, weight, e]
  · simp [h, Ne.symm h, weight, e, EuclideanSpace.inner_single_right]

private theorem iterD_one_M (n : ℕ) (g : S) :
    iterD 1 n (M (e 0) g) = M (e 0) (iterD 1 n g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterD_succ, ih, D_M, iterD_succ]; simp [weight_e]

private theorem iterD_zero_M (n : ℕ) (g : S) :
    iterD 0 (n + 1) (M (e 0) g) =
      M (e 0) (iterD 0 (n + 1) g) + (c * (n + 1)) • iterD 0 n g := by
  induction n with
  | zero =>
      rw [iterD_succ, iterD_succ, iterD_zero, iterD_zero, D_M, weight_e]
      simp
  | succ n ih =>
      rw [iterD_succ, ih, map_add, map_smul, D_M, ← iterD_succ, ← iterD_succ]
      simp only [weight_e, ↓reduceIte, add_assoc, ← add_smul]
      congr 2
      push_cast
      ring

private theorem iterPartial_M_zero (b : ℕ) (g : S) (ξ : R2) :
    iterPartialDeriv 0 b (M (e 0) g) ξ =
      weight (e 0) ξ * iterPartialDeriv 0 b g ξ := by
  simp only [iterPartial_eq, iterD_zero, iterD_one_M, M_apply]

private theorem iterPartial_M_succ (a b : ℕ) (g : S) (ξ : R2) :
    iterPartialDeriv (a + 1) b (M (e 0) g) ξ =
      weight (e 0) ξ * iterPartialDeriv (a + 1) b g ξ +
        (c * (a + 1)) * iterPartialDeriv a b g ξ := by
  simp only [iterPartial_eq, iterD_one_M, iterD_zero_M, add_apply, smul_apply, M_apply, smul_eq_mul]

private def lower (a : ℕ × ℕ → R2 → ℂ) (α : ℕ × ℕ) (ξ : R2) : ℂ :=
  -(c * (α.1 + 1)) * a (α.1 + 1, α.2) ξ

private theorem comm_diffOp (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (g : S) (ξ : R2) :
    weight (e 0) ξ * diffOp (m + 1) a g ξ - diffOp (m + 1) a (M (e 0) g) ξ =
      diffOp m (lower a) g ξ := by
  classical
  have mem (n : ℕ) (α : ℕ × ℕ) : α ∈ multiIndicesLe n ↔ α.1 + α.2 ≤ n := by
    simp only [multiIndicesLe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  let F (α : ℕ × ℕ) : ℂ :=
    weight (e 0) ξ * (a α ξ * iterPartialDeriv α.1 α.2 g ξ) -
      a α ξ * iterPartialDeriv α.1 α.2 (M (e 0) g) ξ
  have hzero (b : ℕ) : F (0, b) = 0 := by
    dsimp [F]
    rw [iterPartial_M_zero]
    ring
  have hsucc (a' b : ℕ) : F (a' + 1, b) = lower a (a', b) ξ * iterPartialDeriv a' b g ξ := by
    dsimp [F, lower]
    rw [iterPartial_M_succ]
    ring
  unfold diffOp
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  change ∑ α ∈ multiIndicesLe (m + 1), F α =
    ∑ α ∈ multiIndicesLe m, lower a α ξ * iterPartialDeriv α.1 α.2 g ξ
  calc
    _ = ∑ α ∈ (multiIndicesLe (m + 1)).filter (fun α => α.1 ≠ 0), F α := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      by_cases ha : α.1 = 0
      · obtain ⟨a', b⟩ := α
        change a' = 0 at ha
        subst a'
        simp [hzero]
      · simp [ha]
    _ = _ := by
      symm
      refine Finset.sum_nbij' (fun α : ℕ × ℕ => (α.1 + 1, α.2))
        (fun β : ℕ × ℕ => (β.1 - 1, β.2)) ?_ ?_ ?_ ?_ ?_
      · intro α ha
        simp only [Finset.mem_filter, mem, ne_eq] at ha ⊢
        omega
      · intro β hb
        simp only [Finset.mem_filter, mem, ne_eq] at hb ⊢
        omega
      · intro α _
        simp
      · intro β hb
        apply Prod.ext
        · have hn := (Finset.mem_filter.mp hb).2
          dsimp
          omega
        · rfl
      · intro α _
        exact (hsucc α.1 α.2).symm

/-- Commuting with the first coordinate multiplier isolates the pure first-coordinate coefficient. -/
private theorem coeff_zero (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (X : R2 → R2)
    (hX : ContDiff ℝ ∞ X) (h : Represents X (fun g => diffOp m a g)) :
    a (m, 0) 0 = 0 := by
  induction m generalizing a X with
  | zero =>
      have h0 : multiIndicesLe 0 = {(0, 0)} := by decide
      apply multiplier_zero hX
      have hform : (fun g : S => diffOp 0 a g) = (fun g ξ => a (0, 0) ξ * g ξ) := by
        funext g ξ
        simp [diffOp, h0, iterPartialDeriv]
      exact hform ▸ h
  | succ m ih =>
      have h' := rep_comm hX h (e 0)
      simp only [comm_diffOp] at h'
      have hz := ih (lower a) (fieldDeriv (e 0) X) (fieldDeriv_smooth _ hX) h'
      exact (mul_eq_zero.mp hz).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero c_ne (by exact_mod_cast Nat.succ_ne_zero m)))

private theorem symbol_e (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (ξ : R2) :
    principalSymbol m a ξ (e 0) = a (m, 0) ξ := by
  classical
  unfold principalSymbol
  rw [Finset.sum_eq_single (m, 0)]
  · simp [e]
  · intro α hα hne
    have he : α.1 + α.2 = m := (Finset.mem_filter.mp hα).2
    have hb : α.2 ≠ 0 := by
      intro h
      apply hne
      exact Prod.ext (by omega) h
    simp [e, zero_pow hb]
  · intro h
    exact (h (by simp [multiIndicesEq])).elim

end OMA.S_mo_356872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356872.main) := by
  rintro ⟨X, hX, -, hD, m, a, -, hell, hconj⟩
  have h : Represents X (fun g => diffOp m a g) := by
    intro f
    obtain ⟨g, hg⟩ := hD f
    refine ⟨g, hg, fun ξ => ?_⟩
    have hq : (g : R2 → ℂ) = dirDeriv X f := funext hg
    have hF : 𝓕 ((𝓕⁻ f : S) : R2 → ℂ) = (f : R2 → ℂ) := by
      rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
    rw [SchwartzMap.fourierInv_coe, hq, ← hF]
    exact hconj (𝓕⁻ f) ξ
  have he : e 0 ≠ 0 := by simp [e]
  exact hell 0 (e 0) he ((symbol_e m a 0).trans (coeff_zero m a X hX h))
