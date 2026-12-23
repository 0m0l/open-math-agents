import OMAStatements.S_mo_255286

/-
Crux. For every pair E and F of real normed vector spaces, every k m : ℕ with
m ≤ k, every open U ⊆ ℝ × E, every f : ℝ × E → F of class C^k on U, and
every compact K ⊆ E with (0,z) ∈ U for every z ∈ K, the functions
z ↦ iteratedFDeriv ℝ m (fun w ↦ f (t,w)) z converge uniformly on K as t → 0
to z ↦ iteratedFDeriv ℝ m (fun w ↦ f (0,w)) z.
The Cayley formula extends the chartwise difference quotient to such an f.
-/

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace OMA.S_mo_255286

private theorem uniform_slice_derivatives
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k m : ℕ} (hm : m ≤ k) {U : Set (ℝ × E)} (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ k f U)
    {K : Set E} (hK : IsCompact K) (hKU : ∀ z ∈ K, (0, z) ∈ U) :
    TendstoUniformlyOn
      (fun t : ℝ => iteratedFDeriv ℝ m (fun z => f (t, z)))
      (iteratedFDeriv ℝ m (fun z => f (0, z))) (𝓝 (0 : ℝ)) K := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let D := ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => L) (F := F)
  let G := fun q : ℝ × E => iteratedFDeriv ℝ m (fun z => f (q.1, z)) q.2
  have hG (q : ℝ × E) (hq : q ∈ U) : G q = D (iteratedFDeriv ℝ m f q) := by
    let a : ℝ × E := (q.1, 0)
    let g := fun w : ℝ × E => f (a + w)
    let V := (fun w : ℝ × E => a + w) ⁻¹' U
    have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
    have hg : ContDiffOn ℝ k g V := hf.comp
      (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
    have hq' : L q.2 ∈ V := by simpa [V, a, L] using hq
    have hpre : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
    have hcomp := L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn hpre.uniqueDiffOn hq'
      (i := m) (by exact_mod_cast hm)
    rw [iteratedFDerivWithin_of_isOpen m hpre hq',
      iteratedFDerivWithin_of_isOpen m hV hq'] at hcomp
    change _ = (iteratedFDeriv ℝ m (fun w => f (a + w)) (L q.2)).compContinuousLinearMap _ at hcomp
    rw [iteratedFDeriv_comp_add_left (f := f) m a (L q.2)] at hcomp
    simpa [G, D, g, a, L, Function.comp_def] using hcomp
  have hGc (q : ℝ × E) (hq : q ∈ U) : ContinuousAt G q := by
    have hfd := (hf.contDiffAt (hU.mem_nhds hq)).continuousAt_iteratedFDeriv
      (k := m) (by exact_mod_cast hm)
    apply (D.continuous.continuousAt.comp hfd).congr
    filter_upwards [hU.mem_nhds hq] with r hr
    exact (hG r hr).symm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  have h1 := hGc (0, z) (hKU z hz)
  have h2 : ContinuousAt (fun q : ℝ × E => G (0, q.2)) (0, z) :=
    h1.comp (x := (0, z)) (g := G) (f := fun q : ℝ × E => (0, q.2))
      (continuous_const.prodMk continuous_snd).continuousAt
  exact (h2.dist h1).eventually_lt continuousAt_const (by simpa using hε)

private abbrev End (F : Type*) [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] := F →L[ℝ] F

section Fiber

variable {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

private def formFirst (omega : F [⋀^Fin 2]→L[ℝ] ℝ) (w : F) : F →L[ℝ] ℝ :=
  omega.toContinuousMultilinearMap.toContinuousLinearMap ![0, w] 0

private def formSecond (omega : F [⋀^Fin 2]→L[ℝ] ℝ) (v : F) : F →L[ℝ] ℝ :=
  omega.toContinuousMultilinearMap.toContinuousLinearMap ![v, 0] 1

@[simp] private theorem formFirst_apply (omega : F [⋀^Fin 2]→L[ℝ] ℝ) (v w : F) :
    formFirst omega w v = omega ![v, w] := by
  change omega (Function.update ![0, w] 0 v) = _
  congr 1
  ext i
  fin_cases i <;> simp

@[simp] private theorem formSecond_apply (omega : F [⋀^Fin 2]→L[ℝ] ℝ) (v w : F) :
    formSecond omega v w = omega ![v, w] := by
  change omega (Function.update ![v, 0] 1 w) = _
  congr 1
  ext i
  fin_cases i <;> simp

private theorem structure_skew (omega : F [⋀^Fin 2]→L[ℝ] ℝ) (j : End F)
    (hj : ∀ v, j (j v) = -v)
    (homega : ∀ v w, omega ![j v, j w] = omega ![v, w]) (v w : F) :
    omega ![j v, w] + omega ![v, j w] = 0 := by
  have h := homega v (j w)
  rw [hj w, ← formSecond_apply, map_neg, formSecond_apply] at h
  linarith

private noncomputable def cayleyGenerator (j y : End F) : End F :=
  (1 / 2 : ℝ) • (j * y)

private noncomputable def cayleyFactor (j y : End F) (t : ℝ) : End F :=
  1 + t • cayleyGenerator j y

private noncomputable def cayley (j y : End F) (t : ℝ) : End F :=
  cayleyFactor j y t * j * Ring.inverse (cayleyFactor j y t)

@[simp] private theorem cayleyFactor_zero (j y : End F) : cayleyFactor j y 0 = 1 := by
  simp [cayleyFactor]

@[simp] private theorem cayley_zero (j y : End F) : cayley j y 0 = j := by
  simp [cayley]

private theorem cayley_generator_identities {j y : End F}
    (hj : j * j = -1) (hy : j * y + y * j = 0) :
    cayleyGenerator j y * j = (1 / 2 : ℝ) • y ∧
    j * cayleyGenerator j y = -((1 / 2 : ℝ) • y) := by
  have hanti : y * j = -(j * y) := eq_neg_of_add_eq_zero_right hy
  constructor
  · rw [cayleyGenerator, smul_mul_assoc, mul_assoc j, hanti, mul_neg, ← mul_assoc,
      hj, neg_mul, one_mul, neg_neg]
  · rw [cayleyGenerator, mul_smul_comm, ← mul_assoc, hj, neg_mul, one_mul, smul_neg]

private theorem cayley_secant {j y : End F} (hj : j * j = -1) (hy : j * y + y * j = 0)
    {t : ℝ} (ht : t ≠ 0) (hu : IsUnit (cayleyFactor j y t)) :
    t⁻¹ • (cayley j y t - j) = y * Ring.inverse (cayleyFactor j y t) := by
  let P := cayleyFactor j y t
  have hid := cayley_generator_identities hj hy
  have hcomm : P * j - j * P = t • y := by
    simp only [P, cayleyFactor, add_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, hid.1, hid.2]
    module
  have hdiff : cayley j y t - j = t • (y * Ring.inverse P) := by
    calc
      cayley j y t - j = (P * j - j * P) * Ring.inverse P := by
        rw [sub_mul, mul_assoc j, Ring.mul_inverse_cancel _ hu, mul_one]
        rfl
      _ = t • (y * Ring.inverse P) := by rw [hcomm, smul_mul_assoc]
  rw [hdiff, smul_smul, inv_mul_cancel₀ ht, one_smul]

private theorem cayley_generator_skew {omega : F [⋀^Fin 2]→L[ℝ] ℝ} {j y : End F}
    (hj : ∀ v, j (j v) = -v) (hjω : ∀ v w, omega ![j v, j w] = omega ![v,w])
    (hy : j * y + y * j = 0)
    (hyω : ∀ v w, omega ![y v,w] + omega ![v,y w] = 0) (v w : F) :
    omega ![cayleyGenerator j y v,w] + omega ![v,cayleyGenerator j y w] = 0 := by
  have hanti : y (j w) = -(j (y w)) := by
    simpa using congrArg (fun b : End F => b w)
      (eq_neg_of_add_eq_zero_right hy)
  have h := hyω v (j w)
  rw [hanti, ← formSecond_apply omega v (-(j (y w))), map_neg, formSecond_apply] at h
  have h' := structure_skew omega j hj hjω (y v) w
  have hGen (u : F) : cayleyGenerator j y u = (1 / 2 : ℝ) • j (y u) := rfl
  rw [hGen, hGen]
  rw [← formFirst_apply omega ((1 / 2 : ℝ) • j (y v)) w,
    ← formSecond_apply omega v ((1 / 2 : ℝ) • j (y w)),
    map_smul, map_smul, formFirst_apply, formSecond_apply]
  simp only [smul_eq_mul]
  linarith

private theorem cayley_preserves {omega : F [⋀^Fin 2]→L[ℝ] ℝ} {j y : End F}
    (hj : ∀ v, j (j v) = -v) (hjω : ∀ v w, omega ![j v, j w] = omega ![v,w])
    (hy : j * y + y * j = 0)
    (hyω : ∀ v w, omega ![y v,w] + omega ![v,y w] = 0) {t : ℝ}
    (hu : IsUnit (cayleyFactor j y t))
    (hp : ∀ v ≠ 0, 0 < omega ![cayleyFactor j y t v, cayleyFactor j y t (j v)]) :
    (∀ v, cayley j y t (cayley j y t v) = -v) ∧
    (∀ v w, omega ![cayley j y t v, cayley j y t w] = omega ![v,w]) ∧
    (∀ v ≠ 0, 0 < omega ![v,cayley j y t v]) := by
  let P := cayleyFactor j y t
  let A := cayleyGenerator j y
  have hs : Function.Surjective P := by
    intro v
    exact ⟨Ring.inverse P v, congrArg (fun b : End F => b v) (Ring.mul_inverse_cancel P hu)⟩
  have hconj (v : F) : cayley j y t (P v) = P (j v) := by
    have hinv := congrArg (fun b : End F => b v) (Ring.inverse_mul_cancel P hu)
    change Ring.inverse P (P v) = v at hinv
    change P (j (Ring.inverse P (P v))) = _
    rw [hinv]
  have hsq : j * j = -1 := by ext v; exact hj v
  have hids := cayley_generator_identities hsq hy
  have hanti (v : F) : A (j v) = -(j (A v)) := by
    have heq : A * j = -(j * A) := by simp [A, hids.1, hids.2]
    exact congrArg (fun b : End F => b v) heq
  have hform (u v : F) : omega ![P u,P v] = omega ![u,v] + t^2 * omega ![A u,A v] := by
    have hP (w : F) : P w = w + t • A w := rfl
    simp only [hP, ← formFirst_apply, map_add, map_smul]
    simp only [formFirst_apply, ← formSecond_apply, map_add, map_smul]
    simp only [formSecond_apply, smul_eq_mul]
    have hskew := cayley_generator_skew hj hjω hy hyω u v
    linear_combination t * hskew
  refine ⟨?_, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := hs v
    rw [hconj, hconj, hj, map_neg]
  · intro v w
    obtain ⟨u, rfl⟩ := hs v
    obtain ⟨v, rfl⟩ := hs w
    rw [hconj, hconj, hform, hform, hjω, hanti, hanti]
    have hneg (a b : F) : omega ![-a,-b] = omega ![a,b] := by
      rw [← formFirst_apply omega (-a) (-b), map_neg, formFirst_apply,
        ← formSecond_apply omega a (-b), map_neg, neg_neg, formSecond_apply]
    rw [hneg, hjω]
  · intro v hv
    obtain ⟨u, rfl⟩ := hs v
    rw [hconj]
    exact hp u (fun h => hv (h.symm ▸ map_zero P))

end Fiber

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private noncomputable def chartFiber (p x : M) (hx : x ∈ (chartAt E p).source) :
    TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
    (by rwa [TangentBundle.trivializationAt_baseSet])

private theorem endInChart_eq (A : EndSection (E := E) (M := M))
    (p : M) {z : E} (hz : z ∈ (chartAt E p).target) :
    endInChart A p z =
      (chartFiber p ((chartAt E p).symm z) ((chartAt E p).map_target hz)).conjContinuousAlgEquiv
        (A ((chartAt E p).symm z)) := by
  ext w
  simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, chartFiber,
    Trivialization.coe_continuousLinearEquivAt_eq, Trivialization.symm_continuousLinearEquivAt_eq]
  rfl

private theorem formInChart_eq (omega : TwoForm (E := E) (M := M))
    (p : M) {z : E} (hz : z ∈ (chartAt E p).target) (v w : E) :
    formInChart omega p z ![v, w] =
      omega ((chartAt E p).symm z)
        ![(chartFiber p _ ((chartAt E p).map_target hz)).symm v,
          (chartFiber p _ ((chartAt E p).map_target hz)).symm w] := by
  simp only [formInChart, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> simp only [chartFiber, Matrix.cons_val_zero, Matrix.cons_val_one,
    Trivialization.symm_continuousLinearEquivAt_eq, Function.comp_apply] <;> rfl

private theorem chart_derivative {k : ℕ}
    {γ : ℝ → EndSection (E := E) (M := M)} {Y : EndSection (E := E) (M := M)}
    (h : HasCkVelocityAtZero k γ Y) (p : M) {z : E} (hz : z ∈ (chartAt E p).target) :
    HasDerivAt (fun t => endInChart (γ t) p z) (endInChart Y p z) 0 := by
  have ht := (h p {z} isCompact_singleton (by simpa using hz) 0 (Nat.zero_le _)).tendsto_at
    (mem_singleton z)
  apply hasDerivAt_iff_tendsto_slope.mpr
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply, slope_fun_def, vsub_eq_sub, sub_zero] using
    ((continuous_eval_const (0 : Fin 0 → E)).continuousAt.tendsto.comp ht)

private theorem velocity_constraints {k : ℕ} {omega : TwoForm (E := E) (M := M)}
    {J Y : EndSection (E := E) (M := M)} {γ : ℝ → EndSection (E := E) (M := M)}
    (h0 : γ 0 = J) (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ compatibleStructures k omega)
    (hY : HasCkVelocityAtZero k γ Y) (x : M) :
    (J x).comp (Y x) + (Y x).comp (J x) = 0 ∧
      ∀ v w, omega x ![Y x v, w] + omega x ![v, Y x w] = 0 := by
  let z := chartAt E x x
  have hz : z ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hchart : (chartAt E x).symm z = x :=
    (chartAt E x).left_inv (mem_chart_source E x)
  let e := chartFiber x x (mem_chart_source E x)
  let C := e.conjContinuousAlgEquiv
  have hcoord (A : EndSection (E := E) (M := M)) : endInChart A x z = C (A x) := by
    rw [endInChart_eq A x hz]
    generalize (chartAt E x).map_target hz = hx
    revert hx
    rw [hchart]
    intro hx
    rfl
  let W := formInChart omega x z
  have hW (v w : E) : W ![v,w] = omega x ![e.symm v,e.symm w] := by
    rw [show W = formInChart omega x z from rfl, formInChart_eq omega x hz]
    generalize (chartAt E x).map_target hz = hx
    revert hx
    rw [hchart]
    intro hx
    rfl
  let g : ℝ → End E := fun t => C (γ t x)
  have hg0 : g 0 = C (J x) := by simp [g, h0]
  have hg : HasDerivAt g (C (Y x)) 0 := by
    simpa only [g, hcoord] using chart_derivative hY x hz
  have hg_apply (t : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) : g t (e v) = e (γ t x v) := by
    simp [g, C]
  constructor
  · have hd := hg.fun_mul hg
    have hconst : (fun t => g t * g t) =ᶠ[𝓝 (0 : ℝ)] (fun _ => -(1 : End E)) := by
      filter_upwards [hγ] with t ht
      ext v
      obtain ⟨u, rfl⟩ := e.surjective v
      change g t (g t (e u)) = -(e u)
      rw [hg_apply, hg_apply, (ht.2 x).1, map_neg]
    have heq := (hd.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const 0 (-(1 : End E)))
    change J x * Y x + Y x * J x = 0
    apply C.injective
    rw [map_add, map_mul, map_mul, map_zero]
    simpa only [hg0, add_comm, ContinuousAlgEquiv.coe_toAlgEquiv] using heq
  · intro v w
    let B : End E →L[ℝ] ℝ :=
      (formFirst W (e w)).comp (ContinuousLinearMap.apply ℝ E (e v)) +
      (formSecond W (e v)).comp (ContinuousLinearMap.apply ℝ E (e w))
    have hB (b : End E) : B b = W ![b (e v), e w] + W ![e v, b (e w)] := by
      simp only [B, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, formFirst_apply, formSecond_apply]
    have hd : HasDerivAt (fun t => B (g t)) (B (C (Y x))) 0 :=
      B.hasFDerivAt.comp_hasDerivAt 0 hg
    have hconst : (fun t => B (g t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hγ] with t ht
      rw [hB, hg_apply, hg_apply, hW, hW]
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      exact structure_skew (omega x) (γ t x) (ht.2 x).1 (ht.2 x).2.1 v w
    have heq := (hd.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const 0 (0 : ℝ))
    rw [hB, hW, hW] at heq
    simpa only [C, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply] using heq

private noncomputable def chartFactor (J Y : EndSection (E := E) (M := M))
    (p : M) (q : ℝ × E) : End E :=
  cayleyFactor (endInChart J p q.2) (endInChart Y p q.2) q.1

private def chartDomain (J Y : EndSection (E := E) (M := M)) (p : M) : Set (ℝ × E) :=
  {q | q.2 ∈ (chartAt E p).target ∧ IsUnit (chartFactor J Y p q)}

private theorem chartFactor_contDiff (J Y : EndSection (E := E) (M := M)) {k : ℕ}
    (hJ : IsCk k J) (hY : IsCk k Y) (p : M) :
    ContDiffOn ℝ k (chartFactor J Y p) (Prod.snd ⁻¹' (chartAt E p).target) := by
  have hj := (hJ p).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E)).contDiffOn
    (fun q (hq : q ∈ Prod.snd ⁻¹' (chartAt E p).target) => hq)
  have hy := (hY p).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E)).contDiffOn
    (fun q (hq : q ∈ Prod.snd ⁻¹' (chartAt E p).target) => hq)
  change ContDiffOn ℝ k (fun q : ℝ × E => (1 : End E) + q.1 •
    ((1 / 2 : ℝ) • (endInChart J p q.2 * endInChart Y p q.2))) _
  exact contDiffOn_const.add (contDiff_fst.contDiffOn.smul
    ((hj.mul hy).const_smul (1 / 2 : ℝ)))

private theorem chartDomain_open [FiniteDimensional ℝ E]
    {J Y : EndSection (E := E) (M := M)} {k : ℕ}
    (hJ : IsCk k J) (hY : IsCk k Y) (p : M) : IsOpen (chartDomain J Y p) :=
  (chartFactor_contDiff J Y hJ hY p).continuousOn.isOpen_inter_preimage
    ((chartAt E p).open_target.preimage continuous_snd) Units.isOpen

private theorem chartInverse_contDiff [FiniteDimensional ℝ E]
    {J Y : EndSection (E := E) (M := M)} {k : ℕ}
    (hJ : IsCk k J) (hY : IsCk k Y) (p : M) :
    ContDiffOn ℝ k (fun q => Ring.inverse (chartFactor J Y p q)) (chartDomain J Y p) := by
  intro q hq
  have hu : IsUnit (chartFactor J Y p q) := hq.2
  have hc : ContDiffAt ℝ k Ring.inverse (chartFactor J Y p q) := by
    rw [← hu.unit_spec]
    exact contDiffAt_ringInverse ℝ hu.unit
  exact hc.comp_contDiffWithinAt q
    ((chartFactor_contDiff J Y hJ hY p).mono (fun _ h => h.1) q hq)

private theorem map_inverse_of_unit {R S : Type*} [Ring R] [Ring S]
    [Algebra ℝ R] [Algebra ℝ S]
    (e : R ≃ₐ[ℝ] S) {b : R} (hb : IsUnit b) :
    e (Ring.inverse b) = Ring.inverse (e b) := by
  have he : IsUnit (e b) := hb.map e.toMonoidHom
  apply (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ he).mpr _ |>.trans (one_mul _)
  rw [← map_mul, Ring.inverse_mul_cancel _ hb, map_one]

private noncomputable def cayleyCurve (J Y : EndSection (E := E) (M := M))
    (t : ℝ) : EndSection (E := E) (M := M) :=
  fun x => cayley (J x) (Y x) t

private theorem chartFactor_eq (J Y : EndSection (E := E) (M := M)) (p : M)
    {t : ℝ} {z : E} (hz : z ∈ (chartAt E p).target) :
    let x := (chartAt E p).symm z
    let e := chartFiber p x ((chartAt E p).map_target hz)
    chartFactor J Y p (t, z) = e.conjContinuousAlgEquiv (cayleyFactor (J x) (Y x) t) := by
  dsimp only
  simp only [chartFactor, cayleyFactor, cayleyGenerator, endInChart_eq _ p hz,
    map_add, map_one, map_mul, map_smul]

private theorem cayley_in_chart (J Y : EndSection (E := E) (M := M)) (p : M)
    {t : ℝ} {z : E} (hz : z ∈ (chartAt E p).target)
    (hu : IsUnit (cayleyFactor (J ((chartAt E p).symm z)) (Y ((chartAt E p).symm z)) t)) :
    endInChart (cayleyCurve J Y t) p z =
      chartFactor J Y p (t,z) * endInChart J p z * Ring.inverse (chartFactor J Y p (t,z)) := by
  rw [endInChart_eq _ p hz, endInChart_eq J p hz, chartFactor_eq J Y p hz]
  let e := (chartFiber p ((chartAt E p).symm z) ((chartAt E p).map_target hz)).conjContinuousAlgEquiv
  have hinv : e (Ring.inverse _) = Ring.inverse (e _) :=
    map_inverse_of_unit e.toAlgEquiv hu
  change e (cayley _ _ _) = e _ * e _ * Ring.inverse (e _)
  rw [cayley, map_mul e, map_mul e, hinv]

private theorem cayley_curve_regular [FiniteDimensional ℝ E]
    {J Y : EndSection (E := E) (M := M)} {k : ℕ}
    (hJ : IsCk k J) (hY : IsCk k Y) {t : ℝ}
    (hu : ∀ x, IsUnit (cayleyFactor (J x) (Y x) t)) : IsCk k (cayleyCurve J Y t) := by
  intro p
  have hp : MapsTo (fun z : E => (t, z)) (chartAt E p).target (chartDomain J Y p) := by
    intro z hz
    refine ⟨hz, ?_⟩
    rw [chartFactor_eq J Y p hz]
    exact (hu _).map (chartFiber p _ ((chartAt E p).map_target hz)).conjContinuousAlgEquiv.toMonoidHom
  have hj : ContDiffOn ℝ k (fun q : ℝ × E => endInChart J p q.2) (chartDomain J Y p) :=
    (hJ p).comp contDiff_snd.contDiffOn (fun _ h => h.1)
  have hfac := (chartFactor_contDiff J Y hJ hY p).mono
    (show chartDomain J Y p ⊆ _ from fun _ h => h.1)
  have hprod := (hfac.mul hj).mul (chartInverse_contDiff hJ hY p)
  exact (hprod.comp (contDiff_const.prodMk contDiff_id).contDiffOn hp).congr
    (fun z hz => cayley_in_chart J Y p hz (hu _))

private theorem cayley_velocity [FiniteDimensional ℝ E]
    {J Y : EndSection (E := E) (M := M)} {k : ℕ}
    (hJ : IsCk k J) (hY : IsCk k Y)
    (hsq : ∀ x, J x * J x = -1) (hanti : ∀ x, J x * Y x + Y x * J x = 0)
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, IsUnit (cayleyFactor (J x) (Y x) t)) :
    HasCkVelocityAtZero k (cayleyCurve J Y) Y := by
  intro p K hK hKT m hm
  let G := fun q : ℝ × E => endInChart Y p q.2 * Ring.inverse (chartFactor J Y p q)
  have hG : ContDiffOn ℝ k G (chartDomain J Y p) :=
    ((hY p).comp contDiff_snd.contDiffOn (fun _ h => h.1)).mul
      (chartInverse_contDiff hJ hY p)
  have hU := chartDomain_open hJ hY p
  have hKU (z : E) (hz : z ∈ K) : ((0 : ℝ), z) ∈ chartDomain J Y p :=
    ⟨hKT hz, by simp [chartFactor]⟩
  have hzero : (fun z => G (0,z)) = endInChart Y p := by
    funext z
    simp [G, chartFactor]
  have hlim := uniform_slice_derivatives hm hU hG hK hKU
  rw [hzero] at hlim
  have hlim' := (hlim.tendstoUniformlyOnFilter.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).tendstoUniformlyOn
  refine hlim'.congr ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hu,
    self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ) (a := (0 : ℝ))] with t hut hne
  intro z hz
  have hz' := hKT hz
  have heq : (fun z => G (t,z)) =ᶠ[𝓝 z] (fun z => t⁻¹ •
      (endInChart (cayleyCurve J Y t) p z - endInChart (cayleyCurve J Y 0) p z)) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hz'] with w hw
    let x := (chartAt E p).symm w
    let e := (chartFiber p x ((chartAt E p).map_target hw)).conjContinuousAlgEquiv
    have hsec := congrArg e (cayley_secant (hsq x) (hanti x)
      (show t ≠ 0 from hne) (hut x))
    have hinv : e (Ring.inverse _) = Ring.inverse (e _) :=
      map_inverse_of_unit e.toAlgEquiv (hut x)
    rw [map_smul, map_sub, map_mul, hinv] at hsec
    dsimp [G]
    rw [chartFactor_eq J Y p hw, endInChart_eq _ p hw, endInChart_eq _ p hw,
      endInChart_eq _ p hw]
    simpa only [cayleyCurve, cayley_zero] using hsec.symm
  exact (heq.iteratedFDeriv ℝ m).eq_of_nhds

private theorem chart_positive_near_zero [FiniteDimensional ℝ E]
    {J Y : EndSection (E := E) (M := M)} {k : ℕ} {omega : TwoForm (E := E) (M := M)}
    (hJ : J ∈ compatibleStructures k omega) (hY : IsCk k Y) (homega : IsSymplectic omega)
    (p : M) {z : E} (hz : z ∈ (chartAt E p).target) :
    ∀ᶠ q : ℝ × E in 𝓝 (0, z), ∀ v ≠ 0,
      0 < formInChart omega p q.2
        ![chartFactor J Y p q v, chartFactor J Y p q (endInChart J p q.2 v)] := by
  let f := fun (q : ℝ × E) (v : E) => formInChart omega p q.2
    ![chartFactor J Y p q v, chartFactor J Y p q (endInChart J p q.2 v)]
  have hpos0 (v : E) (hv : v ≠ 0) : 0 < f (0,z) v := by
    let x := (chartAt E p).symm z
    let e := chartFiber p x ((chartAt E p).map_target hz)
    have hv' : e.symm v ≠ 0 := fun hv' => hv (e.symm.injective (hv'.trans e.symm.map_zero.symm))
    have hp := (hJ.2 x).2.2 (e.symm v) hv'
    simpa only [f, chartFactor, cayleyFactor_zero, ContinuousLinearMap.one_apply,
      endInChart_eq J p hz, formInChart_eq omega p hz,
      ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, e] using hp
  have hposSphere : ∀ᶠ q : ℝ × E in 𝓝 (0,z), ∀ v ∈ Metric.sphere (0 : E) 1, 0 < f q v := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hnv : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hne : v ≠ 0 := by intro hv0; simp [hv0] at hnv
    have hV : Prod.snd ⁻¹' (chartAt E p).target ∈ 𝓝 ((0 : ℝ), z) :=
      ((chartAt E p).open_target.preimage (continuous_snd : Continuous (Prod.snd : ℝ × E → E))).mem_nhds hz
    have hFac := (chartFactor_contDiff J Y hJ.1 hY p).continuousOn.continuousAt hV
    have hJz := (hJ.1 p).continuousOn.continuousAt ((chartAt E p).open_target.mem_nhds hz)
    have hωz := (homega.1 p).continuousOn.continuousAt ((chartAt E p).open_target.mem_nhds hz)
    let b : (ℝ × E) × E := ((0,z),v)
    have hfst : ContinuousAt (Prod.fst : (ℝ × E) × E → ℝ × E) b := continuous_fst.continuousAt
    have hsnd : ContinuousAt (Prod.snd : (ℝ × E) × E → E) b := continuous_snd.continuousAt
    have hcoord : ContinuousAt (fun r : (ℝ × E) × E => r.1.2) b :=
      (continuous_snd.comp continuous_fst).continuousAt
    have hP : ContinuousAt (fun r : (ℝ × E) × E => chartFactor J Y p r.1) b :=
      hFac.comp_of_eq hfst rfl
    have hA : ContinuousAt (fun r : (ℝ × E) × E => endInChart J p r.1.2) b :=
      hJz.comp_of_eq hcoord rfl
    have hW : ContinuousAt (fun r : (ℝ × E) × E => formInChart omega p r.1.2) b :=
      hωz.comp_of_eq hcoord rfl
    have hvect : ContinuousAt (fun r : (ℝ × E) × E =>
        ![chartFactor J Y p r.1 r.2, chartFactor J Y p r.1 (endInChart J p r.1.2 r.2)]) b := by
      apply continuousAt_pi.2
      intro i
      fin_cases i
      · simpa using hP.clm_apply hsnd
      · simpa using hP.clm_apply (hA.clm_apply hsnd)
    exact continuousAt_const.eventually_lt (hW.eval hvect) (hpos0 v hne)
  have hscale (q : ℝ × E) (v : E) (c : ℝ) : f q (c • v) = c * (c * f q v) := by
    let P := chartFactor J Y p q
    let A := endInChart J p q.2
    let W := formInChart omega p q.2
    change W ![P (c • v), P (A (c • v))] = c * (c * W ![P v, P (A v)])
    simp only [map_smul]
    rw [← formFirst_apply W (c • P v) (c • P (A v)), map_smul, formFirst_apply,
      ← formSecond_apply W (P v) (c • P (A v)), map_smul, formSecond_apply]
    rfl
  filter_upwards [hposSphere] with q hq
  intro v hv
  let w := ‖v‖⁻¹ • v
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : w ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, show w = ‖v‖⁻¹ • v from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  have hvw : ‖v‖ • w = v := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  change 0 < f q v
  rw [← hvw, hscale]
  exact mul_pos hnv (mul_pos hnv (hq w hw))

private theorem cayley_good_near_zero [FiniteDimensional ℝ E] [CompactSpace M]
    {J Y : EndSection (E := E) (M := M)} {k : ℕ} {omega : TwoForm (E := E) (M := M)}
    (hJ : J ∈ compatibleStructures k omega) (hY : IsCk k Y) (homega : IsSymplectic omega) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x : M, IsUnit (cayleyFactor (J x) (Y x) t) ∧
      ∀ v ≠ 0, 0 < omega x ![cayleyFactor (J x) (Y x) t v, cayleyFactor (J x) (Y x) t (J x v)] := by
  have hh := (isCompact_univ : IsCompact (univ : Set M)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ))
    (P := fun t x => IsUnit (cayleyFactor (J x) (Y x) t) ∧
      ∀ v ≠ 0, 0 < omega x ![cayleyFactor (J x) (Y x) t v, cayleyFactor (J x) (Y x) t (J x v)])
  refine (hh ?_).mono (fun _ h x => h x (mem_univ _))
  intro x _
  let z := chartAt E x x
  have hx := mem_chart_source E x
  have hz : z ∈ (chartAt E x).target := (chartAt E x).map_source hx
  let φ := fun q : ℝ × M => (q.1, chartAt E x q.2)
  have hc : ContinuousAt (chartAt E x) x :=
    (chartAt E x).continuousOn.continuousAt ((chartAt E x).open_source.mem_nhds hx)
  have hφ : ContinuousAt φ (0,x) := continuous_fst.continuousAt.prodMk
    (hc.comp_of_eq continuous_snd.continuousAt rfl)
  have hU₀ : ((0 : ℝ),z) ∈ chartDomain J Y x := ⟨hz, by simp [chartFactor]⟩
  have hU := hφ.tendsto.eventually ((chartDomain_open hJ.1 hY x).mem_nhds hU₀)
  have hP := hφ.tendsto.eventually (chart_positive_near_zero hJ hY homega x hz)
  have hsource := (continuous_snd : Continuous (Prod.snd : ℝ × M → M)).continuousAt
    (x := ((0 : ℝ),x)) |>.tendsto.eventually ((chartAt E x).open_source.mem_nhds hx)
  filter_upwards [hU, hP, hsource] with q hq hp hqs
  have hzt : chartAt E x q.2 ∈ (chartAt E x).target := hq.1
  have hback : (chartAt E x).symm (chartAt E x q.2) = q.2 := (chartAt E x).left_inv hqs
  let e := chartFiber x _ ((chartAt E x).map_target hzt)
  have hUnit : IsUnit (e.conjContinuousAlgEquiv
      (cayleyFactor (J ((chartAt E x).symm (chartAt E x q.2)))
        (Y ((chartAt E x).symm (chartAt E x q.2))) q.1)) :=
    by
      have hqUnit : IsUnit (chartFactor J Y x (q.1, chartAt E x q.2)) := hq.2
      rwa [chartFactor_eq J Y x hzt] at hqUnit
  have hfiber := hUnit.map e.conjContinuousAlgEquiv.symm.toMonoidHom
  have hfiber' : IsUnit (cayleyFactor (J ((chartAt E x).symm (chartAt E x q.2)))
        (Y ((chartAt E x).symm (chartAt E x q.2))) q.1) := by
    change IsUnit (e.conjContinuousAlgEquiv.symm (e.conjContinuousAlgEquiv _)) at hfiber
    simpa only [ContinuousAlgEquiv.symm_apply_apply] using hfiber
  refine ⟨hback ▸ hfiber', ?_⟩
  have hp' : ∀ v : E, v ≠ 0 → 0 < formInChart omega x (chartAt E x q.2)
      ![chartFactor J Y x (q.1,chartAt E x q.2) v,
        chartFactor J Y x (q.1,chartAt E x q.2) (endInChart J x (chartAt E x q.2) v)] := hp
  rw [← hback]
  intro v hv
  have hv' : e v ≠ 0 := fun hv' => hv (e.injective (hv'.trans e.map_zero.symm))
  simpa only [chartFactor_eq J Y x hzt, endInChart_eq J x hzt, formInChart_eq omega x hzt,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, e] using hp' (e v) hv'

end OMA.S_mo_255286

open OMA.S_mo_255286 in
theorem OMA.solution : type_of% @OMA.S_mo_255286.main := by
  intro E M _ _ _ _ _ _ _ _ k omega homega J hJ
  apply Set.Subset.antisymm
  · rintro Y ⟨hY, γ, h0, hγ, hvel⟩
    exact ⟨hY, velocity_constraints h0 hγ hvel⟩
  · rintro Y ⟨hY, hYalg⟩
    have hsq (x : M) : J x * J x = -1 := by ext v; exact (hJ.2 x).1 v
    have hanti (x : M) : J x * Y x + Y x * J x = 0 := (hYalg x).1
    have hgood := cayley_good_near_zero hJ hY homega
    refine ⟨hY, cayleyCurve J Y, funext (fun x => cayley_zero _ _), ?_, ?_⟩
    · filter_upwards [hgood] with t ht
      exact ⟨cayley_curve_regular hJ.1 hY (fun x => (ht x).1), fun x =>
        cayley_preserves (hJ.2 x).1 (hJ.2 x).2.1 (hanti x) (hYalg x).2 (ht x).1 (ht x).2⟩
    · exact cayley_velocity hJ.1 hY hsq hanti (hgood.mono fun _ ht x => (ht x).1)
