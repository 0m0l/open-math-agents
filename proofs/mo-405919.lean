import OMAStatements.S_mo_405919
import Mathlib
open scoped ContDiff
open Set Metric Filter Topology

namespace OMA.X_mo_405919

abbrev P := ℝ × ℝ

section Curry
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

noncomputable def swapT (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(X, P →L[ℝ] F) →L[ℝ] (P →L[ℝ] C(X, F)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (φ : C(X, P →L[ℝ] F)) (v : P) =>
        (⟨fun x => φ x v, by fun_prop⟩ : C(X, F)))
      (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp))
    1 (by
      intro φ v
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      simp only [LinearMap.mk₂_apply, ContinuousMap.coe_mk, one_mul]
      exact ((φ x).le_opNorm v).trans (by gcongr; exact φ.norm_coe_le_norm x))

lemma swapT_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : C(X, P →L[ℝ] F)) (v : P) (x : X) : swapT F φ v x = φ x v := rfl

lemma hasFDerivAt_curry {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : P → C(X, F)) (g' : P → C(X, P →L[ℝ] F)) (hg' : Continuous g')
    (hpt : ∀ x l, HasFDerivAt (fun l => g l x) (g' l x) l) (l : P) :
    HasFDerivAt g (swapT F (g' l)) l := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuous_iff (f := g')).1 hg' l ε hε
  filter_upwards [Metric.ball_mem_nhds l hδ] with l' hl'
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun m => g m x - g' l x m) (f' := fun m => g' m x - g' l x) (s := ball l δ)
    (C := ε) (x := l) (y := l')
    (fun m _ => ((hpt x m).sub (g' l x).hasFDerivAt).hasFDerivWithinAt)
    (fun m hm => by
      have h1 := (ContinuousMap.dist_lt_iff hε).1 (hδ' m hm) x
      rw [dist_eq_norm] at h1
      exact h1.le)
    (convex_ball l δ) (mem_ball_self hδ) hl'
  have e : (g l' - g l - swapT F (g' l) (l' - l)) x
      = (g l' x - g' l x l') - (g l x - g' l x l) := by
    simp only [ContinuousMap.sub_apply, swapT_apply, map_sub]
    abel
  rw [e]
  exact key

noncomputable def cur {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : C(P × P, F)) (ι : C(X, P)) (l : P) : C(X, F) :=
  ⟨fun x => H (l, ι x), by fun_prop⟩

lemma cur_continuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : C(P × P, F)) (ι : C(X, P)) : Continuous (cur H ι) :=
  (ContinuousMap.curry ⟨fun w : P × X => H (w.1, ι w.2), by fun_prop⟩).continuous

lemma cur_contDiff_nat (ι : C(X, P)) : ∀ n : ℕ, ∀ (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (H : C(P × P, F)), ContDiff ℝ ∞ H → ContDiff ℝ n (cur H ι) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ H _
    exact contDiff_zero.2 (cur_continuous H ι)
  | succ n ih =>
    intro F _ _ H hH
    have hH' : ContDiff ℝ ∞ (fun w : P × P => (fderiv ℝ H w).comp (ContinuousLinearMap.inl ℝ P P)) := by
      have : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
      fun_prop
    let H' : C(P × P, P →L[ℝ] F) :=
      ⟨fun w : P × P => (fderiv ℝ H w).comp (ContinuousLinearMap.inl ℝ P P), hH'.continuous⟩
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun l => swapT F (cur H' ι l), ContDiff.continuousLinearMap_comp (swapT F) (ih _ H' hH'), fun l => ?_⟩
    refine hasFDerivAt_curry (cur H ι) (cur H' ι) (cur_continuous H' ι) (fun x m => ?_) l
    have h1 : HasFDerivAt H (fderiv ℝ H (m, ι x)) (m, ι x) :=
      (hH.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact h1.comp m (hasFDerivAt_prodMk_left m (ι x))

lemma cur_contDiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : C(X, P))
    (H : C(P × P, F)) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (cur H ι) :=
  contDiff_infty.2 fun n => cur_contDiff_nat ι n F H hH

end Curry

abbrev I := Set.Icc (-1:ℝ) 1
abbrev X := I × I
abbrev A := C(X, ℝ)
abbrev E := A × A × A × A

noncomputable def pr : ℝ → I := Set.projIcc (-1) 1 (by norm_num)

lemma pr_cont : Continuous pr := continuous_projIcc

lemma pr_of_mem {t : ℝ} (h : |t| ≤ 1) : ((pr t : I) : ℝ) = t := by
  have ht : t ∈ Set.Icc (-1:ℝ) 1 := abs_le.1 h
  simp [pr, Set.projIcc_of_mem _ ht]

lemma I_abs (a : I) : |(a:ℝ)| ≤ 1 := abs_le.2 a.2

noncomputable def Jgen (σ : C(X × ℝ, X)) (e : C(X, ℝ)) : A →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun z => ∫ t in (0:ℝ)..e z, f (σ (z, t)), by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          · fun_prop
          · fun_prop⟩
      map_add' := by
        intro f g
        ext z
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        apply intervalIntegral.integral_add
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      map_smul' := by
        intro c f
        ext z
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul _ _ }
    ‖e‖ (by
      intro f
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := e z)
        (f := fun t => f (σ (z, t))) (C := ‖f‖) (fun t _ => f.norm_coe_le_norm _)
      have h2 : |e z - 0| ≤ ‖e‖ := by simpa using e.norm_coe_le_norm z
      calc _ ≤ ‖f‖ * |e z - 0| := h1
        _ ≤ ‖e‖ * ‖f‖ := by rw [mul_comm]; gcongr)

lemma Jgen_apply (σ : C(X × ℝ, X)) (e : C(X, ℝ)) (f : A) (z : X) :
    Jgen σ e f z = ∫ t in (0:ℝ)..e z, f (σ (z, t)) := rfl

noncomputable def J₂ : A →L[ℝ] A :=
  Jgen ⟨fun w => (w.1.1, pr w.2), by have := pr_cont; fun_prop⟩ ⟨fun z => (z.2:ℝ), by fun_prop⟩

noncomputable def J₁ : A →L[ℝ] A :=
  Jgen ⟨fun w => (pr w.2, w.1.2), by have := pr_cont; fun_prop⟩ ⟨fun z => (z.1:ℝ), by fun_prop⟩

lemma J₂_apply (f : A) (z : X) : J₂ f z = ∫ t in (0:ℝ)..(z.2:ℝ), f (z.1, pr t) := rfl
lemma J₁_apply (f : A) (z : X) : J₁ f z = ∫ t in (0:ℝ)..(z.1:ℝ), f (pr t, z.2) := rfl

noncomputable def ιX : C(X, P) := ⟨fun z => ((z.1:ℝ), (z.2:ℝ)), by fun_prop⟩

noncomputable def mulC (f : C(ℝ × ℝ, ℝ)) : C(P × P, ℝ) :=
  ⟨fun w => f (w.1.1 * w.2.1, w.1.2 * w.2.2), by fun_prop⟩

noncomputable def sc (f : C(ℝ × ℝ, ℝ)) : P → A := cur (mulC f) ιX

lemma sc_apply (f : C(ℝ × ℝ, ℝ)) (l : P) (z : X) : sc f l z = f (l.1 * z.1, l.2 * z.2) := rfl

lemma sc_contDiff (f : C(ℝ × ℝ, ℝ)) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sc f) := by
  apply cur_contDiff
  show ContDiff ℝ ∞ (fun w : P × P => f (w.1.1 * w.2.1, w.1.2 * w.2.2))
  fun_prop

noncomputable def G (kt at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) (w : P × E) : E :=
  ( sc at' w.1 + w.1.2 • J₂ (w.2.2.1 * w.2.2.2.1),
    ContinuousMap.const X c + w.1.2 • J₂ (sc kt w.1 * w.2.1 * w.2.2.2.1),
    sc bt w.1 + w.1.1 • J₁ (w.2.2.2.2 * w.2.1),
    - (w.1.1 • J₁ (sc kt w.1 * w.2.1 * w.2.2.2.1)) )

noncomputable def Psi (kt at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) (w : P × E) : P × E :=
  (w.1, w.2 - G kt at' bt c w)

lemma G_contDiff (kt at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) (hk : ContDiff ℝ ∞ kt)
    (ha : ContDiff ℝ ∞ at') (hb : ContDiff ℝ ∞ bt) : ContDiff ℝ ∞ (G kt at' bt c) := by
  have h1 := sc_contDiff kt hk
  have h2 := sc_contDiff at' ha
  have h3 := sc_contDiff bt hb
  unfold G
  fun_prop

lemma Psi_contDiff (kt at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) (hk : ContDiff ℝ ∞ kt)
    (ha : ContDiff ℝ ∞ at') (hb : ContDiff ℝ ∞ bt) : ContDiff ℝ ∞ (Psi kt at' bt c) := by
  have := G_contDiff kt at' bt c hk ha hb
  unfold Psi
  fun_prop

noncomputable def U0 (at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) : E :=
  (ContinuousMap.const X (at' (0, 0)), ContinuousMap.const X c,
    ContinuousMap.const X (bt (0, 0)), 0)

lemma G_zero (kt at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) (U : E) :
    G kt at' bt c ((0 : P), U) = U0 at' bt c := by
  have hs : ∀ f : C(ℝ × ℝ, ℝ), sc f (0 : P) = ContinuousMap.const X (f (0, 0)) := by
    intro f; ext z; simp [sc_apply]
  simp [G, U0, hs]

section IFT
variable (kt at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ)

lemma Psi_zero (U : E) :
    Psi kt at' bt c ((0 : P), U) = ((0 : P), U - U0 at' bt c) := by
  simp [Psi, G_zero]

lemma exists_equiv (hΨ : ContDiff ℝ ∞ (Psi kt at' bt c)) :
    ∃ e : (P × E) ≃L[ℝ] (P × E),
      (e : P × E →L[ℝ] P × E) = fderiv ℝ (Psi kt at' bt c) ((0 : P), U0 at' bt c) := by
  set L := fderiv ℝ (Psi kt at' bt c) ((0 : P), U0 at' bt c) with hLdef
  have hL : HasFDerivAt (Psi kt at' bt c) L ((0 : P), U0 at' bt c) :=
    (hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun U : E => Psi kt at' bt c ((0 : P), U))
      (L.comp (ContinuousLinearMap.inr ℝ P E)) (U0 at' bt c) :=
    hL.comp (U0 at' bt c) (hasFDerivAt_prodMk_right (0 : P) (U0 at' bt c))
  have h2 : HasFDerivAt (fun U : E => Psi kt at' bt c ((0 : P), U))
      (ContinuousLinearMap.inr ℝ P E) (U0 at' bt c) := by
    simp only [Psi_zero]
    exact (hasFDerivAt_const (0 : P) _).prodMk ((hasFDerivAt_id _).sub_const _)
  have hinr : ∀ u : E, L ((0 : P), u) = ((0 : P), u) := by
    intro u
    have := congrArg (fun T : E →L[ℝ] P × E => T u) (h1.unique h2)
    simpa using this
  have h3 : HasFDerivAt (fun w : P × E => (Psi kt at' bt c w).1)
      ((ContinuousLinearMap.fst ℝ P E).comp L) ((0 : P), U0 at' bt c) :=
    hL.fst
  have h4 : HasFDerivAt (fun w : P × E => (Psi kt at' bt c w).1)
      (ContinuousLinearMap.fst ℝ P E) ((0 : P), U0 at' bt c) :=
    (ContinuousLinearMap.fst ℝ P E).hasFDerivAt
  have hfst : ∀ w : P × E, (L w).1 = w.1 := by
    intro w
    have := congrArg (fun T : P × E →L[ℝ] P => T w) (h3.unique h4)
    simpa using this
  have hsplit : ∀ (v : P) (u : E), L (v, u) = (v, (L (v, 0)).2 + u) := by
    intro v u
    have e1 : ((v, u) : P × E) = (v, 0) + ((0 : P), u) := by simp
    rw [e1, map_add, hinr]
    ext <;> simp [hfst]
  let B : P →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ P E).comp (L.comp (ContinuousLinearMap.inl ℝ P E))
  have hB : ∀ v : P, B v = (L (v, 0)).2 := fun v => rfl
  let L' : P × E →L[ℝ] P × E :=
    (ContinuousLinearMap.fst ℝ P E).prod
      (ContinuousLinearMap.snd ℝ P E - B.comp (ContinuousLinearMap.fst ℝ P E))
  have hL' : ∀ (v : P) (u : E), L' (v, u) = (v, u - B v) := fun v u => rfl
  refine ⟨ContinuousLinearEquiv.equivOfInverse L L' ?_ ?_, rfl⟩
  · rintro ⟨v, u⟩
    rw [hsplit, hL', hB]
    simp
  · rintro ⟨v, u⟩
    rw [hL', hsplit, hB]
    simp

lemma ift_package (hΨ : ContDiff ℝ ∞ (Psi kt at' bt c)) :
    ∃ (sol : P → E) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
      (∀ l : P, ‖l‖ < δ → sol l = G kt at' bt c (l, sol l) ∧
        sol l ∈ ball (U0 at' bt c) ε ∧ ContDiffAt ℝ ∞ sol l) ∧
      (∀ (l : P) (U : E), ‖l‖ < δ → U ∈ ball (U0 at' bt c) ε →
        U = G kt at' bt c (l, U) → U = sol l) := by
  obtain ⟨e, he⟩ := exists_equiv kt at' bt c hΨ
  set w0 : P × E := ((0 : P), U0 at' bt c) with hw0def
  have hd : HasFDerivAt (Psi kt at' bt c) (e : P × E →L[ℝ] P × E) w0 := by
    rw [he]
    exact (hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set φ := hΨ.contDiffAt.toOpenPartialHomeomorph (Psi kt at' bt c) hd hn with hφdef
  have hφ : (φ : P × E → P × E) = Psi kt at' bt c :=
    ContDiffAt.toOpenPartialHomeomorph_coe hΨ.contDiffAt hd hn
  have hw0 : w0 ∈ φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hΨ.contDiffAt hd hn
  let N : Set (P × E) := {w | fderiv ℝ (Psi kt at' bt c) w ∈
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap : ((P × E) ≃L[ℝ] (P × E)) → _)}
  have hN : IsOpen N := ContinuousLinearEquiv.isOpen.preimage (hΨ.continuous_fderiv (by simp))
  have hw0N : w0 ∈ N := ⟨e, he⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 ((φ.open_source.inter hN).mem_nhds ⟨hw0, hw0N⟩)
  have hΨ0 : Psi kt at' bt c w0 = ((0 : P), (0 : E)) := by
    rw [hw0def, Psi_zero, sub_self]
  have h0t : ((0 : P), (0 : E)) ∈ φ.target := by
    have := φ.map_source hw0
    rwa [hφ, hΨ0] at this
  have hsymm0 : φ.symm ((0 : P), (0 : E)) = w0 := by
    have := φ.left_inv hw0
    rwa [hφ, hΨ0] at this
  have hcont : ContinuousAt φ.symm ((0 : P), (0 : E)) := φ.continuousAt_symm h0t
  have ev1 : ∀ᶠ y in 𝓝 ((0 : P), (0 : E)), φ.symm y ∈ ball w0 r :=
    hcont.eventually (by rw [hsymm0]; exact ball_mem_nhds _ hr)
  have ev2 : ∀ᶠ y in 𝓝 ((0 : P), (0 : E)), y ∈ φ.target := φ.open_target.mem_nhds h0t
  have hc0 : Tendsto (fun l : P => (l, (0 : E))) (𝓝 0) (𝓝 ((0 : P), (0 : E))) :=
    (Continuous.prodMk continuous_id continuous_const).tendsto 0
  obtain ⟨δ2, hδ2, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc0.eventually (ev1.and ev2))
  refine ⟨fun l => (φ.symm (l, 0)).2, min δ2 r, r, lt_min hδ2 hr, hr, ?_, ?_⟩
  · intro l hl
    have hl2 : l ∈ ball (0 : P) δ2 := by
      rw [mem_ball_zero_iff]; exact hl.trans_le (min_le_left _ _)
    obtain ⟨hy1, hy2⟩ := hball l hl2
    have hsrc := hrsub hy1
    have hri : Psi kt at' bt c (φ.symm (l, 0)) = (l, 0) := by
      have := φ.right_inv hy2
      rwa [hφ] at this
    have hfst : (φ.symm (l, (0 : E))).1 = l := congrArg Prod.fst hri
    have hpair : φ.symm (l, (0 : E)) = (l, (φ.symm (l, (0 : E))).2) := by
      ext : 1
      · exact hfst
      · rfl
    refine ⟨?_, ?_, ?_⟩
    · have h2 := congrArg Prod.snd hri
      simp only [Psi] at h2
      rw [← hpair]
      exact sub_eq_zero.1 h2
    · have h1 : dist (φ.symm (l, (0 : E))) w0 < r := hy1
      rw [Prod.dist_eq] at h1
      exact mem_ball.2 (max_lt_iff.1 h1).2
    · obtain ⟨e', he'⟩ := hsrc.2
      have hd' : HasFDerivAt φ (e' : P × E →L[ℝ] P × E) (φ.symm (l, 0)) := by
        rw [hφ, he']
        exact (hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hcd : ContDiffAt ℝ ∞ φ (φ.symm (l, 0)) := by rw [hφ]; exact hΨ.contDiffAt
      have hs := φ.contDiffAt_symm hy2 hd' hcd
      have hm : ContDiffAt ℝ ∞ (fun l : P => (l, (0 : E))) l := by fun_prop
      exact contDiffAt_snd.comp l (hs.comp l hm)
  · intro l U hl hU hfix
    have hmem : (l, U) ∈ ball w0 r := by
      rw [mem_ball, Prod.dist_eq]
      refine max_lt ?_ hU
      show dist l (0 : P) < r
      rw [dist_zero_right]
      exact hl.trans_le (min_le_right _ _)
    have hsrc := (hrsub hmem).1
    have hΨl : Psi kt at' bt c (l, U) = (l, 0) := by
      simp only [Psi]
      rw [← hfix, sub_self]
    have := φ.left_inv hsrc
    rw [hφ, hΨl] at this
    simp [this]

end IFT

section Scaling

lemma mulI (a b : I) : |(a:ℝ) * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ (I_abs a) (abs_nonneg _) (I_abs b)

noncomputable def scl (ρ : X) : C(X, X) :=
  ⟨fun z => (pr (ρ.1 * z.1), pr (ρ.2 * z.2)), by have := pr_cont; fun_prop⟩

lemma scl_fst (ρ z : X) : (((scl ρ z).1 : I) : ℝ) = ρ.1 * z.1 := pr_of_mem (mulI _ _)
lemma scl_snd (ρ z : X) : (((scl ρ z).2 : I) : ℝ) = ρ.2 * z.2 := pr_of_mem (mulI _ _)

noncomputable def SE (ρ : X) (U : E) : E :=
  (U.1.comp (scl ρ), U.2.1.comp (scl ρ), U.2.2.1.comp (scl ρ), U.2.2.2.comp (scl ρ))

lemma sc_comp (f : C(ℝ × ℝ, ℝ)) (l : P) (ρ : X) :
    (sc f l).comp (scl ρ) = sc f (ρ.1 * l.1, ρ.2 * l.2) := by
  ext z
  simp only [ContinuousMap.comp_apply, sc_apply, scl_fst, scl_snd]
  congr 2 <;> ring

lemma uIcc_abs (y : I) {t : ℝ} (ht : t ∈ Set.uIcc (0:ℝ) (y:ℝ)) : |t| ≤ 1 := by
  have h1 := y.2.1
  have h2 := y.2.2
  rw [Set.mem_uIcc] at ht
  rw [abs_le]
  rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]

lemma J₂_comp (f : A) (ρ : X) : (J₂ f).comp (scl ρ) = (ρ.2 : ℝ) • J₂ (f.comp (scl ρ)) := by
  ext z
  simp only [ContinuousMap.comp_apply, J₂_apply, ContinuousMap.smul_apply, smul_eq_mul, scl_snd]
  have h1 : ∫ t in (0:ℝ)..(z.2:ℝ), f (scl ρ (z.1, pr t))
      = ∫ t in (0:ℝ)..(z.2:ℝ), f ((scl ρ z).1, pr ((ρ.2:ℝ) * t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : |t| ≤ 1 := uIcc_abs z.2 ht
    simp only [scl, ContinuousMap.coe_mk, pr_of_mem ht1]
  rw [h1, intervalIntegral.mul_integral_comp_mul_left (f := fun t => f ((scl ρ z).1, pr t))]
  simp

lemma J₁_comp (f : A) (ρ : X) : (J₁ f).comp (scl ρ) = (ρ.1 : ℝ) • J₁ (f.comp (scl ρ)) := by
  ext z
  simp only [ContinuousMap.comp_apply, J₁_apply, ContinuousMap.smul_apply, smul_eq_mul, scl_fst]
  have h1 : ∫ t in (0:ℝ)..(z.1:ℝ), f (scl ρ (pr t, z.2))
      = ∫ t in (0:ℝ)..(z.1:ℝ), f (pr ((ρ.1:ℝ) * t), (scl ρ z).2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : |t| ≤ 1 := uIcc_abs z.1 ht
    simp only [scl, ContinuousMap.coe_mk, pr_of_mem ht1]
  rw [h1, intervalIntegral.mul_integral_comp_mul_left (f := fun t => f (pr t, (scl ρ z).2))]
  simp

lemma SE_G (kt at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) (ρ : X) (l : P) (U : E) :
    SE ρ (G kt at' bt c (l, U)) = G kt at' bt c ((ρ.1 * l.1, ρ.2 * l.2), SE ρ U) := by
  simp only [SE, G, ContinuousMap.add_comp, ContinuousMap.smul_comp, ContinuousMap.mul_comp,
    ContinuousMap.neg_comp, ContinuousMap.const_comp, J₂_comp, J₁_comp, sc_comp, smul_smul]
  simp [mul_comm]

lemma SE_U0 (at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) (ρ : X) : SE ρ (U0 at' bt c) = U0 at' bt c := by
  simp [SE, U0]

lemma comp_dist {f g : A} (σ : C(X, X)) {ε : ℝ} (hε : 0 < ε) (h : dist f g < ε) :
    dist (f.comp σ) (g.comp σ) < ε :=
  (ContinuousMap.dist_lt_iff hε).2 fun x => (ContinuousMap.dist_lt_iff hε).1 h _

lemma SE_dist (ρ : X) (U U' : E) {ε : ℝ} (hε : 0 < ε) (h : dist U U' < ε) :
    dist (SE ρ U) (SE ρ U') < ε := by
  simp only [Prod.dist_eq, max_lt_iff, SE] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨comp_dist _ hε h1, comp_dist _ hε h2, comp_dist _ hε h3, comp_dist _ hε h4⟩

lemma deriv_helper (g : ℝ → ℝ) (hg : Continuous g) (F : ℝ → ℝ) (h : ℝ)
    (hF : ∀ t, |t| < h → F t = ∫ τ in (0:ℝ)..t, g τ) (t : ℝ) (ht : |t| < h) :
    HasDerivAt F (g t) t := by
  have h1 : HasDerivAt (fun u => ∫ τ in (0:ℝ)..u, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  refine h1.congr_of_eventuallyEq ?_
  have hopen : IsOpen {u : ℝ | |u| < h} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds ht] with u hu using hF u hu

lemma J₂_scaled {h : ℝ} (hh : 0 < h) (f : A) (s t : ℝ) (ht : |t| < h) :
    h * J₂ f (pr (s / h), pr (t / h)) = ∫ τ in (0:ℝ)..t, f (pr (s / h), pr (τ / h)) := by
  have h1 : |t / h| ≤ 1 := by
    rw [abs_div, abs_of_pos hh]; exact (div_le_one hh).2 ht.le
  rw [J₂_apply]
  simp only [pr_of_mem h1]
  rw [intervalIntegral.integral_comp_div (fun τ => f (pr (s / h), pr τ)) hh.ne']
  simp

lemma J₁_scaled {h : ℝ} (hh : 0 < h) (f : A) (s t : ℝ) (hs : |s| < h) :
    h * J₁ f (pr (s / h), pr (t / h)) = ∫ σ in (0:ℝ)..s, f (pr (σ / h), pr (t / h)) := by
  have h1 : |s / h| ≤ 1 := by
    rw [abs_div, abs_of_pos hh]; exact (div_le_one hh).2 hs.le
  rw [J₁_apply]
  simp only [pr_of_mem h1]
  rw [intervalIntegral.integral_comp_div (fun τ => f (pr τ, pr (t / h))) hh.ne']
  simp

end Scaling

noncomputable def oneX : X := (⟨1, by norm_num⟩, ⟨1, by norm_num⟩)

lemma scl_one (ρ : X) : scl ρ oneX = ρ := by
  have h1 : ∀ a : I, pr ((a:ℝ) * 1) = a := by
    intro a
    apply Subtype.ext
    rw [pr_of_mem (by simpa using I_abs a)]
    simp
  exact Prod.ext (h1 ρ.1) (h1 ρ.2)

theorem exists_sol (kt at' bt : C(ℝ × ℝ, ℝ)) (c : ℝ) (hk : ContDiff ℝ ∞ kt)
    (ha : ContDiff ℝ ∞ at') (hb : ContDiff ℝ ∞ bt) :
    ∃ (h : ℝ) (α p β q : ℝ × ℝ → ℝ), 0 < h ∧
      ContDiffOn ℝ ∞ α (ball 0 h) ∧ ContDiffOn ℝ ∞ p (ball 0 h) ∧
      ContDiffOn ℝ ∞ β (ball 0 h) ∧ ContDiffOn ℝ ∞ q (ball 0 h) ∧
      ∀ s t : ℝ, |s| < h → |t| < h →
        HasDerivAt (fun y => α (s, y) - at' (s, y)) (p (s, t) * β (s, t)) t ∧
        HasDerivAt (fun y => p (s, y)) (kt (s, t) * α (s, t) * β (s, t)) t ∧
        HasDerivAt (fun x => β (x, t) - bt (x, t)) (q (s, t) * α (s, t)) s ∧
        HasDerivAt (fun x => q (x, t)) (-(kt (s, t) * α (s, t) * β (s, t))) s ∧
        α (s, 0) = at' (s, 0) ∧ p (s, 0) = c ∧ β (0, t) = bt (0, t) := by
  obtain ⟨sol, δ, ε, hδ, hε, hsol, huniq⟩ :=
    ift_package kt at' bt c (Psi_contDiff kt at' bt c hk ha hb)
  set h : ℝ := δ / 2 with hhdef
  have hh : 0 < h := by positivity
  have hhδ : h < δ := by rw [hhdef]; linarith
  have hnorm : ∀ s t : ℝ, |s| < h → |t| < h → ‖((s, t) : P)‖ < δ := by
    intro s t hs ht
    rw [Prod.norm_def]
    exact (max_lt hs ht).trans hhδ
  have hl0 : ‖((h, h) : P)‖ < δ := by
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_of_pos hh, max_self]
    exact hhδ
  obtain ⟨V, hVdef⟩ : ∃ V : E, V = sol (h, h) := ⟨_, rfl⟩
  have hV : V = G kt at' bt c ((h, h), V) := by rw [hVdef]; exact (hsol _ hl0).1
  have hVball : V ∈ ball (U0 at' bt c) ε := by rw [hVdef]; exact (hsol _ hl0).2.1
  have hprd : ∀ s : ℝ, |s| < h → ((pr (s / h) : I) : ℝ) = s / h := by
    intro s hs
    apply pr_of_mem
    rw [abs_div, abs_of_pos hh]; exact (div_le_one hh).2 hs.le
  -- identification
  have hid : ∀ s t : ℝ, |s| < h → |t| < h →
      sol (s, t) = SE (pr (s / h), pr (t / h)) V := by
    intro s t hs ht
    symm
    have e1 : ((s, t) : P) = (((pr (s / h) : I) : ℝ) * h, ((pr (t / h) : I) : ℝ) * h) := by
      rw [hprd s hs, hprd t ht, div_mul_cancel₀ _ hh.ne', div_mul_cancel₀ _ hh.ne']
    apply huniq _ _ (hnorm s t hs ht)
    · rw [← SE_U0 at' bt c (pr (s / h), pr (t / h))]
      exact mem_ball.2 (SE_dist _ _ _ hε (mem_ball.1 hVball))
    · conv_lhs => rw [hV]
      rw [SE_G, e1]
  have hev : ∀ (s t : ℝ) (hs : |s| < h) (ht : |t| < h),
      (sol (s, t)).1 oneX = V.1 (pr (s / h), pr (t / h)) ∧
      (sol (s, t)).2.1 oneX = V.2.1 (pr (s / h), pr (t / h)) ∧
      (sol (s, t)).2.2.1 oneX = V.2.2.1 (pr (s / h), pr (t / h)) ∧
      (sol (s, t)).2.2.2 oneX = V.2.2.2 (pr (s / h), pr (t / h)) := by
    intro s t hs ht
    rw [hid s t hs ht]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [SE, ContinuousMap.comp_apply, scl_one]
  -- pointwise fixed point equations
  have e1 : ∀ z : X, V.1 z = at' (h * z.1, h * z.2) + h * J₂ (V.2.1 * V.2.2.1) z := by
    intro z
    have := congrArg (fun U : E => U.1 z) hV
    simpa [G, sc_apply] using this
  have e2 : ∀ z : X, V.2.1 z = c + h * J₂ (sc kt (h, h) * V.1 * V.2.2.1) z := by
    intro z
    have := congrArg (fun U : E => U.2.1 z) hV
    simpa [G, sc_apply] using this
  have e3 : ∀ z : X, V.2.2.1 z = bt (h * z.1, h * z.2) + h * J₁ (V.2.2.2 * V.1) z := by
    intro z
    have := congrArg (fun U : E => U.2.2.1 z) hV
    simpa [G, sc_apply] using this
  have e4 : ∀ z : X, V.2.2.2 z = -(h * J₁ (sc kt (h, h) * V.1 * V.2.2.1) z) := by
    intro z
    have := congrArg (fun U : E => U.2.2.2 z) hV
    simpa [G, sc_apply] using this
  have hmul : ∀ s : ℝ, h * (s / h) = s := fun s => mul_div_cancel₀ s hh.ne'
  have hpc := pr_cont
  have hcd : ∀ (ev : E →L[ℝ] ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ev (sol z)) (ball 0 h) := by
    intro ev z hz
    have hz' : ‖z‖ < δ := (mem_ball_zero_iff.1 hz).trans hhδ
    exact (ev.contDiff.contDiffAt.comp z (hsol z hz').2.2).contDiffWithinAt
  let ev1 : E →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ oneX).comp (ContinuousLinearMap.fst ℝ A _)
  let ev2 : E →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ oneX).comp
    ((ContinuousLinearMap.fst ℝ A _).comp (ContinuousLinearMap.snd ℝ A _))
  let ev3 : E →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ oneX).comp
    ((ContinuousLinearMap.fst ℝ A _).comp
      ((ContinuousLinearMap.snd ℝ A _).comp (ContinuousLinearMap.snd ℝ A _)))
  let ev4 : E →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ oneX).comp
    ((ContinuousLinearMap.snd ℝ A _).comp
      ((ContinuousLinearMap.snd ℝ A _).comp (ContinuousLinearMap.snd ℝ A _)))
  refine ⟨h, fun z => (sol z).1 oneX, fun z => (sol z).2.1 oneX, fun z => (sol z).2.2.1 oneX,
    fun z => (sol z).2.2.2 oneX, hh, hcd ev1, hcd ev2, hcd ev3, hcd ev4, ?_⟩
  intro s t hs ht
  obtain ⟨i1, i2, i3, i4⟩ := hev s t hs ht
  have h0 : |(0:ℝ)| < h := by simpa using hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key := deriv_helper (fun τ => (V.2.1 * V.2.2.1) (pr (s / h), pr (τ / h)))
      (by fun_prop) (fun y => (sol (s, y)).1 oneX - at' (s, y)) h (fun y hy => by
        rw [(hev s y hs hy).1, e1, ← J₂_scaled hh _ s y hy, hprd s hs, hprd y hy, hmul, hmul]
        ring) t ht
    simpa [i2, i3] using key
  · have key := deriv_helper (fun τ => (sc kt (h, h) * V.1 * V.2.2.1) (pr (s / h), pr (τ / h)))
      (by fun_prop) (fun y => (sol (s, y)).2.1 oneX - c) h (fun y hy => by
        rw [(hev s y hs hy).2.1, e2, ← J₂_scaled hh _ s y hy]
        ring) t ht
    have key2 := key.add_const c
    simpa [i1, i3, sc_apply, hprd s hs, hprd t ht, hmul] using key2
  · have key := deriv_helper (fun σ => (V.2.2.2 * V.1) (pr (σ / h), pr (t / h)))
      (by fun_prop) (fun x => (sol (x, t)).2.2.1 oneX - bt (x, t)) h (fun x hx => by
        rw [(hev x t hx ht).2.2.1, e3, ← J₁_scaled hh _ x t hx, hprd x hx, hprd t ht, hmul, hmul]
        ring) s hs
    simpa [i1, i4] using key
  · have key := deriv_helper (fun σ => (sc kt (h, h) * V.1 * V.2.2.1) (pr (σ / h), pr (t / h)))
      (by fun_prop) (fun x => -(sol (x, t)).2.2.2 oneX) h (fun x hx => by
        rw [(hev x t hx ht).2.2.2, e4, ← J₁_scaled hh _ x t hx]
        ring) s hs
    have key2 := key.fun_neg
    simpa [i1, i3, sc_apply, hprd s hs, hprd t ht, hmul] using key2
  · show (sol (s, 0)).1 oneX = at' (s, 0)
    rw [(hev s 0 hs h0).1, e1]
    have := J₂_scaled hh (V.2.1 * V.2.2.1) s 0 h0
    rw [intervalIntegral.integral_same] at this
    rw [this, hprd s hs, hprd 0 h0, hmul, hmul, add_zero]
  · show (sol (s, 0)).2.1 oneX = c
    rw [(hev s 0 hs h0).2.1, e2]
    have := J₂_scaled hh (sc kt (h, h) * V.1 * V.2.2.1) s 0 h0
    rw [intervalIntegral.integral_same] at this
    rw [this, add_zero]
  · show (sol (0, t)).2.2.1 oneX = bt (0, t)
    rw [(hev 0 t h0 ht).2.2.1, e3]
    have := J₁_scaled hh (V.2.2.2 * V.1) 0 t h0
    rw [intervalIntegral.integral_same] at this
    rw [this, hprd 0 h0, hprd t ht, hmul, hmul, add_zero]


section Final
open OMA.S_mo_405919

lemma mem_square {r : ℝ} {z : ℝ × ℝ} : z ∈ square r ↔ |z.1| < r ∧ |z.2| < r := by
  simp [square, axisInterval, abs_lt]

lemma square_eq_ball (r : ℝ) : square r = ball (0 : ℝ × ℝ) r := by
  ext z
  rw [mem_square, mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
    Real.norm_eq_abs]

lemma axis_eq_ball (r : ℝ) : axisInterval r = ball (0 : ℝ) r := by
  rw [Real.ball_eq_Ioo]; simp [axisInterval]

lemma ext_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [HasContDiffBump V]
    (f : V → ℝ) (r : ℝ) (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (ball 0 r)) :
    ∃ g : V → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ ball (0 : V) (r / 4), g z = f z := by
  let ψ : ContDiffBump (0 : V) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun z => ψ z * f z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : V) r
    · exact ψ.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hz2 : z ∈ (closedBall (0 : V) (r / 2))ᶜ := by
        intro hc
        apply hz
        rw [mem_ball]
        rw [mem_closedBall] at hc
        linarith
      have hev : (fun z => ψ z * f z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz2] with y hy
        have : ψ y = 0 := by
          apply ψ.zero_of_le_dist
          simp only [mem_compl_iff, mem_closedBall, not_le] at hy
          exact hy.le
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro z hz
    have : ψ z = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [this]

lemma one_solution (K : Point → ℝ) (a b : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hK : ContDiffOn ℝ ∞ K (square r))
    (ha : ContDiffOn ℝ ∞ a (axisInterval r)) (hb : ContDiffOn ℝ ∞ b (axisInterval r))
    (hab : ∀ t ∈ axisInterval r, 0 < a t ∧ 0 < b t) (c : ℝ) :
    ∃ (h0 : ℝ) (α β : Point → ℝ), 0 < h0 ∧ h0 ≤ r ∧
      (∀ h : ℝ, 0 < h → h ≤ h0 → HasSmoothGoursatSolution K a b h α β) ∧
      HasDerivAt (fun y => α (0, y)) (c * b 0) 0 := by
  rw [square_eq_ball] at hK
  rw [axis_eq_ball] at ha hb
  obtain ⟨gK, hgK, hgK'⟩ := ext_smooth K r hr hK
  obtain ⟨ga, hga, hga'⟩ := ext_smooth a r hr ha
  obtain ⟨gb, hgb, hgb'⟩ := ext_smooth b r hr hb
  let kt : C(ℝ × ℝ, ℝ) := ⟨gK, hgK.continuous⟩
  let at' : C(ℝ × ℝ, ℝ) := ⟨fun z => ga z.1, by have := hga.continuous; fun_prop⟩
  let bt : C(ℝ × ℝ, ℝ) := ⟨fun z => gb z.2, by have := hgb.continuous; fun_prop⟩
  have hkt : ContDiff ℝ ∞ kt := hgK
  have hat : ContDiff ℝ ∞ at' := hga.comp contDiff_fst
  have hbt : ContDiff ℝ ∞ bt := hgb.comp contDiff_snd
  obtain ⟨h1, α, p, β, q, hh1, hα, hp, hβ, hq, hsys⟩ := exists_sol kt at' bt c hkt hat hbt
  have h00 : (0 : ℝ) ∈ ball (0 : ℝ) (r / 4) := mem_ball_self (by positivity)
  have h0r : (0 : ℝ) ∈ axisInterval r := by rw [axis_eq_ball]; exact mem_ball_self hr
  have hz0 : |(0 : ℝ)| < h1 := by simpa using hh1
  obtain ⟨-, -, -, -, hα0, hp0, hβ0⟩ := hsys 0 0 hz0 hz0
  have hα0' : 0 < α (0, 0) := by
    rw [hα0]; show 0 < ga 0
    rw [hga' 0 h00]; exact (hab 0 h0r).1
  have hβ0' : 0 < β (0, 0) := by
    rw [hβ0]; show 0 < gb 0
    rw [hgb' 0 h00]; exact (hab 0 h0r).2
  have hmem0 : ball (0 : ℝ × ℝ) h1 ∈ 𝓝 ((0, 0) : ℝ × ℝ) := ball_mem_nhds _ hh1
  have hcα : ContinuousAt α ((0, 0) : ℝ × ℝ) := hα.continuousOn.continuousAt hmem0
  have hcβ : ContinuousAt β ((0, 0) : ℝ × ℝ) := hβ.continuousOn.continuousAt hmem0
  have hev : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), 0 < α z ∧ 0 < β z :=
    (hcα.eventually (lt_mem_nhds hα0')).and (hcβ.eventually (lt_mem_nhds hβ0'))
  obtain ⟨h2, hh2, hpos⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min (min h1 h2) (r / 4), α, β, by positivity, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans (by linarith)
  · intro h hh hle
    have hle1 : h ≤ h1 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hle2 : h ≤ h2 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hle3 : h ≤ r / 4 := hle.trans (min_le_right _ _)
    have hsub : square h ⊆ ball (0 : ℝ × ℝ) h1 := by
      rw [square_eq_ball]; exact ball_subset_ball hle1
    have hposz : ∀ z ∈ square h, 0 < α z ∧ 0 < β z := by
      intro z hz
      apply hpos
      rw [square_eq_ball] at hz
      exact ball_subset_ball hle2 hz
    have hKz : ∀ z ∈ square h, gK z = K z := by
      intro z hz
      rw [square_eq_ball] at hz
      exact hgK' z (ball_subset_ball hle3 hz)
    have hopen : ∀ (s t : ℝ), |s| < h → |t| < h → ∀ᶠ y in 𝓝 t, (s, y) ∈ square h := by
      intro s t hs ht
      have ho : IsOpen {u : ℝ | |u| < h} := isOpen_lt continuous_abs continuous_const
      filter_upwards [ho.mem_nhds ht] with y hy using mem_square.2 ⟨hs, hy⟩
    have hopen' : ∀ (s t : ℝ), |s| < h → |t| < h → ∀ᶠ x in 𝓝 s, (x, t) ∈ square h := by
      intro s t hs ht
      have ho : IsOpen {u : ℝ | |u| < h} := isOpen_lt continuous_abs continuous_const
      filter_upwards [ho.mem_nhds hs] with x hx using mem_square.2 ⟨hx, ht⟩
    -- first derivatives
    have hdy : ∀ w ∈ square h, dy α w = p w * β w := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_square.1 hw
      obtain ⟨d1, -, -, -, -, -, -⟩ := hsys w.1 w.2 (hw1.trans_le hle1) (hw2.trans_le hle1)
      have d1' := d1.add_const (ga w.1)
      have : (fun y => α (w.1, y) - at' (w.1, y) + ga w.1) = fun y => α (w.1, y) := by
        funext y; show α (w.1, y) - ga w.1 + ga w.1 = _; ring
      rw [this] at d1'
      exact d1'.deriv
    have hdx : ∀ w ∈ square h, dx β w = q w * α w := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_square.1 hw
      obtain ⟨-, -, d3, -, -, -, -⟩ := hsys w.1 w.2 (hw1.trans_le hle1) (hw2.trans_le hle1)
      have d3' := d3.add_const (gb w.2)
      have : (fun x => β (x, w.2) - bt (x, w.2) + gb w.2) = fun x => β (x, w.2) := by
        funext x; show β (x, w.2) - gb w.2 + gb w.2 = _; ring
      rw [this] at d3'
      exact d3'.deriv
    have h2le : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    refine ⟨⟨(hα.mono hsub).of_le h2le, (hβ.mono hsub).of_le h2le, ?_⟩,
      hα.mono hsub, hβ.mono hsub, ?_, ?_⟩
    · intro z hz
      obtain ⟨hz1, hz2⟩ := mem_square.1 hz
      obtain ⟨-, d2, -, d4, -, -, -⟩ := hsys z.1 z.2 (hz1.trans_le hle1) (hz2.trans_le hle1)
      refine ⟨(hposz z hz).1, (hposz z hz).2, ?_, ?_⟩
      · have he : (fun y => dy α (z.1, y) / β (z.1, y)) =ᶠ[𝓝 z.2] fun y => p (z.1, y) := by
          filter_upwards [hopen z.1 z.2 hz1 hz2] with y hy
          rw [hdy _ hy, mul_div_cancel_right₀ _ (hposz _ hy).2.ne']
        show deriv (fun y => dy α (z.1, y) / β (z.1, y)) z.2 = _
        rw [he.deriv_eq, d2.deriv, ← hKz z hz]
        rfl
      · have he : (fun x => dx β (x, z.2) / α (x, z.2)) =ᶠ[𝓝 z.1] fun x => q (x, z.2) := by
          filter_upwards [hopen' z.1 z.2 hz1 hz2] with x hx
          rw [hdx _ hx, mul_div_cancel_right₀ _ (hposz _ hx).1.ne']
        show deriv (fun x => dx β (x, z.2) / α (x, z.2)) z.1 = _
        rw [he.deriv_eq, d4.deriv, ← hKz z hz]
        rfl
    · intro x hx
      have hx' : |x| < h := by simpa [axisInterval, abs_lt] using hx
      obtain ⟨-, -, -, -, e5, -, -⟩ := hsys x 0 (hx'.trans_le hle1) hz0
      rw [e5]
      show ga x = a x
      exact hga' x (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact hx'.trans_le hle3)
    · intro y hy
      have hy' : |y| < h := by simpa [axisInterval, abs_lt] using hy
      obtain ⟨-, -, -, -, -, -, e7⟩ := hsys 0 y hz0 (hy'.trans_le hle1)
      rw [e7]
      show gb y = b y
      exact hgb' y (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact hy'.trans_le hle3)
  · obtain ⟨d1, -, -, -, -, -, -⟩ := hsys 0 0 hz0 hz0
    have d1' := d1.add_const (ga 0)
    have : (fun y => α (0, y) - at' (0, y) + ga 0) = fun y => α (0, y) := by
      funext y; show α (0, y) - ga 0 + ga 0 = _; ring
    rw [this, hp0, hβ0] at d1'
    have e : bt (0, 0) = b 0 := hgb' 0 h00
    rwa [e] at d1'

theorem part1 (K : Point → ℝ) (a b : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hK : ContDiffOn ℝ ∞ K (square r))
    (ha : ContDiffOn ℝ ∞ a (axisInterval r)) (hb : ContDiffOn ℝ ∞ b (axisInterval r))
    (hab : ∀ t ∈ axisInterval r, 0 < a t ∧ 0 < b t) :
    ∃ (h : ℝ) (α₁ β₁ α₂ β₂ : Point → ℝ), 0 < h ∧ h ≤ r ∧
        HasSmoothGoursatSolution K a b h α₁ β₁ ∧
        HasSmoothGoursatSolution K a b h α₂ β₂ ∧
        ¬ ∃ t : ℝ, 0 < t ∧ t ≤ h ∧
          Set.EqOn α₁ α₂ (square t) ∧ Set.EqOn β₁ β₂ (square t) := by
  obtain ⟨h1, α₁, β₁, hh1, hr1, hs1, hd1⟩ := one_solution K a b r hr hK ha hb hab 0
  obtain ⟨h2, α₂, β₂, hh2, hr2, hs2, hd2⟩ := one_solution K a b r hr hK ha hb hab 1
  refine ⟨min h1 h2, α₁, β₁, α₂, β₂, lt_min hh1 hh2, (min_le_left _ _).trans hr1,
    hs1 _ (lt_min hh1 hh2) (min_le_left _ _), hs2 _ (lt_min hh1 hh2) (min_le_right _ _), ?_⟩
  rintro ⟨t, ht, -, hEq, -⟩
  have hev : (fun y => α₂ (0, y)) =ᶠ[𝓝 (0 : ℝ)] fun y => α₁ (0, y) := by
    have ho : IsOpen {u : ℝ | |u| < t} := isOpen_lt continuous_abs continuous_const
    have h0 : (0 : ℝ) ∈ {u : ℝ | |u| < t} := by simpa using ht
    filter_upwards [ho.mem_nhds h0] with y hy
    exact (hEq (mem_square.2 ⟨by simpa using ht, hy⟩)).symm
  have hd1' := hd1.congr_of_eventuallyEq hev
  have := hd1'.unique hd2
  have hb0 : 0 < b 0 := (hab 0 (by simp [axisInterval, hr])).2
  simp at this
  linarith

end Final

section Part2
open OMA.S_mo_405919

lemma eval_slice (Q : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (MvPolynomial.aeval ![Polynomial.X, 0] Q : Polynomial ℝ).eval x
      = MvPolynomial.eval ![x, 0] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, MvPolynomial.eval_X]
    fin_cases i <;> simp

lemma no_inverse (D R : Polynomial ℝ) (h : ℝ) (hh : 0 < h)
    (hRD : ∀ x ∈ Set.Ioo (-h) h, R.eval x * D.eval x = 1)
    (hD : D.eval 0 ≠ D.eval 1) : False := by
  have h1 : R * D = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (by linarith : -h < h)).mono
    intro x hx
    simp [hRD x hx]
  have hu : IsUnit D := IsUnit.of_mul_eq_one R (by rw [mul_comm]; exact h1)
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
  obtain ⟨cst, hc⟩ := Polynomial.natDegree_eq_zero.1 hdeg
  apply hD
  rw [← hc]
  simp

noncomputable def ra (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * (z.2 + 1 / 2) / (c * ((z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 + 1))

noncomputable def rb (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - (z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2) /
    (c * (z.2 + 1 / 2) * ((z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 + 1))

lemma dAy (c : ℝ) (hc : c ≠ 0) (u y : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * (y + 1 / 2) / (c * (u ^ 2 * (y + 1 / 2) ^ 2 + 1)))
      (2 * (1 - u ^ 2 * (y + 1 / 2) ^ 2) / (c * (u ^ 2 * (y + 1 / 2) ^ 2 + 1) ^ 2)) y := by
  have hY : HasDerivAt (fun y : ℝ => y + 1 / 2) 1 y := (hasDerivAt_id' y).add_const _
  have hden := (((hY.fun_pow 2).const_mul (u ^ 2)).add_const 1).const_mul c
  have hpos : 0 < u ^ 2 * (y + 1 / 2) ^ 2 + 1 := by positivity
  have hne : c * (u ^ 2 * (y + 1 / 2) ^ 2 + 1) ≠ 0 := mul_ne_zero hc hpos.ne'
  have := (hY.const_mul 2).fun_div hden hne
  refine this.congr_deriv ?_
  field_simp
  ring

lemma dPy (u y : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * (y + 1 / 2) / (u ^ 2 * (y + 1 / 2) ^ 2 + 1))
      (2 * (1 - u ^ 2 * (y + 1 / 2) ^ 2) / (u ^ 2 * (y + 1 / 2) ^ 2 + 1) ^ 2) y := by
  have hY : HasDerivAt (fun y : ℝ => y + 1 / 2) 1 y := (hasDerivAt_id' y).add_const _
  have hden := ((hY.fun_pow 2).const_mul (u ^ 2)).add_const 1
  have hpos : 0 < u ^ 2 * (y + 1 / 2) ^ 2 + 1 := by positivity
  have := (hY.const_mul 2).fun_div hden hpos.ne'
  refine this.congr_deriv ?_
  field_simp
  ring

lemma dBx (c : ℝ) (hc : c ≠ 0) (v : ℝ) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - (x + 1 / 2) ^ 2 * v ^ 2) /
        (c * v * ((x + 1 / 2) ^ 2 * v ^ 2 + 1)))
      (-4 * (x + 1 / 2) * v / (c * ((x + 1 / 2) ^ 2 * v ^ 2 + 1) ^ 2)) x := by
  have hX : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 x := (hasDerivAt_id' x).add_const _
  have hnum := ((hX.fun_pow 2).mul_const (v ^ 2)).const_sub 1
  have hden := (((hX.fun_pow 2).mul_const (v ^ 2)).add_const 1).const_mul (c * v)
  have hpos : 0 < (x + 1 / 2) ^ 2 * v ^ 2 + 1 := by positivity
  have hne : c * v * ((x + 1 / 2) ^ 2 * v ^ 2 + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc hv) hpos.ne'
  have := hnum.fun_div hden hne
  refine this.congr_deriv ?_
  field_simp
  ring

lemma dQx (v x : ℝ) :
    HasDerivAt (fun x : ℝ => -2 * (x + 1 / 2) / ((x + 1 / 2) ^ 2 * v ^ 2 + 1))
      (-2 * (1 - (x + 1 / 2) ^ 2 * v ^ 2) / ((x + 1 / 2) ^ 2 * v ^ 2 + 1) ^ 2) x := by
  have hX : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 x := (hasDerivAt_id' x).add_const _
  have hden := ((hX.fun_pow 2).mul_const (v ^ 2)).add_const 1
  have hpos : 0 < (x + 1 / 2) ^ 2 * v ^ 2 + 1 := by positivity
  have := (hX.const_mul (-2)).fun_div hden hpos.ne'
  refine this.congr_deriv ?_
  field_simp
  ring

lemma alg1 (c u v : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) (hw : 1 - u ^ 2 * v ^ 2 ≠ 0) :
    (2 * (1 - u ^ 2 * v ^ 2) / (c * (u ^ 2 * v ^ 2 + 1) ^ 2)) /
      ((1 - u ^ 2 * v ^ 2) / (c * v * (u ^ 2 * v ^ 2 + 1))) = 2 * v / (u ^ 2 * v ^ 2 + 1) := by
  have hpos : u ^ 2 * v ^ 2 + 1 ≠ 0 := by positivity
  field_simp

lemma alg2 (c u v : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) :
    2 * (1 - u ^ 2 * v ^ 2) / (u ^ 2 * v ^ 2 + 1) ^ 2 =
      c * c * (2 * v / (c * (u ^ 2 * v ^ 2 + 1))) *
        ((1 - u ^ 2 * v ^ 2) / (c * v * (u ^ 2 * v ^ 2 + 1))) := by
  have hpos : u ^ 2 * v ^ 2 + 1 ≠ 0 := by positivity
  field_simp

lemma alg3 (c u v : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) :
    (-4 * u * v / (c * (u ^ 2 * v ^ 2 + 1) ^ 2)) / (2 * v / (c * (u ^ 2 * v ^ 2 + 1))) =
      -2 * u / (u ^ 2 * v ^ 2 + 1) := by
  have hpos : u ^ 2 * v ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma alg4 (c u v : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) :
    -2 * (1 - u ^ 2 * v ^ 2) / (u ^ 2 * v ^ 2 + 1) ^ 2 =
      -(c * c * (2 * v / (c * (u ^ 2 * v ^ 2 + 1))) *
        ((1 - u ^ 2 * v ^ 2) / (c * v * (u ^ 2 * v ^ 2 + 1)))) := by
  have hpos : u ^ 2 * v ^ 2 + 1 ≠ 0 := by positivity
  field_simp

lemma sqfacts {z : ℝ × ℝ} (hz : z ∈ square (1 / 4)) :
    0 < z.1 + 1 / 2 ∧ 0 < z.2 + 1 / 2 ∧ (z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 < 1 := by
  obtain ⟨h1, h2⟩ := mem_square.1 hz
  rw [abs_lt] at h1 h2
  have a1 : 0 < z.1 + 1 / 2 := by linarith
  have a2 : 0 < z.2 + 1 / 2 := by linarith
  have a3 : (z.1 + 1 / 2) * (z.2 + 1 / 2) < 9 / 16 := by nlinarith
  have a4 : 0 < (z.1 + 1 / 2) * (z.2 + 1 / 2) := by positivity
  refine ⟨a1, a2, ?_⟩
  have : (z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 = ((z.1 + 1 / 2) * (z.2 + 1 / 2)) ^ 2 := by ring
  rw [this]
  nlinarith

theorem part2 (k : ℝ) (hk : 0 < k) :
    ∃ (h : ℝ) (α β : Point → ℝ), 0 < h ∧
      SolvesOn (fun _ => k) α β (square h) ∧
      AnalyticOnNhd ℝ α (square h) ∧ AnalyticOnNhd ℝ β (square h) ∧
      NonPolynomialOn α (square h) ∧ NonPolynomialOn β (square h) := by
  obtain ⟨c, hc, hcc⟩ : ∃ c : ℝ, 0 < c ∧ c * c = k :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk, Real.mul_self_sqrt hk.le⟩
  have hc0 : c ≠ 0 := hc.ne'
  have hAa : AnalyticOnNhd ℝ (ra c) (square (1 / 4)) := by
    intro z hz
    have hpos : 0 < (z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 + 1 := by positivity
    have h1 : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) z := analyticAt_fst
    have h2 : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) z := analyticAt_snd
    unfold ra
    exact AnalyticAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hc0 hpos.ne')
  have hAb : AnalyticOnNhd ℝ (rb c) (square (1 / 4)) := by
    intro z hz
    obtain ⟨a1, a2, a3⟩ := sqfacts hz
    have hpos : 0 < (z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 + 1 := by positivity
    have h1 : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) z := analyticAt_fst
    have h2 : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) z := analyticAt_snd
    unfold rb
    exact AnalyticAt.div (by fun_prop) (by fun_prop)
      (mul_ne_zero (mul_ne_zero hc0 a2.ne') hpos.ne')
  have hdy : ∀ w : ℝ × ℝ, dy (ra c) w = 2 * (1 - (w.1 + 1 / 2) ^ 2 * (w.2 + 1 / 2) ^ 2) /
      (c * ((w.1 + 1 / 2) ^ 2 * (w.2 + 1 / 2) ^ 2 + 1) ^ 2) :=
    fun w => (dAy c hc0 (w.1 + 1 / 2) w.2).deriv
  have hdx : ∀ w : ℝ × ℝ, w.2 + 1 / 2 ≠ 0 → dx (rb c) w =
      -4 * (w.1 + 1 / 2) * (w.2 + 1 / 2) / (c * ((w.1 + 1 / 2) ^ 2 * (w.2 + 1 / 2) ^ 2 + 1) ^ 2) :=
    fun w hw => (dBx c hc0 (w.2 + 1 / 2) hw w.1).deriv
  have ho : IsOpen {u : ℝ | |u| < 1 / 4} := isOpen_lt continuous_abs continuous_const
  refine ⟨1 / 4, ra c, rb c, by norm_num, ⟨?_, ?_, ?_⟩, hAa, hAb, ?_, ?_⟩
  · exact fun z hz => (hAa z hz).contDiffAt.contDiffWithinAt
  · exact fun z hz => (hAb z hz).contDiffAt.contDiffWithinAt
  · intro z hz
    obtain ⟨a1, a2, a3⟩ := sqfacts hz
    obtain ⟨hz1, hz2⟩ := mem_square.1 hz
    have hpos : 0 < (z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 + 1 := by positivity
    have hne : 1 - (z.1 + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ra; positivity
    · unfold rb
      exact div_pos (by linarith) (by positivity)
    · have he : (fun y => dy (ra c) (z.1, y) / rb c (z.1, y)) =ᶠ[𝓝 z.2]
          fun y => 2 * (y + 1 / 2) / ((z.1 + 1 / 2) ^ 2 * (y + 1 / 2) ^ 2 + 1) := by
        filter_upwards [ho.mem_nhds hz2] with y hy
        obtain ⟨b1, b2, b3⟩ := sqfacts (z := (z.1, y)) (mem_square.2 ⟨hz1, hy⟩)
        have hne' : 1 - (z.1 + 1 / 2) ^ 2 * (y + 1 / 2) ^ 2 ≠ 0 := by
          have b3' : (z.1 + 1 / 2) ^ 2 * (y + 1 / 2) ^ 2 < 1 := b3
          linarith
        rw [hdy]
        exact alg1 c (z.1 + 1 / 2) (y + 1 / 2) hc0 (ne_of_gt b2) hne'
      show deriv (fun y => dy (ra c) (z.1, y) / rb c (z.1, y)) z.2 = _
      rw [he.deriv_eq, (dPy (z.1 + 1 / 2) z.2).deriv, ← hcc]
      exact alg2 c (z.1 + 1 / 2) (z.2 + 1 / 2) hc0 a2.ne'
    · have he : (fun x => dx (rb c) (x, z.2) / ra c (x, z.2)) =ᶠ[𝓝 z.1]
          fun x => -2 * (x + 1 / 2) / ((x + 1 / 2) ^ 2 * (z.2 + 1 / 2) ^ 2 + 1) := by
        filter_upwards [ho.mem_nhds hz1] with x hx
        rw [hdx (x, z.2) a2.ne']
        exact alg3 c (x + 1 / 2) (z.2 + 1 / 2) hc0 a2.ne'
      show deriv (fun x => dx (rb c) (x, z.2) / ra c (x, z.2)) z.1 = _
      rw [he.deriv_eq, (dQx (z.2 + 1 / 2) z.1).deriv, ← hcc]
      exact alg4 c (z.1 + 1 / 2) (z.2 + 1 / 2) hc0 a2.ne'
  · rintro ⟨Q, hQ⟩
    refine no_inverse
      (Polynomial.C c * ((Polynomial.X + Polynomial.C (1 / 2)) ^ 2 * Polynomial.C ((1 / 2) ^ 2) + 1))
      (MvPolynomial.aeval ![Polynomial.X, 0] Q) (1 / 4) (by norm_num) ?_ ?_
    · intro x hx
      have hmem : ((x, 0) : ℝ × ℝ) ∈ square (1 / 4) :=
        mem_square.2 ⟨abs_lt.2 hx, by norm_num⟩
      rw [eval_slice, ← hQ (x, 0) hmem]
      simp only [ra, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hpos : 0 < (x + 1 / 2) ^ 2 * ((0:ℝ) + 1 / 2) ^ 2 + 1 := by positivity
      field_simp
      ring
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      intro h
      have : c * (1 / 2) = 0 := by linarith
      exact hc0 (by linarith)
  · rintro ⟨Q, hQ⟩
    refine no_inverse
      ((Polynomial.X + Polynomial.C (1 / 2)) ^ 2 * Polynomial.C (1 / 4) + 1)
      ((MvPolynomial.aeval ![Polynomial.X, 0] Q * Polynomial.C (c / 2) + 1) * Polynomial.C (1 / 2))
      (1 / 4) (by norm_num) ?_ ?_
    · intro x hx
      have hmem : ((x, 0) : ℝ × ℝ) ∈ square (1 / 4) :=
        mem_square.2 ⟨abs_lt.2 hx, by norm_num⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [eval_slice, ← hQ (x, 0) hmem]
      simp only [rb]
      have hpos : 0 < (x + 1 / 2) ^ 2 * ((0:ℝ) + 1 / 2) ^ 2 + 1 := by positivity
      have hpos2 : 0 < (x + 1 / 2) ^ 2 * (1 / 4) + 1 := by positivity
      field_simp
      ring
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      norm_num

end Part2


end OMA.X_mo_405919

theorem OMA.solution : type_of% @OMA.S_mo_405919.main := by
  refine ⟨?_, ?_⟩
  · intro K a b r hr hK _ ha hb hab
    exact OMA.X_mo_405919.part1 K a b r hr hK ha hb hab
  · intro k hk
    exact OMA.X_mo_405919.part2 k hk
