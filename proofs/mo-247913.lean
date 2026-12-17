import OMAStatements.S_mo_247913

open OMA.S_mo_247913
open scoped Topology ContDiff
open Filter Function

namespace OMA.P_mo_247913

noncomputable section

/-! Basic properties of charts and smooth maps -/

lemma chart_left_self {M : Space} {x : M} (A : Chart M x) : A.i (A.c x) = x :=
  A.left.self_of_nhds

lemma chart_right_self {M : Space} {x : M} (A : Chart M x) : A.c (A.i (A.c x)) = A.c x :=
  A.right.self_of_nhds

lemma chart_plot_self {M : Space} {x : M} (A : Chart M x) : M.plot A.E A.i (A.c x) :=
  A.back.self_of_nhds

lemma chart_continuousAt_i {M : Space} {x : M} (A : Chart M x) :
    ContinuousAt A.i (A.c x) :=
  M.cont (chart_plot_self A)

lemma chart_forward_self {M : Space} {x : M} (A : Chart M x) {D : Vec} {p : D → M} {a : D}
    (hpa : p a = x) (hp : M.plot D p a) : ContDiffAt ℝ ∞ (A.c ∘ p) a :=
  A.forward.self_of_nhds D p a hpa hp

lemma smooth_id (M : Obj) : Smooth M M id := fun _ _ _ hp => hp

lemma smooth_comp {M N P : Obj} {f : M → N} {g : N → P}
    (hg : Smooth N P g) (hf : Smooth M N f) : Smooth M P (g ∘ f) :=
  fun _ _ _ hp => hg (hf hp)

lemma smooth_const {M N : Obj} (y : N) : Smooth M N (fun _ => y) :=
  fun D _ a _ => N.s.const D a y

lemma smooth_continuousAt {M N : Obj} {f : M → N} (hf : Smooth M N f) (x : M) :
    ContinuousAt f x := by
  obtain ⟨A, _⟩ := M.atlas x
  have h1 : ContinuousAt (f ∘ A.i) (A.c x) := N.s.cont (hf (chart_plot_self A))
  have h2 : ContinuousAt ((f ∘ A.i) ∘ A.c) x := h1.comp A.cont
  have heq : (f ∘ A.i) ∘ A.c =ᶠ[𝓝 x] f := A.left.mono fun y hy => by simp [hy]
  exact h2.congr heq

lemma smooth_contDiffAt_charts {M N : Obj} {f : M → N} (hf : Smooth M N f)
    {x : M} (A : Chart M.s x) (B : Chart N.s (f x)) :
    ContDiffAt ℝ ∞ (B.c ∘ f ∘ A.i) (A.c x) := by
  have hplot : N.s.plot A.E (f ∘ A.i) (A.c x) := hf (chart_plot_self A)
  have hval : (f ∘ A.i) (A.c x) = f x := by simp [chart_left_self A]
  exact chart_forward_self B hval hplot

lemma chart_transition_contDiffAt {M : Obj} {x : M} (A B : Chart M.s x) :
    ContDiffAt ℝ ∞ (B.c ∘ A.i) (A.c x) :=
  smooth_contDiffAt_charts (smooth_id M) A B

lemma chart_transition_fderiv_surjective {M : Obj} {x : M} (A B : Chart M.s x) :
    Surjective (fderiv ℝ (B.c ∘ A.i) (A.c x)) := by
  have hBA : ContDiffAt ℝ ∞ (B.c ∘ A.i) (A.c x) := chart_transition_contDiffAt A B
  have hAB : ContDiffAt ℝ ∞ (A.c ∘ B.i) (B.c x) := chart_transition_contDiffAt B A
  have hval : (A.c ∘ B.i) (B.c x) = A.c x := by simp [chart_left_self B]
  have hBA_diff : DifferentiableAt ℝ (B.c ∘ A.i) (A.c x) := hBA.differentiableAt (by simp)
  have hAB_diff : DifferentiableAt ℝ (A.c ∘ B.i) (B.c x) := hAB.differentiableAt (by simp)
  have hcomp : HasFDerivAt ((B.c ∘ A.i) ∘ (A.c ∘ B.i))
      ((fderiv ℝ (B.c ∘ A.i) (A.c x)).comp (fderiv ℝ (A.c ∘ B.i) (B.c x))) (B.c x) := by
    rw [← hval] at hBA_diff ⊢
    exact hBA_diff.hasFDerivAt.comp (B.c x) hAB_diff.hasFDerivAt
  have heq : (B.c ∘ A.i) ∘ (A.c ∘ B.i) =ᶠ[𝓝 (B.c x)] id := by
    have hBi_cont : ContinuousAt B.i (B.c x) := chart_continuousAt_i B
    have hBi_val : B.i (B.c x) = x := chart_left_self B
    have h1 : ∀ᶠ z in 𝓝 (B.c x), A.i (A.c (B.i z)) = B.i z := by
      have hA' : ∀ᶠ y in 𝓝 (B.i (B.c x)), A.i (A.c y) = y := by rw [hBi_val]; exact A.left
      exact hBi_cont.eventually hA'
    filter_upwards [h1, B.right] with z hz1 hz2
    simp only [comp_apply, id_eq, hz1, hz2]
  have hid : HasFDerivAt ((B.c ∘ A.i) ∘ (A.c ∘ B.i)) (ContinuousLinearMap.id ℝ B.E) (B.c x) :=
    (hasFDerivAt_id (B.c x)).congr_of_eventuallyEq heq
  have huniq := hcomp.unique hid
  intro v
  refine ⟨fderiv ℝ (A.c ∘ B.i) (B.c x) v, ?_⟩
  have := congr_arg (fun L => L v) huniq
  simpa using this

lemma submersion_chart_indep {M N : Obj} {f : M → N} (hf : Smooth M N f)
    {x : M} (A₀ : Chart M.s x) (B₀ : Chart N.s (f x))
    (hsurj : Surjective (fderiv ℝ (B₀.c ∘ f ∘ A₀.i) (A₀.c x)))
    (A : Chart M.s x) (B : Chart N.s (f x)) :
    Surjective (fderiv ℝ (B.c ∘ f ∘ A.i) (A.c x)) := by
  have h1 : DifferentiableAt ℝ (B.c ∘ B₀.i) (B₀.c (f x)) :=
    (chart_transition_contDiffAt B₀ B).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (B₀.c ∘ f ∘ A₀.i) (A₀.c x) :=
    (smooth_contDiffAt_charts hf A₀ B₀).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (A₀.c ∘ A.i) (A.c x) :=
    (chart_transition_contDiffAt A A₀).differentiableAt (by simp)
  have hv3 : (A₀.c ∘ A.i) (A.c x) = A₀.c x := by simp [chart_left_self A]
  have hv2 : (B₀.c ∘ f ∘ A₀.i) (A₀.c x) = B₀.c (f x) := by simp [chart_left_self A₀]
  have hcomp1 : HasFDerivAt ((B₀.c ∘ f ∘ A₀.i) ∘ (A₀.c ∘ A.i))
      ((fderiv ℝ (B₀.c ∘ f ∘ A₀.i) (A₀.c x)).comp (fderiv ℝ (A₀.c ∘ A.i) (A.c x))) (A.c x) := by
    rw [← hv3] at h2 ⊢
    exact h2.hasFDerivAt.comp (A.c x) h3.hasFDerivAt
  have hcomp2 : HasFDerivAt ((B.c ∘ B₀.i) ∘ ((B₀.c ∘ f ∘ A₀.i) ∘ (A₀.c ∘ A.i)))
      ((fderiv ℝ (B.c ∘ B₀.i) (B₀.c (f x))).comp
        ((fderiv ℝ (B₀.c ∘ f ∘ A₀.i) (A₀.c x)).comp (fderiv ℝ (A₀.c ∘ A.i) (A.c x)))) (A.c x) := by
    have hv : ((B₀.c ∘ f ∘ A₀.i) ∘ (A₀.c ∘ A.i)) (A.c x) = B₀.c (f x) := by
      simp [chart_left_self A, chart_left_self A₀]
    rw [← hv] at h1 ⊢
    exact h1.hasFDerivAt.comp (A.c x) hcomp1
  have heq : (B.c ∘ B₀.i) ∘ ((B₀.c ∘ f ∘ A₀.i) ∘ (A₀.c ∘ A.i)) =ᶠ[𝓝 (A.c x)] (B.c ∘ f ∘ A.i) := by
    have hAi_cont : ContinuousAt A.i (A.c x) := chart_continuousAt_i A
    have hAi_val : A.i (A.c x) = x := chart_left_self A
    have hfAi_cont : ContinuousAt (f ∘ A.i) (A.c x) :=
      N.s.cont (hf (chart_plot_self A))
    have hfAi_val : (f ∘ A.i) (A.c x) = f x := by simp [hAi_val]
    have hA₀ : ∀ᶠ z in 𝓝 (A.c x), A₀.i (A₀.c (A.i z)) = A.i z := by
      have hA' : ∀ᶠ y in 𝓝 (A.i (A.c x)), A₀.i (A₀.c y) = y := by rw [hAi_val]; exact A₀.left
      exact hAi_cont.eventually hA'
    have hB₀ : ∀ᶠ z in 𝓝 (A.c x), B₀.i (B₀.c (f (A.i z))) = f (A.i z) := by
      have hB' : ∀ᶠ y in 𝓝 ((f ∘ A.i) (A.c x)), B₀.i (B₀.c y) = y := by rw [hfAi_val]; exact B₀.left
      exact hfAi_cont.eventually hB'
    filter_upwards [hA₀, hB₀] with z hzA hzB
    simp only [comp_apply, hzA, hzB]
  have hfd : fderiv ℝ (B.c ∘ f ∘ A.i) (A.c x) =
      (fderiv ℝ (B.c ∘ B₀.i) (B₀.c (f x))).comp
        ((fderiv ℝ (B₀.c ∘ f ∘ A₀.i) (A₀.c x)).comp (fderiv ℝ (A₀.c ∘ A.i) (A.c x))) :=
    (hcomp2.congr_of_eventuallyEq heq.symm).fderiv
  rw [hfd]
  have hs1 := chart_transition_fderiv_surjective B₀ B
  have hs3 := chart_transition_fderiv_surjective A A₀
  exact hs1.comp (hsurj.comp hs3)

lemma submersion_comp {M N P : Obj} {f : M → N} {g : N → P}
    (hg : Submersion N P g) (hf : Submersion M N f) : Submersion M P (g ∘ f) := by
  refine ⟨smooth_comp hg.1 hf.1, fun x A C => ?_⟩
  obtain ⟨B, _⟩ := N.atlas (f x)
  have h1 : DifferentiableAt ℝ (C.c ∘ g ∘ B.i) (B.c (f x)) :=
    (smooth_contDiffAt_charts hg.1 B C).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (B.c ∘ f ∘ A.i) (A.c x) :=
    (smooth_contDiffAt_charts hf.1 A B).differentiableAt (by simp)
  have hv2 : (B.c ∘ f ∘ A.i) (A.c x) = B.c (f x) := by simp [chart_left_self A]
  have hcomp : HasFDerivAt ((C.c ∘ g ∘ B.i) ∘ (B.c ∘ f ∘ A.i))
      ((fderiv ℝ (C.c ∘ g ∘ B.i) (B.c (f x))).comp (fderiv ℝ (B.c ∘ f ∘ A.i) (A.c x))) (A.c x) := by
    rw [← hv2] at h1 ⊢
    exact h1.hasFDerivAt.comp (A.c x) h2.hasFDerivAt
  have heq : (C.c ∘ g ∘ B.i) ∘ (B.c ∘ f ∘ A.i) =ᶠ[𝓝 (A.c x)] (C.c ∘ (g ∘ f) ∘ A.i) := by
    have hfAi_cont : ContinuousAt (f ∘ A.i) (A.c x) :=
      N.s.cont (hf.1 (chart_plot_self A))
    have hfAi_val : (f ∘ A.i) (A.c x) = f x := by simp [chart_left_self A]
    have hB : ∀ᶠ z in 𝓝 (A.c x), B.i (B.c (f (A.i z))) = f (A.i z) := by
      have hB' : ∀ᶠ y in 𝓝 ((f ∘ A.i) (A.c x)), B.i (B.c y) = y := by rw [hfAi_val]; exact B.left
      exact hfAi_cont.eventually hB'
    filter_upwards [hB] with z hz
    simp only [comp_apply, hz]
  have hfd : fderiv ℝ (C.c ∘ (g ∘ f) ∘ A.i) (A.c x) =
      (fderiv ℝ (C.c ∘ g ∘ B.i) (B.c (f x))).comp (fderiv ℝ (B.c ∘ f ∘ A.i) (A.c x)) :=
    (hcomp.congr_of_eventuallyEq heq.symm).fderiv
  rw [hfd]
  exact (hg.2 (f x) B C).comp (hf.2 x A B)

/-! Standard manifolds: vector spaces and Bool -/

def vecSpace (E : Vec) : Space where
  X := E.V
  plot D p a := ContDiffAt ℝ ∞ p a
  cont h := h.continuousAt
  const _ _ _ := contDiffAt_const
  localEq hp hq := hp.congr_of_eventuallyEq hq
  chain hp hq := hp.comp _ hq

def vecChart (E : Vec) (x : E.V) : Chart (vecSpace E) x where
  E := E
  c := id
  i := id
  cont := continuousAt_id
  left := Eventually.of_forall fun _ => rfl
  right := Eventually.of_forall fun _ => rfl
  forward := Eventually.of_forall fun _ _ _ _ _ hp => hp
  back := Eventually.of_forall fun z => contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)

def vecObj (E : Vec) : Obj where
  s := vecSpace E
  dim := Module.finrank ℝ E.V
  atlas x := ⟨vecChart E x, rfl⟩

def realVec : Vec := ⟨ℝ⟩
def real2Vec : Vec := ⟨ℝ × ℝ⟩
def ptVec : Vec := ⟨Fin 0 → ℝ⟩

def realObj : Obj := vecObj realVec
def real2Obj : Obj := vecObj real2Vec
def ptObj : Obj := vecObj ptVec

def boolSpace : Space where
  X := Bool
  plot _ p a := ∀ᶠ x in 𝓝 a, p x = p a
  cont hp := continuousAt_const.congr (hp.mono fun _ h => h.symm)
  const _ _ _ := Eventually.of_forall fun _ => rfl
  localEq {D p q a} hp hq := by
    have hqa : q a = p a := hq.self_of_nhds
    filter_upwards [hp, hq] with x hpx hqx
    rw [hqx, hpx, hqa]
  chain {D E p q a} hp hq := hq.continuousAt.eventually hp

def boolChart (b : Bool) : Chart boolSpace b where
  E := ptVec
  c _ := 0
  i _ := b
  cont := continuousAt_const
  left := show ∀ᶠ y : Bool in @nhds Bool (inferInstance : TopologicalSpace Bool) b, b = y from by
    simp [nhds_discrete]
  right := Eventually.of_forall fun z => by funext i; exact Fin.elim0 i
  forward := Eventually.of_forall fun _ _ _ _ _ _ => contDiffAt_const
  back := Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

def boolObj : Obj where
  s := boolSpace
  dim := 0
  atlas b := ⟨boolChart b, by change Module.finrank ℝ (Fin 0 → ℝ) = 0; simp⟩

/-! Part 1: Universal SS -/

lemma linear_rightInverse_split {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (hL : Surjective L) :
    ∃ (R : F →L[ℝ] E) (π : E →L[ℝ] LinearMap.ker L.toLinearMap),
      (∀ y, L (R y) = y) ∧
      (∀ y, π (R y) = 0) ∧
      (∀ k : LinearMap.ker L.toLinearMap, π k = k) ∧
      (∀ x, (π x : E) + R (L x) = x) := by
  have hrange : L.range = ⊤ := LinearMap.range_eq_top.2 hL
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective hrange
  have hLR : ∀ y, L (R y) = y := fun y => congr_arg (fun T => T y) hR
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - R.comp L
  have hPmem : ∀ x, P x ∈ LinearMap.ker L.toLinearMap := fun x => by
    change L (x - R (L x)) = 0
    rw [map_sub, hLR, sub_self]
  let π : E →L[ℝ] LinearMap.ker L.toLinearMap := P.codRestrict _ hPmem
  refine ⟨R, π, hLR, ?_, ?_, ?_⟩
  · intro y
    ext
    change R y - R (L (R y)) = 0
    rw [hLR, sub_self]
  · intro k
    ext
    change (k : E) - R (L k) = k
    have hk : L k = 0 := k.2
    rw [hk, map_zero, sub_zero]
  · intro x
    change (x - R (L x)) + R (L x) = x
    abel

/-- Local smooth section of a submersion near a point. -/
lemma submersion_local_section {M N : Obj} {f : M → N} (hf : Submersion M N f)
    (x₀ : M) (B : Chart N.s (f x₀)) :
    ∃ s : B.E → M, M.s.plot B.E s (B.c (f x₀)) ∧
      ∀ᶠ z in 𝓝 (B.c (f x₀)), f (s z) = B.i z := by
  obtain ⟨A, _⟩ := M.atlas x₀
  let a₀ : A.E := A.c x₀
  let b₀ : B.E := B.c (f x₀)
  let F : A.E → B.E := B.c ∘ f ∘ A.i
  have hF_cd : ContDiffAt ℝ ∞ F a₀ := smooth_contDiffAt_charts hf.1 A B
  have hF_val : F a₀ = b₀ := by simp [F, a₀, b₀, chart_left_self A]
  let L : A.E →L[ℝ] B.E := fderiv ℝ F a₀
  have hL : Surjective L := hf.2 x₀ A B
  obtain ⟨R, π, hLR, hπR, hπk, hsplit⟩ := linear_rightInverse_split L hL
  let K := LinearMap.ker L.toLinearMap
  let Φ : A.E → K × B.E := fun x => (π x, F x)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ a₀ := π.contDiff.contDiffAt.prodMk hF_cd
  let DΦ_fwd : A.E →L[ℝ] K × B.E := π.prod L
  let DΦ_inv : K × B.E →L[ℝ] A.E :=
    (K.subtypeL.comp (ContinuousLinearMap.fst ℝ K B.E)) +
    (R.comp (ContinuousLinearMap.snd ℝ K B.E))
  let DΦ : A.E ≃L[ℝ] K × B.E := ContinuousLinearEquiv.equivOfInverse DΦ_fwd DΦ_inv
    (fun x => by simp [DΦ_fwd, DΦ_inv, hsplit])
    (fun p => by
      ext
      · simp [DΦ_fwd, DΦ_inv, hπk, hπR]
      · have hp1 : L (p.1 : A.E) = 0 := p.1.2
        simp [DΦ_fwd, DΦ_inv, hp1, hLR])
  have hΦ_fd : HasFDerivAt Φ (DΦ : A.E →L[ℝ] K × B.E) a₀ :=
    π.hasFDerivAt.prodMk (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let e := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_fd (by simp)
  have he_symm_cd : ContDiffAt ℝ ∞ e.symm (Φ a₀) := hΦ_cd.to_localInverse hΦ_fd (by simp)
  have he_symm_val : e.symm (Φ a₀) = a₀ := hΦ_cd.localInverse_apply_image hΦ_fd (by simp)
  have he_tgt : Φ a₀ ∈ e.target := hΦ_cd.image_mem_toOpenPartialHomeomorph_target hΦ_fd (by simp)
  let σ : B.E → A.E := fun z => e.symm (π a₀, z)
  have hσ_val : σ b₀ = a₀ := by
    change e.symm (π a₀, b₀) = a₀
    rw [← hF_val]
    exact he_symm_val
  have hσ_cd : ContDiffAt ℝ ∞ σ b₀ := by
    have hpair : ContDiffAt ℝ ∞ (fun z : B.E => (π a₀, z)) b₀ :=
      contDiffAt_const.prodMk contDiffAt_id
    have hpair_val : (π a₀, b₀) = Φ a₀ := by simp [Φ, hF_val]
    exact (hpair_val ▸ he_symm_cd).comp b₀ hpair
  refine ⟨A.i ∘ σ, ?_, ?_⟩
  · exact M.s.chain (hσ_val.symm ▸ chart_plot_self A) hσ_cd
  · have hσ_cont : ContinuousAt σ b₀ := hσ_cd.continuousAt
    have h1 : ∀ᶠ z in 𝓝 b₀, (π a₀, z) ∈ e.target := by
      have hpair_cont : ContinuousAt (fun z : B.E => (π a₀, z)) b₀ :=
        continuousAt_const.prodMk continuousAt_id
      have hmem : (π a₀, b₀) ∈ e.target := by simpa [Φ, hF_val] using he_tgt
      exact hpair_cont.eventually (e.open_target.mem_nhds hmem)
    have h2 : ∀ᶠ z in 𝓝 b₀, B.i (B.c (f (A.i (σ z)))) = f (A.i (σ z)) := by
      have hfAi_cont : ContinuousAt (f ∘ A.i) a₀ := N.s.cont (hf.1 (chart_plot_self A))
      have hfAσ_cont : ContinuousAt (fun z => f (A.i (σ z))) b₀ :=
        (hσ_val.symm ▸ hfAi_cont).comp hσ_cont
      have hfAσ_val : f (A.i (σ b₀)) = f x₀ := by simp [hσ_val, a₀, chart_left_self A]
      have hB' : ∀ᶠ y in 𝓝 ((fun z => f (A.i (σ z))) b₀), B.i (B.c y) = y := by
        dsimp only; rw [hfAσ_val]; exact B.left
      exact hfAσ_cont.eventually hB'
    filter_upwards [h1, h2] with z hz1 hz2
    have hright : Φ (e.symm (π a₀, z)) = (π a₀, z) := e.right_inv hz1
    have hFz : F (σ z) = z := congr_arg Prod.snd hright
    change f (A.i (σ z)) = B.i z
    rw [← hz2]
    exact congr_arg B.i hFz

/-- Pullback of a surjective submersion along any smooth map. -/
abbrev pbType {M N Z : Obj} (f : M → N) (g : Z → N) : Type :=
  { p : M × Z // f p.1 = g p.2 }

def pbSpace {M N Z : Obj} (f : M → N) (g : Z → N) : Space where
  X := pbType f g
  count := Topology.IsInducing.subtypeVal.secondCountableTopology
  plot D p a := M.s.plot D (fun t => (p t).1.1) a ∧ Z.s.plot D (fun t => (p t).1.2) a
  cont h := Topology.IsInducing.subtypeVal.continuousAt_iff.2 ((M.s.cont h.1).prodMk (Z.s.cont h.2))
  const D a p := ⟨M.s.const D a p.1.1, Z.s.const D a p.1.2⟩
  localEq hp hq :=
    ⟨M.s.localEq hp.1 (hq.mono fun t ht => by dsimp only; rw [ht]),
     Z.s.localEq hp.2 (hq.mono fun t ht => by dsimp only; rw [ht])⟩
  chain hp hq := ⟨M.s.chain hp.1 hq, Z.s.chain hp.2 hq⟩

lemma pb_chart_and_submersion {M N Z : Obj} {f : M → N} {g : Z → N}
    (hf : Submersion M N f) (hg : Smooth Z N g) (p₀ : pbType f g) :
    ∃ (C_P : Chart (pbSpace f g) p₀) (C_Z : Chart Z.s p₀.1.2),
      Module.finrank ℝ C_P.E = M.dim - N.dim + Z.dim ∧
      Surjective (fderiv ℝ (C_Z.c ∘ (fun p : pbType f g => p.1.2) ∘ C_P.i) (C_P.c p₀)) := by
  classical
  let m₀ : M := p₀.1.1
  let z₀ : Z := p₀.1.2
  have hp₀ : f m₀ = g z₀ := p₀.2
  obtain ⟨A, hAdim⟩ := M.atlas m₀
  obtain ⟨B, hBdim⟩ := N.atlas (f m₀)
  obtain ⟨C, hCdim⟩ := Z.atlas z₀
  let a₀ : A.E := A.c m₀
  let b₀ : B.E := B.c (f m₀)
  let c₀ : C.E := C.c z₀
  let F : A.E → B.E := B.c ∘ f ∘ A.i
  let G : C.E → B.E := B.c ∘ g ∘ C.i
  have hF_cd : ContDiffAt ℝ ∞ F a₀ := smooth_contDiffAt_charts hf.1 A B
  have hG_cd : ContDiffAt ℝ ∞ G c₀ := by
    have hplot : N.s.plot C.E (g ∘ C.i) c₀ := hg (chart_plot_self C)
    have hval : (g ∘ C.i) c₀ = f m₀ := by simp [c₀, chart_left_self C, hp₀]
    exact chart_forward_self B hval hplot
  have hF_val : F a₀ = b₀ := by simp [F, a₀, b₀, chart_left_self A]
  have hG_val : G c₀ = b₀ := by simp [G, c₀, b₀, chart_left_self C, hp₀]
  let L : A.E →L[ℝ] B.E := fderiv ℝ F a₀
  let MG : C.E →L[ℝ] B.E := fderiv ℝ G c₀
  have hL : Surjective L := hf.2 m₀ A B
  obtain ⟨R, π, hLR, hπR, hπk, hsplit⟩ := linear_rightInverse_split L hL
  let K := LinearMap.ker L.toLinearMap
  have hKdim : Module.finrank ℝ K = M.dim - N.dim := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have hrange : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hL
    rw [hrange, finrank_top, hAdim, hBdim] at hrn
    change Module.finrank ℝ (LinearMap.ker L.toLinearMap) = M.dim - N.dim
    omega
  let Φ : A.E × C.E → (K × C.E) × B.E := fun q => ((π q.1, q.2), F q.1 - G q.2)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (a₀, c₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun q : A.E × C.E => π q.1) (a₀, c₀) :=
      π.contDiff.contDiffAt.comp (a₀, c₀) contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun q : A.E × C.E => q.2) (a₀, c₀) := contDiffAt_snd
    have h3 : ContDiffAt ℝ ∞ (F ∘ Prod.fst) (a₀, c₀) :=
      hF_cd.comp (a₀, c₀) contDiffAt_fst
    have h4 : ContDiffAt ℝ ∞ (G ∘ Prod.snd) (a₀, c₀) :=
      hG_cd.comp (a₀, c₀) contDiffAt_snd
    exact (h1.prodMk h2).prodMk (h3.sub h4)
  have hΦ_val : Φ (a₀, c₀) = ((π a₀, c₀), 0) := by
    simp [Φ, hF_val, hG_val]
  let fstAC := ContinuousLinearMap.fst ℝ A.E C.E
  let sndAC := ContinuousLinearMap.snd ℝ A.E C.E
  let DΦ_fwd : A.E × C.E →L[ℝ] (K × C.E) × B.E :=
    ((π.comp fstAC).prod sndAC).prod ((L.comp fstAC) - (MG.comp sndAC))
  let fst1 := ContinuousLinearMap.fst ℝ (K × C.E) B.E
  let snd1 := ContinuousLinearMap.snd ℝ (K × C.E) B.E
  let fstK := (ContinuousLinearMap.fst ℝ K C.E).comp fst1
  let sndC := (ContinuousLinearMap.snd ℝ K C.E).comp fst1
  let DΦ_inv : (K × C.E) × B.E →L[ℝ] A.E × C.E :=
    ((K.subtypeL.comp fstK) + R.comp (snd1 + MG.comp sndC)).prod sndC
  let DΦ : (A.E × C.E) ≃L[ℝ] ((K × C.E) × B.E) := ContinuousLinearEquiv.equivOfInverse DΦ_fwd DΦ_inv
    (fun q => Prod.ext
      (by simp [DΦ_fwd, DΦ_inv, fstAC, sndAC, fst1, snd1, fstK, sndC, hsplit])
      (by simp [DΦ_fwd, DΦ_inv, fstAC, sndAC, fst1, snd1, fstK, sndC]))
    (fun r => Prod.ext
      (Prod.ext
        (by simp [DΦ_fwd, DΦ_inv, fstAC, sndAC, fst1, snd1, fstK, sndC, hπk, hπR])
        (by simp [DΦ_fwd, DΦ_inv, fstAC, sndAC, fst1, snd1, fstK, sndC]))
      (by
        have hk : L (r.1.1 : A.E) = 0 := r.1.1.2
        simp [DΦ_fwd, DΦ_inv, fstAC, sndAC, fst1, snd1, fstK, sndC, hk, hLR]))
  have hΦ_fd : HasFDerivAt Φ (DΦ : A.E × C.E →L[ℝ] (K × C.E) × B.E) (a₀, c₀) := by
    have h1 : HasFDerivAt (fun q : A.E × C.E => π q.1) (π.comp fstAC) (a₀, c₀) :=
      π.hasFDerivAt.comp (a₀, c₀) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : A.E × C.E => q.2) sndAC (a₀, c₀) := hasFDerivAt_snd
    have h3 : HasFDerivAt (F ∘ Prod.fst) (L.comp fstAC) (a₀, c₀) :=
      (hF_cd.differentiableAt (by simp)).hasFDerivAt.comp (a₀, c₀) hasFDerivAt_fst
    have h4 : HasFDerivAt (G ∘ Prod.snd) (MG.comp sndAC) (a₀, c₀) :=
      (hG_cd.differentiableAt (by simp)).hasFDerivAt.comp (a₀, c₀) hasFDerivAt_snd
    exact (h1.prodMk h2).prodMk (h3.sub h4)
  let e := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_fd (by simp)
  have he_src : (a₀, c₀) ∈ e.source := hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_fd (by simp)
  have he_tgt : Φ (a₀, c₀) ∈ e.target := hΦ_cd.image_mem_toOpenPartialHomeomorph_target hΦ_fd (by simp)
  have he_symm_cd : ContDiffAt ℝ ∞ e.symm (Φ (a₀, c₀)) := hΦ_cd.to_localInverse hΦ_fd (by simp)
  have he_symm_val : e.symm (Φ (a₀, c₀)) = (a₀, c₀) := hΦ_cd.localInverse_apply_image hΦ_fd (by simp)
  let EP : Vec := ⟨K × C.E⟩
  let cP : pbType f g → EP := fun p => (π (A.c p.1.1), C.c p.1.2)
  let σ : EP → A.E × C.E := fun kw => e.symm (kw, 0)
  let iP : EP → pbType f g := fun kw =>
    if h : f (A.i (σ kw).1) = g (C.i (σ kw).2) then ⟨(A.i (σ kw).1, C.i (σ kw).2), h⟩ else p₀
  have hcP_val : cP p₀ = (π a₀, c₀) := rfl
  have hσ_val : σ (cP p₀) = (a₀, c₀) := by
    change e.symm ((π a₀, c₀), 0) = (a₀, c₀)
    rw [← hΦ_val]
    exact he_symm_val
  have hσ_cd : ContDiffAt ℝ ∞ σ (cP p₀) := by
    have hpair : ContDiffAt ℝ ∞ (fun kw : EP => (kw, (0 : B.E))) (cP p₀) :=
      contDiffAt_id.prodMk contDiffAt_const
    have hpair_val : (cP p₀, (0 : B.E)) = Φ (a₀, c₀) := hΦ_val.symm
    exact (hpair_val ▸ he_symm_cd).comp (cP p₀) hpair
  have hσ_cont : ContinuousAt σ (cP p₀) := hσ_cd.continuousAt
  have hcond : ∀ᶠ kw in 𝓝 (cP p₀),
      (kw, (0 : B.E)) ∈ e.target ∧ f (A.i (σ kw).1) = g (C.i (σ kw).2) := by
    have h1 : ∀ᶠ kw in 𝓝 (cP p₀), (kw, (0 : B.E)) ∈ e.target := by
      have hpair_cont : ContinuousAt (fun kw : EP => (kw, (0 : B.E))) (cP p₀) :=
        continuousAt_id.prodMk continuousAt_const
      have hmem : (cP p₀, (0 : B.E)) ∈ e.target := by simpa [hcP_val, hΦ_val] using he_tgt
      exact hpair_cont.eventually (e.open_target.mem_nhds hmem)
    have h2 : ∀ᶠ kw in 𝓝 (cP p₀), B.i (B.c (f (A.i (σ kw).1))) = f (A.i (σ kw).1) := by
      have hfAi : ContinuousAt (f ∘ A.i) a₀ := N.s.cont (hf.1 (chart_plot_self A))
      have hcomp : ContinuousAt ((f ∘ A.i) ∘ (Prod.fst ∘ σ)) (cP p₀) :=
        (by simpa [hσ_val] using hfAi : ContinuousAt (f ∘ A.i) ((Prod.fst ∘ σ) (cP p₀))).comp
          ((continuous_fst.continuousAt (x := σ (cP p₀))).comp hσ_cont)
      have hval : ((f ∘ A.i) ∘ (Prod.fst ∘ σ)) (cP p₀) = f m₀ := by simp [hσ_val, a₀, chart_left_self A]
      have hB' : ∀ᶠ y in 𝓝 (((f ∘ A.i) ∘ (Prod.fst ∘ σ)) (cP p₀)), B.i (B.c y) = y := by rw [hval]; exact B.left
      exact hcomp.eventually hB'
    have h3 : ∀ᶠ kw in 𝓝 (cP p₀), B.i (B.c (g (C.i (σ kw).2))) = g (C.i (σ kw).2) := by
      have hgCi : ContinuousAt (g ∘ C.i) c₀ := N.s.cont (hg (chart_plot_self C))
      have hcomp : ContinuousAt ((g ∘ C.i) ∘ (Prod.snd ∘ σ)) (cP p₀) :=
        (by simpa [hσ_val] using hgCi : ContinuousAt (g ∘ C.i) ((Prod.snd ∘ σ) (cP p₀))).comp
          ((continuous_snd.continuousAt (x := σ (cP p₀))).comp hσ_cont)
      have hval : ((g ∘ C.i) ∘ (Prod.snd ∘ σ)) (cP p₀) = f m₀ := by simp [hσ_val, c₀, chart_left_self C, hp₀]
      have hB' : ∀ᶠ y in 𝓝 (((g ∘ C.i) ∘ (Prod.snd ∘ σ)) (cP p₀)), B.i (B.c y) = y := by rw [hval]; exact B.left
      exact hcomp.eventually hB'
    filter_upwards [h1, h2, h3] with kw hkw1 hkw2 hkw3
    refine ⟨hkw1, ?_⟩
    have hright : Φ (σ kw) = (kw, 0) := e.right_inv hkw1
    have hFG : F (σ kw).1 - G (σ kw).2 = 0 := congr_arg Prod.snd hright
    have hFG' : B.c (f (A.i (σ kw).1)) = B.c (g (C.i (σ kw).2)) := sub_eq_zero.1 hFG
    rw [← hkw2, ← hkw3, hFG']
  let C_P : Chart (pbSpace f g) p₀ := {
    E := EP
    c := cP
    i := iP
    cont := by
      have h1 : ContinuousAt (fun p : pbType f g => p.1.1) p₀ :=
        continuous_fst.continuousAt.comp continuous_subtype_val.continuousAt
      have h2 : ContinuousAt (fun p : pbType f g => p.1.2) p₀ :=
        continuous_snd.continuousAt.comp continuous_subtype_val.continuousAt
      exact (π.continuous.continuousAt.comp (A.cont.comp h1)).prodMk (C.cont.comp h2)
    left := by
      have h1 : ContinuousAt (fun p : pbType f g => p.1.1) p₀ :=
        continuous_fst.continuousAt.comp continuous_subtype_val.continuousAt
      have h2 : ContinuousAt (fun p : pbType f g => p.1.2) p₀ :=
        continuous_snd.continuousAt.comp continuous_subtype_val.continuousAt
      have hAC : ContinuousAt (fun p : pbType f g => (A.c p.1.1, C.c p.1.2)) p₀ :=
        (A.cont.comp h1).prodMk (C.cont.comp h2)
      have hsrc : ∀ᶠ p in 𝓝 p₀, (A.c p.1.1, C.c p.1.2) ∈ e.source :=
        hAC.eventually (e.open_source.mem_nhds he_src)
      have hAl : ∀ᶠ p in 𝓝 p₀, A.i (A.c p.1.1) = p.1.1 := h1.eventually A.left
      have hCl : ∀ᶠ p in 𝓝 p₀, C.i (C.c p.1.2) = p.1.2 := h2.eventually C.left
      filter_upwards [hsrc, hAl, hCl] with p hp_src hpA hpC
      have hPhi : Φ (A.c p.1.1, C.c p.1.2) = (cP p, 0) := by
        refine Prod.ext rfl ?_
        change B.c (f (A.i (A.c p.1.1))) - B.c (g (C.i (C.c p.1.2))) = 0
        rw [hpA, hpC, p.2, sub_self]
      have hσ_eq : σ (cP p) = (A.c p.1.1, C.c p.1.2) := by
        change e.symm (cP p, 0) = (A.c p.1.1, C.c p.1.2)
        rw [← hPhi]
        exact e.left_inv hp_src
      have hcond_p : f (A.i (σ (cP p)).1) = g (C.i (σ (cP p)).2) := by
        rw [hσ_eq, hpA, hpC]
        exact p.2
      simp only [iP, dif_pos hcond_p]
      apply Subtype.ext
      change (A.i (σ (cP p)).1, C.i (σ (cP p)).2) = p.1
      rw [hσ_eq]
      exact Prod.ext hpA hpC
    right := by
      have hAr : ∀ᶠ kw in 𝓝 (cP p₀), A.c (A.i (σ kw).1) = (σ kw).1 :=
        (continuous_fst.continuousAt.comp hσ_cont).eventually (by simpa [hσ_val] using A.right)
      have hCr : ∀ᶠ kw in 𝓝 (cP p₀), C.c (C.i (σ kw).2) = (σ kw).2 :=
        (continuous_snd.continuousAt.comp hσ_cont).eventually (by simpa [hσ_val] using C.right)
      filter_upwards [hcond, hAr, hCr] with kw ⟨hkw1, hkw2⟩ hkwA hkwC
      have hright : Φ (σ kw) = (kw, 0) := e.right_inv hkw1
      have hfst : (π (σ kw).1, (σ kw).2) = kw := congr_arg Prod.fst hright
      simp only [iP, dif_pos hkw2]
      change (π (A.c (A.i (σ kw).1)), C.c (C.i (σ kw).2)) = kw
      rw [hkwA, hkwC, hfst]
    forward := by
      have h1 : ContinuousAt (fun p : pbType f g => p.1.1) p₀ :=
        continuous_fst.continuousAt.comp continuous_subtype_val.continuousAt
      have h2 : ContinuousAt (fun p : pbType f g => p.1.2) p₀ :=
        continuous_snd.continuousAt.comp continuous_subtype_val.continuousAt
      have hAf := h1.eventually A.forward
      have hCf := h2.eventually C.forward
      filter_upwards [hAf, hCf] with p hpA hpC D q a hqa hq
      have hA_cd : ContDiffAt ℝ ∞ (A.c ∘ fun t => (q t).1.1) a :=
        hpA D (fun t => (q t).1.1) a (by simp [hqa]) hq.1
      have hC_cd : ContDiffAt ℝ ∞ (C.c ∘ fun t => (q t).1.2) a :=
        hpC D (fun t => (q t).1.2) a (by simp [hqa]) hq.2
      exact (π.contDiff.contDiffAt.comp a hA_cd).prodMk hC_cd
    back := by
      have hF_ev : ∀ᶠ x in 𝓝 a₀, ContDiffAt ℝ ∞ F x := by
        have hfAi : ContinuousAt (f ∘ A.i) a₀ := N.s.cont (hf.1 (chart_plot_self A))
        have hfAi_val : (f ∘ A.i) a₀ = f m₀ := by simp [a₀, chart_left_self A]
        have hBf' : ∀ᶠ y in 𝓝 ((f ∘ A.i) a₀), ∀ (D : Vec) (p : D → N) (a : D),
            p a = y → N.s.plot D p a → ContDiffAt ℝ ∞ (B.c ∘ p) a := by
          rw [hfAi_val]; exact B.forward
        have hBf := hfAi.eventually hBf'
        filter_upwards [A.back, hBf] with x hx_back hx_fwd
        exact hx_fwd A.E (f ∘ A.i) x rfl (hf.1 hx_back)
      have hG_ev : ∀ᶠ w in 𝓝 c₀, ContDiffAt ℝ ∞ G w := by
        have hgCi : ContinuousAt (g ∘ C.i) c₀ := N.s.cont (hg (chart_plot_self C))
        have hgCi_val : (g ∘ C.i) c₀ = f m₀ := by simp [c₀, chart_left_self C, hp₀]
        have hBf' : ∀ᶠ y in 𝓝 ((g ∘ C.i) c₀), ∀ (D : Vec) (p : D → N) (a : D),
            p a = y → N.s.plot D p a → ContDiffAt ℝ ∞ (B.c ∘ p) a := by
          rw [hgCi_val]; exact B.forward
        have hBf := hgCi.eventually hBf'
        filter_upwards [C.back, hBf] with w hw_back hw_fwd
        exact hw_fwd C.E (g ∘ C.i) w rfl (hg hw_back)
      have hΦ_ev : ∀ᶠ q in 𝓝 (a₀, c₀), ContDiffAt ℝ ∞ Φ q := by
        have h1 : ∀ᶠ q in 𝓝 (a₀, c₀), ContDiffAt ℝ ∞ F q.1 :=
          (continuous_fst.continuousAt (x := (a₀, c₀))).eventually hF_ev
        have h2 : ∀ᶠ q in 𝓝 (a₀, c₀), ContDiffAt ℝ ∞ G q.2 :=
          (continuous_snd.continuousAt (x := (a₀, c₀))).eventually hG_ev
        filter_upwards [h1, h2] with q hqF hqG
        have ha : ContDiffAt ℝ ∞ (fun r : A.E × C.E => π r.1) q :=
          π.contDiff.contDiffAt.comp q contDiffAt_fst
        have hb : ContDiffAt ℝ ∞ (fun r : A.E × C.E => r.2) q := contDiffAt_snd
        have hc : ContDiffAt ℝ ∞ (fun r : A.E × C.E => F r.1) q := hqF.comp q contDiffAt_fst
        have hd : ContDiffAt ℝ ∞ (fun r : A.E × C.E => G r.2) q := hqG.comp q contDiffAt_snd
        exact (ha.prodMk hb).prodMk (hc.sub hd)
      have hT_unit : ∀ᶠ q in 𝓝 (a₀, c₀),
          IsUnit ((DΦ.symm : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E)).comp (fderiv ℝ Φ q)) := by
        have hfd_cont : ContinuousAt (fderiv ℝ Φ) (a₀, c₀) :=
          (hΦ_cd.fderiv_right (m := (0 : WithTop ℕ∞)) (by simp)).continuousAt
        have hT_cont : ContinuousAt
            (fun q => (DΦ.symm : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E)).comp (fderiv ℝ Φ q))
            (a₀, c₀) :=
          ((ContinuousLinearMap.compL ℝ (A.E × C.E) ((K × C.E) × B.E) (A.E × C.E))
            (DΦ.symm : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E))).continuous.continuousAt.comp hfd_cont
        have hT0 : (DΦ.symm : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E)).comp (fderiv ℝ Φ (a₀, c₀)) = 1 := by
          rw [hΦ_fd.fderiv]
          apply ContinuousLinearMap.ext
          intro q
          simp
        exact hT_cont.eventually (Units.isOpen.mem_nhds (by dsimp only; rw [hT0]; exact isUnit_one))
      have hσ_ev : ∀ᶠ kw in 𝓝 (cP p₀), ContDiffAt ℝ ∞ σ kw := by
        have h1 : ∀ᶠ kw in 𝓝 (cP p₀), ContDiffAt ℝ ∞ Φ (σ kw) :=
          hσ_cont.eventually (by simpa [hσ_val] using hΦ_ev)
        have h2 : ∀ᶠ kw in 𝓝 (cP p₀),
            IsUnit ((DΦ.symm : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E)).comp (fderiv ℝ Φ (σ kw))) :=
          hσ_cont.eventually (by simpa [hσ_val] using hT_unit)
        filter_upwards [hcond, h1, h2] with kw ⟨hkw_tgt, _⟩ hkw_cd hkw_unit
        obtain ⟨u, hu⟩ := hkw_unit
        let f' : (A.E × C.E) →L[ℝ] ((K × C.E) × B.E) := fderiv ℝ Φ (σ kw)
        let f'inv : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E) :=
          (u.inv : (A.E × C.E) →L[ℝ] (A.E × C.E)).comp (DΦ.symm : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E))
        have hleft : ∀ x, f'inv (f' x) = x := fun x => by
          have hmul : (u.inv : (A.E × C.E) →L[ℝ] (A.E × C.E)) *
              ((DΦ.symm : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E)).comp f') = 1 := by
            rw [← hu]
            exact u.inv_val
          exact congr_arg (fun T => T x) hmul
        have hright : ∀ y, f' (f'inv y) = y := fun y => by
          have hmul : ((DΦ.symm : ((K × C.E) × B.E) →L[ℝ] (A.E × C.E)).comp f') *
              (u.inv : (A.E × C.E) →L[ℝ] (A.E × C.E)) = 1 := by
            rw [← hu]
            exact u.val_inv
          have hmul_app : DΦ.symm (f' ((u.inv : (A.E × C.E) →L[ℝ] (A.E × C.E)) (DΦ.symm y))) = DΦ.symm y :=
            congr_arg (fun T => T (DΦ.symm y)) hmul
          exact DΦ.symm.injective hmul_app
        let e' : (A.E × C.E) ≃L[ℝ] ((K × C.E) × B.E) :=
          ContinuousLinearEquiv.equivOfInverse f' f'inv hleft hright
        have he_fd : HasFDerivAt e (e' : (A.E × C.E) →L[ℝ] ((K × C.E) × B.E)) (e.symm (kw, 0)) :=
          (hkw_cd.differentiableAt (by simp)).hasFDerivAt
        have he_symm_kw : ContDiffAt ℝ ∞ e.symm (kw, 0) :=
          e.contDiffAt_symm hkw_tgt he_fd hkw_cd
        exact he_symm_kw.comp kw (contDiffAt_id.prodMk contDiffAt_const)
      have hAb : ∀ᶠ kw in 𝓝 (cP p₀), M.s.plot A.E A.i (σ kw).1 :=
        (continuous_fst.continuousAt.comp hσ_cont).eventually (by simpa [hσ_val] using A.back)
      have hCb : ∀ᶠ kw in 𝓝 (cP p₀), Z.s.plot C.E C.i (σ kw).2 :=
        (continuous_snd.continuousAt.comp hσ_cont).eventually (by simpa [hσ_val] using C.back)
      have hcond_nhds : ∀ᶠ kw in 𝓝 (cP p₀), ∀ᶠ kw' in 𝓝 kw,
          (kw', (0 : B.E)) ∈ e.target ∧ f (A.i (σ kw').1) = g (C.i (σ kw').2) :=
        eventually_eventually_nhds.2 hcond
      filter_upwards [hσ_ev, hAb, hCb, hcond_nhds] with kw hkw_cd hkwA hkwC hkw_cond
      refine ⟨?_, ?_⟩
      · have hplot1 : M.s.plot EP (fun kw' => A.i (σ kw').1) kw :=
          M.s.chain hkwA (contDiffAt_fst.comp kw hkw_cd)
        exact M.s.localEq hplot1 (hkw_cond.mono fun kw' h => by simp [iP, dif_pos h.2])
      · have hplot2 : Z.s.plot EP (fun kw' => C.i (σ kw').2) kw :=
          Z.s.chain hkwC (contDiffAt_snd.comp kw hkw_cd)
        exact Z.s.localEq hplot2 (hkw_cond.mono fun kw' h => by simp [iP, dif_pos h.2])
  }
  refine ⟨C_P, C, ?_, ?_⟩
  · change Module.finrank ℝ (K × C.E) = M.dim - N.dim + Z.dim
    rw [Module.finrank_prod, hKdim, hCdim]
  · have hCr : ∀ᶠ kw in 𝓝 (cP p₀), C.c (C.i (σ kw).2) = (σ kw).2 :=
      (continuous_snd.continuousAt.comp hσ_cont).eventually (by simpa [hσ_val] using C.right)
    have heq : (C.c ∘ (fun p : pbType f g => p.1.2) ∘ C_P.i) =ᶠ[𝓝 (cP p₀)] Prod.snd := by
      filter_upwards [hcond, hCr] with kw ⟨hkw1, hkw2⟩ hkwC
      have hright : Φ (σ kw) = (kw, 0) := e.right_inv hkw1
      have hsnd : (σ kw).2 = kw.2 := congr_arg (fun r => r.1.2) hright
      change C.c (iP kw).1.2 = kw.2
      simp only [iP, dif_pos hkw2]
      rw [hkwC, hsnd]
    have hfd : fderiv ℝ (C.c ∘ (fun p : pbType f g => p.1.2) ∘ C_P.i) (C_P.c p₀) =
        ContinuousLinearMap.snd ℝ K C.E :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := K) (F := C.E) (p := cP p₀)).congr_of_eventuallyEq heq).fderiv
    rw [hfd]
    exact fun w => ⟨(0, w), rfl⟩

def pbObj {M N Z : Obj} {f : M → N} {g : Z → N}
    (hf : Submersion M N f) (hg : Smooth Z N g) : Obj where
  s := pbSpace f g
  dim := M.dim - N.dim + Z.dim
  atlas p₀ := by
    obtain ⟨C_P, _, hdim, _⟩ := pb_chart_and_submersion hf hg p₀
    exact ⟨C_P, hdim⟩

lemma pbObj_is_PB {M N Z : Obj} {f : M → N} {g : Z → N}
    (hf : Submersion M N f) (hg : Smooth Z N g) :
    PB M N Z (pbObj hf hg) f g (fun p => p.1.1) (fun p => p.1.2) := by
  refine ⟨hf.1, hg, fun _ _ _ hp => hp.1, fun _ _ _ hp => hp.2, funext fun p => p.2, ?_⟩
  intro W a b ha hb hab
  refine ⟨fun w => ⟨(a w, b w), congr_fun hab w⟩,
    ⟨fun _ _ _ hp => ⟨ha hp, hb hp⟩, rfl, rfl⟩, ?_⟩
  intro l ⟨_, hul, hvl⟩
  funext w
  apply Subtype.ext
  exact Prod.ext (congr_fun hul w) (congr_fun hvl w)

lemma pbObj_SS {M N Z : Obj} {f : M → N} {g : Z → N}
    (hf : SS M N f) (hg : Smooth Z N g) :
    SS (pbObj hf.2 hg) Z (fun p => p.1.2) := by
  refine ⟨?_, fun _ _ _ hp => hp.2, ?_⟩
  · intro z
    obtain ⟨m, hm⟩ := hf.1 (g z)
    exact ⟨⟨(m, z), hm⟩, rfl⟩
  · intro p₀ A_P B_Z
    obtain ⟨C_P, C_Z, _, hsurj⟩ := pb_chart_and_submersion hf.2 hg p₀
    exact submersion_chart_indep (M := pbObj hf.2 hg) (N := Z) (f := fun p => p.1.2)
      (fun _ _ _ hp => hp.2) C_P C_Z hsurj A_P B_Z

lemma pb_transfer_SS {M N Z P₁ P₂ : Obj} {f : M → N} {g : Z → N}
    {u₁ : P₁ → M} {v₁ : P₁ → Z} {u₂ : P₂ → M} {v₂ : P₂ → Z}
    (h1 : PB M N Z P₁ f g u₁ v₁) (h2 : PB M N Z P₂ f g u₂ v₂)
    (hSS1 : SS P₁ Z v₁) : SS P₂ Z v₂ := by
  obtain ⟨α, ⟨hα_sm, huα, hvα⟩, _⟩ := h2.2.2.2.2.2 P₁ u₁ v₁ h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
  obtain ⟨β, ⟨hβ_sm, huβ, hvβ⟩, _⟩ := h1.2.2.2.2.2 P₂ u₂ v₂ h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1
  have hβα : β ∘ α = id :=
    (h1.2.2.2.2.2 P₁ u₁ v₁ h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1).unique
      ⟨smooth_comp hβ_sm hα_sm, by rw [← Function.comp_assoc, huβ, huα],
        by rw [← Function.comp_assoc, hvβ, hvα]⟩
      ⟨smooth_id P₁, rfl, rfl⟩
  have hαβ : α ∘ β = id :=
    (h2.2.2.2.2.2 P₂ u₂ v₂ h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1).unique
      ⟨smooth_comp hα_sm hβ_sm, by rw [← Function.comp_assoc, huα, huβ],
        by rw [← Function.comp_assoc, hvα, hvβ]⟩
      ⟨smooth_id P₂, rfl, rfl⟩
  have hβ_subm : Submersion P₂ P₁ β := by
    refine ⟨hβ_sm, fun x A B => ?_⟩
    have h1d : DifferentiableAt ℝ (B.c ∘ β ∘ A.i) (A.c x) :=
      (smooth_contDiffAt_charts hβ_sm A B).differentiableAt (by simp)
    have hαβx : α (β x) = x := congr_fun hαβ x
    have h2d : DifferentiableAt ℝ (A.c ∘ α ∘ B.i) (B.c (β x)) := by
      have hplot : P₂.s.plot B.E (α ∘ B.i) (B.c (β x)) := hα_sm (chart_plot_self B)
      have hval : (α ∘ B.i) (B.c (β x)) = x := by simp [chart_left_self B, hαβx]
      exact (chart_forward_self A hval hplot).differentiableAt (by simp)
    have hv2 : (A.c ∘ α ∘ B.i) (B.c (β x)) = A.c x := by simp [chart_left_self B, hαβx]
    have hcomp : HasFDerivAt ((B.c ∘ β ∘ A.i) ∘ (A.c ∘ α ∘ B.i))
        ((fderiv ℝ (B.c ∘ β ∘ A.i) (A.c x)).comp (fderiv ℝ (A.c ∘ α ∘ B.i) (B.c (β x))))
        (B.c (β x)) := by
      rw [← hv2] at h1d ⊢
      exact h1d.hasFDerivAt.comp (B.c (β x)) h2d.hasFDerivAt
    have heq : (B.c ∘ β ∘ A.i) ∘ (A.c ∘ α ∘ B.i) =ᶠ[𝓝 (B.c (β x))] id := by
      have hαBi_cont : ContinuousAt (α ∘ B.i) (B.c (β x)) :=
        P₂.s.cont (hα_sm (chart_plot_self B))
      have hαBi_val : (α ∘ B.i) (B.c (β x)) = x := by simp [chart_left_self B, hαβx]
      have hA : ∀ᶠ z in 𝓝 (B.c (β x)), A.i (A.c (α (B.i z))) = α (B.i z) := by
        have hA' : ∀ᶠ y in 𝓝 ((α ∘ B.i) (B.c (β x))), A.i (A.c y) = y := by
          rw [hαBi_val]
          exact A.left
        exact hαBi_cont.eventually hA'
      filter_upwards [hA, B.right] with z hzA hzB
      have hβαz : β (α (B.i z)) = B.i z := congr_fun hβα (B.i z)
      simp only [comp_apply, id_eq, hzA, hβαz, hzB]
    have hid := (hasFDerivAt_id (𝕜 := ℝ) (B.c (β x))).congr_of_eventuallyEq heq
    have huniq := hcomp.unique hid
    intro w
    refine ⟨fderiv ℝ (A.c ∘ α ∘ B.i) (B.c (β x)) w, ?_⟩
    simpa using congr_arg (fun T => T w) huniq
  refine ⟨?_, ?_⟩
  · intro z
    obtain ⟨p₁, hp₁⟩ := hSS1.1 z
    refine ⟨α p₁, ?_⟩
    have : v₂ (α p₁) = v₁ p₁ := congr_fun hvα p₁
    rw [this, hp₁]
  · rw [← hvβ]
    exact submersion_comp hSS1.2 hβ_subm

lemma SS_regular {M N : Obj} {f : M → N} (hf : SS M N f) : Regular M N f := by
  let R := pbObj hf.2 hf.2.1
  let a : pbType f f → M := fun p => p.1.1
  let b : pbType f f → M := fun p => p.1.2
  have hPB := pbObj_is_PB hf.2 hf.2.1
  refine ⟨hf.2.1, R, a, b, hPB.2.2.1, hPB.2.2.2.1, hPB.2.2.2.2.1, ?_⟩
  intro W h hh hab
  have hconst : ∀ x y : M, f x = f y → h x = h y := fun x y hxy =>
    congr_fun hab (⟨(x, y), hxy⟩ : pbType f f)
  let k : N → W := fun y => h (Classical.choose (hf.1 y))
  have hkf : k ∘ f = h := by
    funext x
    exact hconst _ x (Classical.choose_spec (hf.1 (f x)))
  have hk_sm : Smooth N W k := by
    intro D p t hp
    let y : N := p t
    obtain ⟨x₀, hx₀⟩ := hf.1 y
    obtain ⟨B, _⟩ := N.atlas (f x₀)
    obtain ⟨s, hs_plot, hs_sec⟩ := submersion_local_section hf.2 x₀ B
    have hBp : ContDiffAt ℝ ∞ (B.c ∘ p) t := chart_forward_self B hx₀.symm hp
    have hval : (B.c ∘ p) t = B.c (f x₀) := by simp [y, hx₀]
    have hsBp : M.s.plot D (s ∘ B.c ∘ p) t := M.s.chain (hval.symm ▸ hs_plot) hBp
    have hhsBp : W.s.plot D (h ∘ s ∘ B.c ∘ p) t := hh hsBp
    have heq : k ∘ p =ᶠ[𝓝 t] h ∘ s ∘ B.c ∘ p := by
      have hp_cont : ContinuousAt p t := N.s.cont hp
      have hBp_cont : ContinuousAt (B.c ∘ p) t := hBp.continuousAt
      have h1 : ∀ᶠ u in 𝓝 t, f (s (B.c (p u))) = B.i (B.c (p u)) :=
        hBp_cont.eventually (by rwa [hval])
      have h2 : ∀ᶠ u in 𝓝 t, B.i (B.c (p u)) = p u :=
        hp_cont.eventually (by simpa [y, hx₀] using B.left)
      filter_upwards [h1, h2] with u hu1 hu2
      have hfu : f (s (B.c (p u))) = p u := hu1.trans hu2
      have hku : k (f (s (B.c (p u)))) = h (s (B.c (p u))) := congr_fun hkf _
      simpa [comp_apply, hfu] using hku
    exact W.s.localEq hhsBp heq
  refine ⟨k, ⟨hk_sm, hkf⟩, ?_⟩
  intro k' ⟨_, hk'f⟩
  funext y
  obtain ⟨x, rfl⟩ := hf.1 y
  have h1 := congr_fun hk'f x
  have h2 := congr_fun hkf x
  exact h1.trans h2.symm

theorem universal_SS : Universal SS := by
  intro M N f hf
  refine ⟨SS_regular hf, fun Z g hg => ?_⟩
  refine ⟨⟨pbObj hf.2 hg, fun (p : pbType f g) => p.1.1, fun (p : pbType f g) => p.1.2, pbObj_is_PB hf.2 hg⟩, ?_⟩
  intro P u v hPB
  exact pb_transfer_SS (pbObj_is_PB hf.2 hg) hPB (pbObj_SS hf hg)

/-! Part 2: Every universal class K is contained in SS -/

lemma universal_surjective {K : (M N : Obj) → (M → N) → Prop} (hK : Universal K)
    {M N : Obj} {f : M → N} (hf : K M N f) : Surjective f := by
  intro y₀
  by_contra hnot
  have hnot' : ∀ x : M, f x ≠ y₀ := fun x hx => hnot ⟨x, hx⟩
  let g : ptObj → N := fun _ => y₀
  have hg : Smooth ptObj N g := smooth_const y₀
  obtain ⟨⟨P, u, v, hPB⟩, hKP⟩ := (hK M N f hf).2 ptObj g hg
  have hP_empty : IsEmpty P := ⟨fun p => hnot' (u p) (congr_fun hPB.2.2.2.2.1 p)⟩
  have hreg : Regular P ptObj v := (hK P ptObj v (hKP P u v hPB)).1
  obtain ⟨_, R, a, b, _, _, _, hcoeq⟩ := hreg
  let h : P → boolObj := fun p => isEmptyElim p
  have hh : Smooth P boolObj h := fun D p t _ => isEmptyElim (p t)
  have hab : h ∘ a = h ∘ b := funext fun r => isEmptyElim (a r)
  obtain ⟨_, _, huniq⟩ := hcoeq boolObj h hh hab
  have htrue : (fun _ : ptObj => (true : Bool)) = (fun _ : ptObj => (false : Bool)) := by
    have ht := huniq (fun _ => true) ⟨smooth_const (M := ptObj) (N := boolObj) true, funext fun p => isEmptyElim p⟩
    have hf' := huniq (fun _ => false) ⟨smooth_const (M := ptObj) (N := boolObj) false, funext fun p => isEmptyElim p⟩
    exact ht.trans hf'.symm
  exact absurd (congr_fun htrue (0 : Fin 0 → ℝ)) (by decide)

lemma exists_dual_annihilating {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (hL : ¬ Surjective L) :
    ∃ (w : F) (φ : F →L[ℝ] ℝ), (∀ x, φ (L x) = 0) ∧ φ w = 1 := by
  have hnot : ∃ w : F, ∀ x : E, L x ≠ w := by
    by_contra h
    push_neg at h
    exact hL h
  obtain ⟨w, hw⟩ := hnot
  let S : Submodule ℝ F := LinearMap.range L.toLinearMap
  have hwS : w ∉ S := fun ⟨x, hx⟩ => hw x hx
  let q : F →ₗ[ℝ] F ⧸ S := S.mkQ
  have hqw : q w ≠ 0 := by
    intro h0
    exact hwS ((Submodule.Quotient.mk_eq_zero S).1 h0)
  let spanW : Submodule ℝ (F ⧸ S) := Submodule.span ℝ {q w}
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl spanW
  let proj : (F ⧸ S) →ₗ[ℝ] spanW := Submodule.linearProjOfIsCompl spanW T hT
  let coord : spanW ≃ₗ[ℝ] ℝ := (LinearEquiv.toSpanNonzeroSingleton ℝ (F ⧸ S) (q w) hqw).symm
  let ψ : F →ₗ[ℝ] ℝ := (coord.toLinearMap.comp proj).comp q
  let φ : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ψ
  refine ⟨w, φ, ?_, ?_⟩
  · intro x
    change coord (proj (q (L x))) = 0
    have hmem : L x ∈ S := ⟨x, rfl⟩
    have hq0 : q (L x) = 0 := (Submodule.Quotient.mk_eq_zero S).2 hmem
    simp [hq0]
  · change coord (proj (q w)) = 1
    have hmem : q w ∈ spanW := Submodule.subset_span (Set.mem_singleton (q w))
    have hproj : proj (q w) = ⟨q w, hmem⟩ := Submodule.linearProjOfIsCompl_apply_left hT ⟨q w, hmem⟩
    rw [hproj]
    rw [LinearEquiv.symm_apply_eq]
    ext
    exact (one_smul ℝ (q w)).symm

lemma contDiffAt_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x := by
  have h1 : ContDiffAt ℝ ∞ (fun r => fderiv ℝ f r (1 : ℝ)) x :=
    (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact h1

lemma second_deriv_zero_of_comp_crit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {q : ℝ → E} {a₀ : E}
    (hG : ContDiffAt ℝ ∞ G a₀) (hq : ContDiffAt ℝ ∞ q 0)
    (hq0 : q 0 = a₀) (hDG : fderiv ℝ G a₀ = 0) (hq' : deriv q 0 = 0) :
    HasDerivAt (deriv (G ∘ q)) 0 0 := by
  have hG_ev : ∀ᶠ x in 𝓝 a₀, ContDiffAt ℝ 1 G x :=
    (hG.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hq_ev : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 q r :=
    (hq.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hq_cont : ContinuousAt q 0 := hq.continuousAt
  have hG_q_ev : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 G (q r) :=
    hq_cont.eventually (by rwa [hq0])
  have hderiv_eq : deriv (G ∘ q) =ᶠ[𝓝 (0 : ℝ)] fun r => (fderiv ℝ G (q r)) (deriv q r) := by
    filter_upwards [hG_q_ev, hq_ev] with r hGr hqr
    have h1 : HasFDerivAt G (fderiv ℝ G (q r)) (q r) :=
      (hGr.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt q (deriv q r) r := (hqr.differentiableAt (by simp)).hasDerivAt
    exact (h1.comp_hasDerivAt r h2).deriv
  have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ G) a₀ := hG.fderiv_right (by simp)
  have hfd_q_diff : DifferentiableAt ℝ (fun r => fderiv ℝ G (q r)) 0 :=
    ((hq0.symm ▸ hfd_cd).comp 0 hq).differentiableAt (by simp)
  have hdq_cd : ContDiffAt ℝ ∞ (deriv q) 0 := contDiffAt_deriv hq
  have hdq_diff : DifferentiableAt ℝ (deriv q) 0 := hdq_cd.differentiableAt (by simp)
  have hpair := hfd_q_diff.hasDerivAt.clm_apply hdq_diff.hasDerivAt
  have hzero : (deriv (fun r => fderiv ℝ G (q r)) 0) (deriv q 0) +
      (fderiv ℝ G (q 0)) (deriv (deriv q) 0) = 0 := by
    rw [hq0, hDG, hq']
    simp
  rw [hzero] at hpair
  exact hpair.congr_of_eventuallyEq hderiv_eq

lemma second_deriv_two_of_prod {ψ s t : ℝ → ℝ}
    (hψ : ContDiffAt ℝ ∞ ψ 0) (hs : ContDiffAt ℝ ∞ s 0) (ht : ContDiffAt ℝ ∞ t 0)
    (hψ0 : ψ 0 = 0) (hψ' : deriv ψ 0 = 1)
    (hs0 : s 0 = 0) (hs' : deriv s 0 = 1)
    (ht0 : t 0 = 0) (ht' : deriv t 0 = 1) :
    HasDerivAt (deriv (fun r => ψ (s r * t r))) 2 0 := by
  let st : ℝ → ℝ := fun r => s r * t r
  have hst_cd : ContDiffAt ℝ ∞ st 0 := hs.mul ht
  have hst0 : st 0 = 0 := by simp [st, hs0, ht0]
  have hs_ev : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 s r :=
    (hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have ht_ev : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 t r :=
    (ht.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hst_ev : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 st r :=
    (hst_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hψ_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 ψ x :=
    (hψ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hψ_st_ev : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 ψ (st r) :=
    hst_cd.continuousAt.eventually (by rwa [hst0])
  have hst_deriv_eq : deriv st =ᶠ[𝓝 (0 : ℝ)] fun r => deriv s r * t r + s r * deriv t r := by
    filter_upwards [hs_ev, ht_ev] with r hsr htr
    exact ((hsr.differentiableAt (by simp)).hasDerivAt.mul
      (htr.differentiableAt (by simp)).hasDerivAt).deriv
  have hst'0 : deriv st 0 = 0 := by
    rw [hst_deriv_eq.self_of_nhds]
    dsimp only
    rw [hs0, ht0]
    ring
  have hds_diff : DifferentiableAt ℝ (deriv s) 0 := (contDiffAt_deriv hs).differentiableAt (by simp)
  have hdt_diff : DifferentiableAt ℝ (deriv t) 0 := (contDiffAt_deriv ht).differentiableAt (by simp)
  have hst'' : HasDerivAt (deriv st) 2 0 := by
    have h1 := hds_diff.hasDerivAt.mul (ht.differentiableAt (by simp)).hasDerivAt
    have h2 := (hs.differentiableAt (by simp)).hasDerivAt.mul hdt_diff.hasDerivAt
    have hsum := h1.add h2
    have hval : deriv (deriv s) 0 * t 0 + deriv s 0 * deriv t 0 +
        (deriv s 0 * deriv t 0 + s 0 * deriv (deriv t) 0) = 2 := by
      rw [hs0, ht0, hs', ht']
      ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq hst_deriv_eq
  have hcomp_deriv_eq : deriv (fun r => ψ (st r)) =ᶠ[𝓝 (0 : ℝ)]
      fun r => deriv ψ (st r) * deriv st r := by
    filter_upwards [hψ_st_ev, hst_ev] with r hψr hstr
    exact ((hψr.differentiableAt (by simp)).hasDerivAt.comp r
      (hstr.differentiableAt (by simp)).hasDerivAt).deriv
  have hdψ_cd : ContDiffAt ℝ ∞ (deriv ψ) 0 := contDiffAt_deriv hψ
  have hdψ_diff : DifferentiableAt ℝ (fun r => deriv ψ (st r)) 0 :=
    ((hst0.symm ▸ hdψ_cd).comp 0 hst_cd).differentiableAt (by simp)
  have hprod := hdψ_diff.hasDerivAt.mul hst''
  have hval2 : deriv (fun r => deriv ψ (st r)) 0 * deriv st 0 + deriv ψ (st 0) * 2 = 2 := by
    rw [hst'0, hst0, hψ']
    ring
  rw [hval2] at hprod
  exact hprod.congr_of_eventuallyEq hcomp_deriv_eq

lemma universal_submersion {K : (M N : Obj) → (M → N) → Prop} (hK : Universal K)
    {M N : Obj} {f : M → N} (hf : K M N f) : Submersion M N f := by
  have hf_sm : Smooth M N f := (hK M N f hf).1.1
  refine ⟨hf_sm, fun x₀ A B => ?_⟩
  by_contra hnot
  let a₀ : A.E := A.c x₀
  let b₀ : B.E := B.c (f x₀)
  let F : A.E → B.E := B.c ∘ f ∘ A.i
  obtain ⟨w, φ, hφL, hφw⟩ := exists_dual_annihilating (fderiv ℝ F a₀) hnot
  have hball : ∃ δ : ℝ, 0 < δ ∧
      ∀ z : B.E, ‖z - b₀‖ < δ → N.s.plot B.E B.i z ∧ B.c (B.i z) = z := by
    have hboth : ∀ᶠ z in 𝓝 b₀, N.s.plot B.E B.i z ∧ B.c (B.i z) = z := B.back.and B.right
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hboth
    exact ⟨δ, hδ, fun z hz => hsub (by simpa [dist_eq_norm] using hz)⟩
  obtain ⟨δ, hδ, hball_prop⟩ := hball
  have hw_ne : w ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hφw
    exact zero_ne_one hφw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  let ε : ℝ := δ / (2 * Real.pi * ‖w‖)
  have hε_pos : 0 < ε := by positivity
  let ψ : ℝ → ℝ := fun r => ε * Real.arctan (r / ε)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const ε))
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ' : deriv ψ 0 = 1 := by
    have h1 : HasDerivAt (fun r : ℝ => r / ε) (1 / ε) 0 := (hasDerivAt_id 0).div_const ε
    have h2 : HasDerivAt (fun r : ℝ => Real.arctan (r / ε)) ((1 / (1 + (0 / ε) ^ 2)) * (1 / ε)) 0 :=
      (Real.hasDerivAt_arctan (0 / ε)).comp (0 : ℝ) h1 |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have h3 : HasDerivAt ψ (ε * ((1 / (1 + (0 / ε) ^ 2)) * (1 / ε))) 0 := h2.const_mul ε
    have hval : ε * ((1 / (1 + (0 / ε) ^ 2)) * (1 / ε)) = 1 := by
      have hε0 : ε ≠ 0 := ne_of_gt hε_pos
      field_simp [hε0]
      ring
    rw [hval] at h3
    exact h3.deriv
  have hψ_bound : ∀ r : ℝ, ‖ψ r • w‖ < δ := by
    intro r
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
    have harc : |Real.arctan (r / ε)| < Real.pi / 2 := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hlt : ε * |Real.arctan (r / ε)| * ‖w‖ < ε * (Real.pi / 2) * ‖w‖ := by
      gcongr
    have heq : ε * (Real.pi / 2) * ‖w‖ = δ / 4 := by
      dsimp [ε]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hwn : ‖w‖ ≠ 0 := ne_of_gt hw_pos
      field_simp [hpi, hwn]
      ring
    linarith
  let g : ℝ × ℝ → N := fun p => B.i (b₀ + ψ (p.1 * p.2) • w)
  have hg_sm : Smooth real2Obj N g := by
    intro D p t hp
    let p' : D → ℝ × ℝ := p
    have hp' : ContDiffAt ℝ ∞ p' t := hp
    have hmap_cd : ContDiffAt ℝ ∞ (fun u : D => b₀ + ψ ((p' u).1 * (p' u).2) • w) t := by
      have hp1 : ContDiffAt ℝ ∞ (fun u : D => (p' u).1) t := contDiffAt_fst.comp t hp'
      have hp2 : ContDiffAt ℝ ∞ (fun u : D => (p' u).2) t := contDiffAt_snd.comp t hp'
      exact contDiffAt_const.add ((hψ_cd.contDiffAt.comp t (hp1.mul hp2)).smul contDiffAt_const)
    have hplot : N.s.plot B.E B.i (b₀ + ψ ((p' t).1 * (p' t).2) • w) :=
      (hball_prop _ (by simpa using hψ_bound ((p' t).1 * (p' t).2))).1
    exact N.s.chain (D := B.E) (E := D) (p := B.i)
      (q := fun u : D => b₀ + ψ ((p' u).1 * (p' u).2) • w) hplot hmap_cd
  obtain ⟨⟨P, u, v, hPB⟩, _⟩ := (hK M N f hf).2 real2Obj g hg_sm
  let v' : P → ℝ × ℝ := v
  let a₁ : ℝ → M := fun _ => x₀
  let b₁ : ℝ → ℝ × ℝ := fun r => (r, 0)
  let a₂ : ℝ → M := fun _ => x₀
  let b₂ : ℝ → ℝ × ℝ := fun r => (0, r)
  have hfab₁ : f ∘ a₁ = g ∘ b₁ := funext fun r => by
    simp [a₁, b₁, g, hψ0, b₀, chart_left_self B]
  have hfab₂ : f ∘ a₂ = g ∘ b₂ := funext fun r => by
    simp [a₂, b₂, g, hψ0, b₀, chart_left_self B]
  have hb₁_sm : Smooth realObj real2Obj b₁ := by
    intro D p t hp
    let p' : D → ℝ := p
    have hp' : ContDiffAt ℝ ∞ p' t := hp
    exact hp'.prodMk contDiffAt_const
  have hb₂_sm : Smooth realObj real2Obj b₂ := by
    intro D p t hp
    let p' : D → ℝ := p
    have hp' : ContDiffAt ℝ ∞ p' t := hp
    exact contDiffAt_const.prodMk hp'
  obtain ⟨l₁, ⟨hl₁_sm, hul₁, hvl₁⟩, _⟩ := hPB.2.2.2.2.2 realObj a₁ b₁ (smooth_const x₀) hb₁_sm hfab₁
  obtain ⟨l₂, ⟨hl₂_sm, hul₂, hvl₂⟩, _⟩ := hPB.2.2.2.2.2 realObj a₂ b₂ (smooth_const x₀) hb₂_sm hfab₂
  let l₁' : ℝ → P := l₁
  let l₂' : ℝ → P := l₂
  have hl12_0 : l₁' 0 = l₂' 0 := by
    have hfab0 : f ∘ (fun _ : ptObj => x₀) = g ∘ (fun _ : ptObj => ((0 : ℝ), (0 : ℝ))) :=
      funext fun _ => by simp [comp_apply, g, hψ0, b₀, chart_left_self B]
    have heq := (hPB.2.2.2.2.2 ptObj (fun _ => x₀) (fun _ => ((0 : ℝ), (0 : ℝ)))
      (smooth_const x₀) (smooth_const (M := ptObj) (N := real2Obj) ((0 : ℝ), (0 : ℝ))) hfab0).unique
      ⟨smooth_const (l₁' 0),
       funext fun _ => congr_fun hul₁ (0 : ℝ),
       funext fun _ => congr_fun hvl₁ (0 : ℝ)⟩
      ⟨smooth_const (l₂' 0),
       funext fun _ => congr_fun hul₂ (0 : ℝ),
       funext fun _ => congr_fun hvl₂ (0 : ℝ)⟩
    exact congr_fun heq (0 : Fin 0 → ℝ)
  let p₀ : P := l₁' 0
  have hp₀_eq : l₂' 0 = p₀ := hl12_0.symm
  have hup₀ : u p₀ = x₀ := congr_fun hul₁ (0 : ℝ)
  have hvp₀ : v' p₀ = (0, 0) := congr_fun hvl₁ (0 : ℝ)
  obtain ⟨C, _⟩ := P.atlas p₀
  let c₀ : C.E := C.c p₀
  let γ₁ : ℝ → C.E := C.c ∘ l₁'
  let γ₂ : ℝ → C.E := C.c ∘ l₂'
  have hid_plot : realObj.s.plot realVec (id : ℝ → ℝ) (0 : ℝ) :=
    contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := (0 : ℝ))
  have hγ₁_cd : ContDiffAt ℝ ∞ γ₁ 0 := chart_forward_self C rfl (hl₁_sm hid_plot)
  have hγ₂_cd : ContDiffAt ℝ ∞ γ₂ 0 := chart_forward_self C hp₀_eq (hl₂_sm hid_plot)
  let ξ₁ : C.E := deriv γ₁ 0
  let ξ₂ : C.E := deriv γ₂ 0
  let α : ℝ → P := fun r => C.i (c₀ + r • (ξ₁ + ξ₂))
  have hα_lin : ContDiff ℝ ∞ (fun r : ℝ => c₀ + r • (ξ₁ + ξ₂)) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hα_plot : P.s.plot realVec α 0 := by
    have h0 : c₀ + (0 : ℝ) • (ξ₁ + ξ₂) = c₀ := by simp
    exact P.s.chain (h0.symm ▸ chart_plot_self C) hα_lin.contDiffAt
  have hα0 : α 0 = p₀ := by simp [α, c₀, chart_left_self C]
  -- Derivatives of v' ∘ C.i and A.c ∘ u ∘ C.i at c₀
  have hvCi_cd : ContDiffAt ℝ ∞ (v' ∘ C.i) c₀ := by
    have hplot : real2Obj.s.plot C.E (v' ∘ C.i) c₀ := hPB.2.2.2.1 (chart_plot_self C)
    exact hplot
  have huCi_cd : ContDiffAt ℝ ∞ (A.c ∘ u ∘ C.i) c₀ := by
    have hplot : M.s.plot C.E (u ∘ C.i) c₀ := hPB.2.2.1 (chart_plot_self C)
    have hval : (u ∘ C.i) c₀ = x₀ := by simp [c₀, chart_left_self C, hup₀]
    exact chart_forward_self A hval hplot
  have hDv_ξ₁ : fderiv ℝ (v' ∘ C.i) c₀ ξ₁ = (1, 0) := by
    have heq : (v' ∘ C.i) ∘ γ₁ =ᶠ[𝓝 (0 : ℝ)] b₁ := by
      have hl₁_cont : ContinuousAt l₁' 0 := P.s.cont (hl₁_sm hid_plot)
      have hC : ∀ᶠ r in 𝓝 (0 : ℝ), C.i (C.c (l₁' r)) = l₁' r := hl₁_cont.eventually C.left
      filter_upwards [hC] with r hr
      simp only [comp_apply, γ₁, hr]
      exact congr_fun hvl₁ r
    have h1 : HasDerivAt ((v' ∘ C.i) ∘ γ₁) (fderiv ℝ (v' ∘ C.i) c₀ ξ₁) 0 := by
      have hγ₁0 : γ₁ 0 = c₀ := rfl
      exact (hγ₁0.symm ▸ (hvCi_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0
        (hγ₁_cd.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt b₁ (1, 0) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  have hDv_ξ₂ : fderiv ℝ (v' ∘ C.i) c₀ ξ₂ = (0, 1) := by
    have heq : (v' ∘ C.i) ∘ γ₂ =ᶠ[𝓝 (0 : ℝ)] b₂ := by
      have hl₂_cont : ContinuousAt l₂' 0 := P.s.cont (hl₂_sm hid_plot)
      have hC' : ∀ᶠ y in 𝓝 (l₂' 0), C.i (C.c y) = y := by rw [hp₀_eq]; exact C.left
      have hC : ∀ᶠ r in 𝓝 (0 : ℝ), C.i (C.c (l₂' r)) = l₂' r := hl₂_cont.eventually hC'
      filter_upwards [hC] with r hr
      simp only [comp_apply, γ₂, hr]
      exact congr_fun hvl₂ r
    have h1 : HasDerivAt ((v' ∘ C.i) ∘ γ₂) (fderiv ℝ (v' ∘ C.i) c₀ ξ₂) 0 := by
      have hγ₂0 : γ₂ 0 = c₀ := by simp [γ₂, hp₀_eq, c₀]
      have hc := (hγ₂0.symm ▸ (hvCi_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0
        (hγ₂_cd.differentiableAt (by simp)).hasDerivAt
      rwa [hγ₂0] at hc
    have h2 : HasDerivAt b₂ (0, 1) 0 := (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  have hDu_ξ₁ : fderiv ℝ (A.c ∘ u ∘ C.i) c₀ ξ₁ = 0 := by
    have heq : (A.c ∘ u ∘ C.i) ∘ γ₁ =ᶠ[𝓝 (0 : ℝ)] fun _ => a₀ := by
      have hl₁_cont : ContinuousAt l₁' 0 := P.s.cont (hl₁_sm hid_plot)
      have hC : ∀ᶠ r in 𝓝 (0 : ℝ), C.i (C.c (l₁' r)) = l₁' r := hl₁_cont.eventually C.left
      filter_upwards [hC] with r hr
      have hur : u (l₁' r) = x₀ := congr_fun hul₁ r
      simp only [comp_apply, γ₁, hr, hur, a₀]
    have h1 : HasDerivAt ((A.c ∘ u ∘ C.i) ∘ γ₁) (fderiv ℝ (A.c ∘ u ∘ C.i) c₀ ξ₁) 0 := by
      have hγ₁0 : γ₁ 0 = c₀ := rfl
      exact (hγ₁0.symm ▸ (huCi_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0
        (hγ₁_cd.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ => a₀) 0 0 := hasDerivAt_const 0 a₀
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  have hDu_ξ₂ : fderiv ℝ (A.c ∘ u ∘ C.i) c₀ ξ₂ = 0 := by
    have heq : (A.c ∘ u ∘ C.i) ∘ γ₂ =ᶠ[𝓝 (0 : ℝ)] fun _ => a₀ := by
      have hl₂_cont : ContinuousAt l₂' 0 := P.s.cont (hl₂_sm hid_plot)
      have hC' : ∀ᶠ y in 𝓝 (l₂' 0), C.i (C.c y) = y := by rw [hp₀_eq]; exact C.left
      have hC : ∀ᶠ r in 𝓝 (0 : ℝ), C.i (C.c (l₂' r)) = l₂' r := hl₂_cont.eventually hC'
      filter_upwards [hC] with r hr
      have hur : u (l₂' r) = x₀ := congr_fun hul₂ r
      simp only [comp_apply, γ₂, hr, hur, a₀]
    have h1 : HasDerivAt ((A.c ∘ u ∘ C.i) ∘ γ₂) (fderiv ℝ (A.c ∘ u ∘ C.i) c₀ ξ₂) 0 := by
      have hγ₂0 : γ₂ 0 = c₀ := by simp [γ₂, hp₀_eq, c₀]
      have hc := (hγ₂0.symm ▸ (huCi_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0
        (hγ₂_cd.differentiableAt (by simp)).hasDerivAt
      rwa [hγ₂0] at hc
    have h2 : HasDerivAt (fun _ : ℝ => a₀) 0 0 := hasDerivAt_const 0 a₀
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  -- Define H(r) = φ (B.c (f (u (α r))) - b₀) and compute H''(0) two ways
  let H : ℝ → ℝ := fun r => φ (B.c (f (u (α r))) - b₀)
  -- Way 1: via f ∘ u = g ∘ v
  let s : ℝ → ℝ := fun r => (v' (α r)).1
  let t : ℝ → ℝ := fun r => (v' (α r)).2
  have hvα_cd : ContDiffAt ℝ ∞ (v' ∘ α) 0 := by
    have h0 : c₀ + (0 : ℝ) • (ξ₁ + ξ₂) = c₀ := by simp
    change ContDiffAt ℝ ∞ ((v' ∘ C.i) ∘ fun r : ℝ => c₀ + r • (ξ₁ + ξ₂)) 0
    exact (h0.symm ▸ hvCi_cd).comp 0 hα_lin.contDiffAt
  have hvα_fd : HasDerivAt (v' ∘ α) (1, 1) 0 := by
    have hlin : HasDerivAt (fun r : ℝ => c₀ + r • (ξ₁ + ξ₂)) (ξ₁ + ξ₂) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ξ₁ + ξ₂) |>.const_add c₀
    have h0 : c₀ + (0 : ℝ) • (ξ₁ + ξ₂) = c₀ := by simp
    have hcomp := (h0.symm ▸ (hvCi_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hlin
    have hval : fderiv ℝ (v' ∘ C.i) c₀ (ξ₁ + ξ₂) = (1, 1) := by
      rw [map_add, hDv_ξ₁, hDv_ξ₂]
      simp
    rwa [h0, hval] at hcomp
  have hs_cd : ContDiffAt ℝ ∞ s 0 := contDiffAt_fst.comp 0 hvα_cd
  have ht_cd : ContDiffAt ℝ ∞ t 0 := contDiffAt_snd.comp 0 hvα_cd
  have hs0 : s 0 = 0 := by simp [s, hα0, hvp₀]
  have ht0 : t 0 = 0 := by simp [t, hα0, hvp₀]
  have hs' : deriv s 0 = 1 :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (v' ∘ α) 0)).comp_hasDerivAt 0 hvα_fd).deriv
  have ht' : deriv t 0 = 1 :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (v' ∘ α) 0)).comp_hasDerivAt 0 hvα_fd).deriv
  have hH_eq1 : H = fun r => ψ (s r * t r) := by
    funext r
    have hfu : f (u (α r)) = g (v' (α r)) := congr_fun hPB.2.2.2.2.1 (α r)
    have hBc : B.c (B.i (b₀ + ψ (s r * t r) • w)) = b₀ + ψ (s r * t r) • w :=
      (hball_prop _ (by simpa using hψ_bound (s r * t r))).2
    simp only [H, hfu, g, s, t, hBc, add_sub_cancel_left, map_smul, smul_eq_mul, hφw, mul_one]
  have hH''_two : HasDerivAt (deriv H) 2 0 := by
    rw [hH_eq1]
    exact second_deriv_two_of_prod hψ_cd.contDiffAt hs_cd ht_cd hψ0 hψ' hs0 hs' ht0 ht'
  -- Way 2: via G ∘ q where G(x) = φ (F x - b₀) and q(r) = A.c (u (α r))
  let G : A.E → ℝ := fun x => φ (F x - b₀)
  let q : ℝ → A.E := fun r => A.c (u (α r))
  have hG_cd : ContDiffAt ℝ ∞ G a₀ :=
    φ.contDiff.contDiffAt.comp a₀ ((smooth_contDiffAt_charts hf_sm A B).sub contDiffAt_const)
  have hDG : fderiv ℝ G a₀ = 0 := by
    have hF_fd : HasFDerivAt (fun x => F x - b₀) (fderiv ℝ F a₀) a₀ :=
      ((smooth_contDiffAt_charts hf_sm A B).differentiableAt (by simp)).hasFDerivAt.sub_const b₀
    have hG_fd : HasFDerivAt G (φ.comp (fderiv ℝ F a₀)) a₀ := φ.hasFDerivAt.comp a₀ hF_fd
    rw [hG_fd.fderiv]
    ext x
    exact hφL x
  have hq_cd : ContDiffAt ℝ ∞ q 0 := by
    have h0 : c₀ + (0 : ℝ) • (ξ₁ + ξ₂) = c₀ := by simp
    change ContDiffAt ℝ ∞ ((A.c ∘ u ∘ C.i) ∘ fun r : ℝ => c₀ + r • (ξ₁ + ξ₂)) 0
    exact (h0.symm ▸ huCi_cd).comp 0 hα_lin.contDiffAt
  have hq0 : q 0 = a₀ := by simp [q, hα0, hup₀, a₀]
  have hq' : deriv q 0 = 0 := by
    have hlin : HasDerivAt (fun r : ℝ => c₀ + r • (ξ₁ + ξ₂)) (ξ₁ + ξ₂) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ξ₁ + ξ₂) |>.const_add c₀
    have h0 : c₀ + (0 : ℝ) • (ξ₁ + ξ₂) = c₀ := by simp
    have hcomp := (h0.symm ▸ (huCi_cd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 hlin
    have hval : fderiv ℝ (A.c ∘ u ∘ C.i) c₀ (ξ₁ + ξ₂) = 0 := by
      rw [map_add, hDu_ξ₁, hDu_ξ₂, add_zero]
    rw [h0, hval] at hcomp
    exact hcomp.deriv
  have hH_eq2 : H =ᶠ[𝓝 (0 : ℝ)] G ∘ q := by
    have huα_cont : ContinuousAt (u ∘ α) 0 := M.s.cont (hPB.2.2.1 hα_plot)
    have huα0 : (u ∘ α) 0 = x₀ := by simp [hα0, hup₀]
    have hA : ∀ᶠ r in 𝓝 (0 : ℝ), A.i (A.c (u (α r))) = u (α r) := by
      have hA' : ∀ᶠ y in 𝓝 ((u ∘ α) 0), A.i (A.c y) = y := by
        rw [huα0]
        exact A.left
      exact huα_cont.eventually hA'
    filter_upwards [hA] with r hr
    simp only [H, G, F, q, comp_apply, hr]
  have hH''_zero : HasDerivAt (deriv H) 0 0 := by
    have hderiv_eq : deriv H =ᶠ[𝓝 (0 : ℝ)] deriv (G ∘ q) := hH_eq2.deriv
    exact (second_deriv_zero_of_comp_crit hG_cd hq_cd hq0 hDG hq').congr_of_eventuallyEq hderiv_eq
  have h02 : (0 : ℝ) = 2 := hH''_zero.unique hH''_two
  norm_num at h02

end

end OMA.P_mo_247913

theorem OMA.solution : type_of% @OMA.S_mo_247913.main :=
  ⟨OMA.P_mo_247913.universal_SS, fun _ hK _ _ _ hf =>
    ⟨OMA.P_mo_247913.universal_surjective hK hf, OMA.P_mo_247913.universal_submersion hK hf⟩⟩
