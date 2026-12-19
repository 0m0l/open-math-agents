import OMAStatements.S_mo_172158
open OMA.S_mo_172158 Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section
namespace Ex
abbrev E := Coord 3
abbrev S := sphere (0 : E) 1
instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E, Coord]⟩
abbrev I := Model 2
def f : S → E := Subtype.val
lemma sf : ContMDiff I 𝓘(ℝ,E) ∞ f := contMDiff_coe_sphere

abbrev T (x : S) := TangentSpace I x
def D (x : S) : T x →L[ℝ] E := mfderiv I 𝓘(ℝ,E) f x
lemma fx (x : S) : ‖f x‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
lemma inj (x : S) : Function.Injective (D x) := by
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (v := f (-x))
    (show f (-x) ≠ 0 from norm_ne_zero_iff.mp (by rw [fx]; norm_num))).repr
  let g := e ∘ stereoToFun (f (-x))
  have hg : DifferentiableAt ℝ g (f x) := by
    apply e.differentiableAt.comp
    apply (contDiffOn_stereoToFun (n := ∞) (v := f (-x))).differentiableOn (by simp) |>.differentiableAt
    apply IsOpen.mem_nhds (isOpen_ne_fun (innerSL ℝ (f (-x))).continuous continuous_const)
    change ⟪-f x, f x⟫ ≠ (1 : ℝ)
    rw [inner_neg_left, real_inner_self_eq_norm_sq, fx]
    norm_num
  have hc : Function.Injective (mfderiv I 𝓘(ℝ,Coord 2) (g ∘ f) x) :=
    LinearMap.ker_eq_bot.mp ((mdifferentiable_chart (I := I) x).ker_mfderiv_eq_bot
      (mem_chart_source _ x))
  rw [mfderiv_comp x hg.mdifferentiableAt (sf.mdifferentiable (by simp) x)] at hc
  exact fun _ _ h => hc (congrArg (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Coord 2) g (f x)) h)
lemma orth (x : S) (v : T x) : ⟪f x, D x v⟫ = 0 := by
  let g : E → ℝ := fun y => ⟪y,y⟫
  have hg := (hasFDerivAt_id (𝕜 := ℝ) (f x)).inner ℝ (hasFDerivAt_id (f x))
  have he : g ∘ f = fun _ => 1 := by
    funext y
    simp [g, fx]
  have h := mfderiv_comp (I := I) (I' := 𝓘(ℝ,E)) (I'' := 𝓘(ℝ)) (g := g)
    (f := f) x hg.differentiableAt.mdifferentiableAt (sf.mdifferentiable (by simp) x)
  rw [he, mfderiv_const, mfderiv_eq_fderiv, show fderiv ℝ g (f x) = _ from hg.fderiv] at h
  have hh := DFunLike.congr_fun h v
  change (0 : ℝ) = ⟪f x,D x v⟫ + ⟪D x v,f x⟫ at hh
  rw [real_inner_comm (f x)] at hh
  linarith

lemma onto (x : S) (w : E) (hw : ⟪f x,w⟫ = 0) : ∃ v, D x v = w := by
  have h : LinearMap.range (D x).toLinearMap = (ℝ ∙ f x)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (orth x v)
    · rw [LinearMap.finrank_range_of_inj (inj x), Submodule.finrank_orthogonal_span_singleton (n := 2)
        (show f x ≠ 0 from norm_ne_zero_iff.mp (by rw [fx]; norm_num))]
      change _ ≤ Module.finrank ℝ (Coord 2)
      simp [Coord]
  exact show w ∈ LinearMap.range (D x).toLinearMap from h.symm ▸
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw)

def det (x u v : E) : ℝ :=
  (x 1 * u 2 - x 2 * u 1) * v 0 + (x 2 * u 0 - x 0 * u 2) * v 1 +
    (x 0 * u 1 - x 1 * u 0) * v 2

def vol (x : E) : E [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := det x (v 0) (v 1)
  map_update_add' v i a b := by fin_cases i <;> simp [det] <;> ring
  map_update_smul' v i r a := by fin_cases i <;> simp [det] <;> ring
  cont := by unfold det; fun_prop
  map_eq_zero_of_eq' v i j h hn := by
    have e : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    simp only [e,det]
    ring

def form (x : S) := (vol (f x)).compContinuousLinearMap (D x)

def cross (x u : E) : E := !₂[x 1 * u 2 - x 2 * u 1, x 2 * u 0 - x 0 * u 2,
    x 0 * u 1 - x 1 * u 0]

lemma nd (x : S) (v : T x) (h : ∀ w, form x ![v,w] = 0) : v = 0 := by
  have hc : ⟪f x,cross (f x) (D x v)⟫ = 0 := by
    simp [cross, PiLp.inner_apply,Fin.sum_univ_succ]
    ring
  obtain ⟨w, hw⟩ := onto x _ hc
  have hd := h w
  change det (f x) (D x v) (D x w) = 0 at hd
  rw [hw] at hd
  have hi (a b : E) : det a b (cross a b) = ⟪a,a⟫ * ⟪b,b⟫ - ⟪a,b⟫ ^ 2 := by
    simp only [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply]
    simp [det,cross]
    ring
  rw [hi, orth, real_inner_self_eq_norm_sq, fx] at hd
  apply inj x
  simpa using hd

abbrev V := Coord 2
abbrev Alt := V [⋀^Fin 2]→L[ℝ] ℝ

lemma recover {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (e : A →ₗ[ℝ] B) (hi : Function.Injective e) (a : V → A)
    (h : ContDiff ℝ ∞ (e ∘ a)) : ContDiff ℝ ∞ a := by
  obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he : a = g.toContinuousLinearMap ∘ (e ∘ a) := by
    funext x
    exact (DFunLike.congr_fun hg (a x)).symm
  rw [he]
  exact g.toContinuousLinearMap.contDiff.comp h

lemma smoothAlt (n : ℕ) : FiniteDimensional ℝ (V [⋀^Fin n]→L[ℝ] ℝ) ∧
    ∀ a : V → V [⋀^Fin n]→L[ℝ] ℝ, (∀ u, ContDiff ℝ ∞ (fun x => a x u)) → ContDiff ℝ ∞ a := by
  induction n with
  | zero =>
    let e := (ContinuousAlternatingMap.apply ℝ V ℝ (![] : Fin 0 → V)).toLinearMap
    have hi : Function.Injective e := by
      intro b c he
      ext u
      rw [Subsingleton.elim u ![]]
      exact he
    exact ⟨FiniteDimensional.of_injective e hi, fun a h => recover e hi a (h ![])⟩
  | succ n ih =>
    let e : (V [⋀^Fin (n+1)]→L[ℝ] ℝ) →ₗ[ℝ] V →L[ℝ] V [⋀^Fin n]→L[ℝ] ℝ :=
      { toFun := fun b => b.curryLeft
        map_add' := by intros; ext; rfl
        map_smul' := by intros; ext; rfl }
    have hi : Function.Injective e := by
      intro b c he
      ext u
      have hh := DFunLike.congr_fun (DFunLike.congr_fun he (u 0)) (Fin.tail u)
      change b (Fin.cons (u 0) (Fin.tail u)) = c (Fin.cons (u 0) (Fin.tail u)) at hh
      rwa [Fin.cons_self_tail] at hh
    have : FiniteDimensional ℝ (V [⋀^Fin n]→L[ℝ] ℝ) := ih.1
    refine ⟨FiniteDimensional.of_injective (V₂ := V →L[ℝ] V [⋀^Fin n]→L[ℝ] ℝ) e hi, ?_⟩
    intro a h
    apply recover (B := V →L[ℝ] V [⋀^Fin n]→L[ℝ] ℝ) e hi
    exact contDiff_clm_apply_iff.mpr fun v => ih.2 _ fun u => h (Fin.cons v u)

abbrev M : SymplecticManifold (2 * 1) where
  Point := S
  form := form
  nondegenerate := nd
  smoothClosed := by
    intro x
    let c := chartAt V x
    have ht : c.target = univ := stereographic'_target (-x)
    have hc : ContMDiff 𝓘(ℝ,V) I ∞ c.symm := by
      rw [← contMDiffOn_univ, ← ht]
      exact contMDiffOn_chart_symm (I := I) (x := x)
    have hd : ContDiff ℝ ∞ (f ∘ c.symm) := contMDiff_iff_contDiff.mp (sf.comp hc)
    have hD : ContDiff ℝ ∞ (fderiv ℝ (f ∘ c.symm)) := hd.fderiv_right (by simp)
    dsimp only
    constructor
    · apply ContDiff.contDiffOn
      apply (smoothAlt 2).2
      intro u
      have hh : ContDiff ℝ ∞ (fun y => det ((f ∘ c.symm) y)
          (fderiv ℝ (f ∘ c.symm) y (u 0)) (fderiv ℝ (f ∘ c.symm) y (u 1))) := by
        unfold det
        fun_prop
      have he (y : V) : fderiv ℝ (f ∘ c.symm) y =
          (D (c.symm y)).comp ((mfderiv 𝓘(ℝ,V) I c.symm y).comp
            (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap) := by
        rw [← mfderiv_eq_fderiv, mfderiv_comp y (sf.mdifferentiable (by simp) _)
          (hc.mdifferentiable (by simp) _)]
        rfl
      simp_rw [he] at hh
      exact hh
    · intro y hy
      suffices ∀ b : V [⋀^Fin 3]→L[ℝ] ℝ, b = 0 from this _
      intro b
      ext u
      apply b.toAlternatingMap.map_linearDependent u
      intro h
      have hh := h.fintype_card_le_finrank
      simp [V,Coord] at hh

open Real
def R (t : ℝ) : E →L[ℝ] E := LinearMap.toContinuousLinearMap {
  toFun := fun x => !₂[cos t * x 0 - sin t * x 1, sin t * x 0 + cos t * x 1, x 2]
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp <;> ring }

lemma normR (t : ℝ) (x : E) : ‖R t x‖ = ‖x‖ := by
  suffices ⟪R t x,R t x⟫ = ⟪x,x⟫ by
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (R t x), norm_nonneg x]
  simp only [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply]
  simp [R]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * sin_sq_add_cos_sq t

lemma detR (t : ℝ) (x u v : E) : det (R t x) (R t u) (R t v) = det x u v := by
  simp [det,R]
  linear_combination (norm := (unfold det; ring)) det x u v * sin_sq_add_cos_sq t

abbrev L := Lie 1
def a : ℝ := 4 * π
def act (t : L) (x : S) : S := ⟨R (a * t 0) (f x), mem_sphere_zero_iff_norm.mpr
  (by rw [normR,fx])⟩
lemma addAct (s t : L) (x : S) : act (s+t) x = act s (act t x) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [act,f,R,mul_add,cos_add,sin_add] <;> ring
lemma periodAct (t : L) (x : S) (m : ℤ) (h : a * t 0 = m * (2 * π)) :
    act t x = x := by
  apply Subtype.ext
  ext i
  have hs : sin (m * (2 * π)) = 0 := by simpa using sin_int_mul_two_pi_sub 0 m
  fin_cases i <;> simp [act,f,R,h,hs]

lemma smoothActAux {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ F H} [IsManifold J ∞ N] {t : N → L} {x : N → S}
    (ht : ContMDiff J 𝓘(ℝ,L) ∞ t) (hx : ContMDiff J I ∞ x) :
    ContMDiff J I ∞ (fun p => act (t p) (x p)) := by
  have hr : ContDiff ℝ ∞ (fun p : L × E => R (a * p.1 0) p.2) := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i <;> simp [R] <;> fun_prop
  have hh := hr.comp_contMDiff (ht.prodMk_space (sf.comp hx))
  exact hh.codRestrict_sphere (fun p => (act (t p) (x p)).property)

lemma sa : ContMDiff ((𝓘(ℝ,L)).prod I) I ∞ (fun p : L × S => act p.1 p.2) :=
  smoothActAux (t := Prod.fst) (x := Prod.snd) contMDiff_fst contMDiff_snd

lemma sat (t : L) : ContMDiff I I ∞ (act t) :=
  smoothActAux (t := fun _ => t) (x := id) contMDiff_const contMDiff_id

lemma dr (t : L) (x : S) (v : T x) :
    D (act t x) (mfderiv I I (act t) x v) = R (a * t 0) (D x v) := by
  have he : f ∘ act t = R (a * t 0) ∘ f := rfl
  have h := mfderiv_comp x (sf.mdifferentiable (by simp) (act t x))
    ((sat t).mdifferentiable (by simp) x)
  rw [he,mfderiv_comp x (R _).differentiableAt.mdifferentiableAt (sf.mdifferentiable (by simp) x),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact (DFunLike.congr_fun h v).symm

def Z (c : ℝ) : E →L[ℝ] ℝ := c • EuclideanSpace.proj 2
def mom (x : S) : L := fun _ => a * f x 2
lemma pair (ξ : L) : (fun y => pairing (mom y) ξ) = Z (a * ξ 0) ∘ f := by
  funext y
  simp [pairing,mom,Z]
  ring

lemma dm (ξ : L) (x : S) (v : T x) :
    NormedSpace.fromTangentSpace (pairing (mom x) ξ)
      (mfderiv I 𝓘(ℝ) (fun y => pairing (mom y) ξ) x v) = (a * ξ 0) * D x v 2 := by
  rw [pair,mfderiv_comp x (Z _).differentiableAt.mdifferentiableAt (sf.mdifferentiable (by simp) x),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

def vel (c : ℝ) (u : E) : E := !₂[-c * u 1,c * u 0,0]
lemma orbit (ξ : L) (x : S) :
    D x (mfderiv 𝓘(ℝ) I (fun t : ℝ => act (t • ξ) x) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) = vel (a * ξ 0) (f x) := by
  let g := fun t : ℝ => act (t • ξ) x
  have hg : ContMDiff 𝓘(ℝ) I ∞ g :=
    smoothActAux (t := fun t : ℝ => t • ξ) (x := fun _ => x)
      (contMDiff_iff_contDiff.mpr (by fun_prop)) contMDiff_const
  have hf := (sf.comp hg)
  have hd := (contMDiff_iff_contDiff.mp hf).differentiable (by simp) 0
  have h := mfderiv_comp (f := g) 0 (sf.mdifferentiable (by simp) _)
    (hg.mdifferentiable (by simp) _)
  rw [mfderiv_eq_fderiv] at h
  have e : g 0 = x := periodAct _ x 0 (by simp)
  rw [e] at h
  suffices hh : fderiv ℝ (f ∘ g) 0 1 = vel (a * ξ 0) (f x) from
    (DFunLike.congr_fun h (1 : ℝ)).symm.trans hh
  ext i
  let p : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change p (fderiv ℝ (f ∘ g) 0 1) = _
  rw [← ContinuousLinearMap.comp_apply, ← p.fderiv (x := (f ∘ g) 0),
    ← fderiv_comp 0 p.differentiableAt hd, ← deriv]
  have ht : HasDerivAt (fun t : ℝ => a * (t * ξ 0)) (a * ξ 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (ξ 0)).const_mul a
  fin_cases i
  · simpa [p,f,g,act,R,vel,Function.comp_def] using!
      ((ht.cos.mul_const (f x 0)).sub (ht.sin.mul_const (f x 1))).deriv
  · simpa [p,f,g,act,R,vel,Function.comp_def] using!
      ((ht.sin.mul_const (f x 0)).add (ht.cos.mul_const (f x 1))).deriv
  · simp [p,f,g,act,R,vel,Function.comp_def]

lemma gen (x : S) (v : T x) (c : ℝ) :
    det (f x) (vel c (f x)) (D x v) = c * D x v 2 := by
  have he (u w : E) : det u (vel c u) w = c * (⟪u,u⟫ * w 2 - u 2 * ⟪u,w⟫) := by
    simp only [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply]
    simp [det,vel]
    ring
  rw [he,orth,real_inner_self_eq_norm_sq,fx]
  ring

def A : HamiltonianAction M 1 where
  act := act
  zero_act x := periodAct _ x 0 (by simp)
  add_act := addAct
  period z x := periodAct _ x (2 * z 0) (by simp [toLie,a]; ring)
  smoothAct := sa
  preservesForm := by
    intro t x
    ext u
    change det (R (a * t 0) (f x))
      (D (act t x) (mfderiv I I (act t) x (u 0)))
      (D (act t x) (mfderiv I I (act t) x (u 1))) =
      det (f x) (D x (u 0)) (D x (u 1))
    rw [dr,dr,detR]
  moment := mom
  smoothMoment := by
    have h : ContDiff ℝ ∞ (fun x : E => fun _ : Fin 1 => a * x 2) := by fun_prop
    exact h.comp_contMDiff sf
  invariantMoment := by intros; rfl
  generates := by
    intro ξ x v
    refine Eq.trans ?_ (dm ξ x v).symm
    change det (f x) (D x (mfderiv 𝓘(ℝ) I (fun t : ℝ => act (t • ξ) x) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1))) (D x v) = _
    rw [orbit, gen]

lemma smooth (P : Set (Lie 1)) : SmoothPolytope P := by
  intro p hp
  classical
  let b := Pi.basisFun ℤ (Fin 1)
  let c := b.unitsSMul (fun _ => -1)
  let Q := ∃ y ∈ P, y 0 < p 0
  refine ⟨if Q then b else c, ?_⟩
  intro F h hn hd hf
  obtain ⟨l,rfl⟩ := h hn
  have he (y : Lie 1) : l y = y 0 * l 1 := by
    have e : y = y 0 • (1 : Lie 1) := by ext i; fin_cases i; simp
    exact (congrArg l e).trans (by rw [map_smul]; rfl)
  have hy : ∃ y ∈ P, l y < l p := by
    by_contra! h
    have e : {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x} = P := by
      ext x
      exact ⟨And.left,fun hx => ⟨hx,fun y hy => (hf.2 y hy).trans (h x hx)⟩⟩
    rw [e] at hd
    omega
  obtain ⟨y,hy,hl⟩ := hy
  rw [he y, he p] at hl
  refine ⟨0, ?_⟩
  by_cases q : Q
  · rw [if_pos q]
    obtain ⟨z,hz,hz'⟩ := q
    have hz'' := hf.2 z hz
    rw [he, he p] at hz''
    have hp' : 0 < l 1 := by
      rcases lt_trichotomy (l 1) 0 with h|h|h
      · exact False.elim ((not_lt.mpr hz'') (mul_lt_mul_of_neg_right hz' h))
      · simp [h] at hl
      · exact h
    have e (u v : Lie 1) : l u ≤ l v ↔ u 0 ≤ v 0 := by
      rw [he u,he v,mul_le_mul_iff_left₀ hp']
    simp [pairing,b,toLie,e]
  · rw [if_neg q]
    have hpy := le_of_not_gt (fun h => q ⟨y,hy,h⟩)
    have hm : l 1 < 0 := by
      by_contra! h
      exact (not_lt.mpr (mul_le_mul_of_nonneg_right hpy h)) hl
    have e (u v : Lie 1) : l u ≤ l v ↔ v 0 ≤ u 0 := by
      rw [he u,he v]
      exact ⟨fun h => le_of_not_gt fun h' => (not_lt.mpr h) (mul_lt_mul_of_neg_right h' hm),
        fun h => mul_le_mul_of_nonpos_right h hm.le⟩
    have hc : c 0 0 = -1 := by
      simp [c,b,Module.Basis.unitsSMul_apply,Units.smul_def]
    simp [pairing,toLie,e,hc]

lemma ap : 0 < a := by unfold a; positivity

lemma unit (x : S) : (f x 0)^2 + (f x 1)^2 + (f x 2)^2 = 1 := by
  have h : ⟪f x,f x⟫ = 1 := by simp [fx]
  simp only [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply] at h
  simp at h
  nlinarith

lemma latitude (z : ℝ) (hz : z^2 ≤ 1) : ∃ x : S, f x 2 = z := by
  let y : E := !₂[√(1 - z^2),0,z]
  have h : ⟪y,y⟫ = 1 := by
    simp only [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply]
    simp [y, ← sq, Real.sq_sqrt (sub_nonneg.mpr hz)]
  rw [real_inner_self_eq_norm_sq] at h
  exact ⟨⟨y,mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg y])⟩,rfl⟩

lemma poly : ∃ s : Finset L, range mom = convexHull ℝ (s : Set L) := by
  classical
  refine ⟨{fun _ => -a, fun _ => a}, ?_⟩
  rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair,segment_eq_image]
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    have h := unit x
    have h' : (f x 2)^2 ≤ 1 := by nlinarith [sq_nonneg (f x 0),sq_nonneg (f x 1)]
    refine ⟨(f x 2 + 1)/2, ⟨by nlinarith,by nlinarith⟩, ?_⟩
    ext i
    simp [mom]
    ring
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    obtain ⟨x,hx⟩ := latitude (2*t-1) (by nlinarith)
    refine ⟨x,?_⟩
    ext i
    simp [mom,hx]
    ring

lemma prim : Primitive (1 : Lattice 1) := by
  refine ⟨one_ne_zero, ?_⟩
  intro m η hm h
  have he := congrFun h 0
  change (1 : ℤ) = m * η 0 at he
  rcases le_or_gt (η 0) 0 with h|h
  · nlinarith
  · have : 1 ≤ η 0 := h
    nlinarith

lemma level (x : S) : pairing (mom x) (toLie (1 : Lattice 1)) = a * f x 2 := by
  simp [pairing,mom,toLie]

lemma regular (ε : ℝ) (he : ε ∈ Ioo (-a) a) :
    IsRegular M (fun x => pairing (mom x) (toLie (1 : Lattice 1))) ε := by
  intro x hx y
  have hx : a * f x 2 = ε := (level x).symm.trans hx
  have h₁ : -1 < f x 2 := by
    apply lt_of_mul_lt_mul_left _ ap.le
    rw [hx,mul_neg_one]
    exact he.1
  have h₂ : f x 2 < 1 := by
    apply lt_of_mul_lt_mul_left _ ap.le
    rw [hx,mul_one]
    exact he.2
  let w : E := !₂[0,0,1] - f x 2 • f x
  have hw : ⟪f x,w⟫ = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,fx]
    simp [PiLp.inner_apply,Fin.sum_univ_succ,Real.inner_apply]
  obtain ⟨v,hv⟩ := onto x w hw
  have hn : w 2 ≠ 0 := by
    simp [w]
    nlinarith
  let r : ℝ := NormedSpace.fromTangentSpace (pairing (mom x) (toLie (1 : Lattice 1))) y
  refine ⟨(r / (a * w 2)) • v, ?_⟩
  apply (NormedSpace.fromTangentSpace (pairing (mom x) (toLie (1 : Lattice 1)))).injective
  rw [dm, map_smul,hv]
  change a * (toLie (1 : Lattice 1) 0) * (r / (a * w 2) * w 2) = r
  simp [toLie]
  have ha := ap.ne'
  field_simp

end Ex
open Ex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172158.main) := by
  intro h
  obtain ⟨U,_,hu,hU⟩ := h 1 1 M (inferInstanceAs (CompactSpace S)) A 1 prim poly
  obtain ⟨ε,he,huε⟩ := hu.inter_open_nonempty (Ioo (-a) a) isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith [ap]))
  have hf := (hU ε huε (regular ε he)).mpr ⟨smooth _,smooth _⟩
  have h₁ : -1 < ε / a := (lt_div_iff₀ ap).mpr (by simpa using he.1)
  have h₂ : ε / a < 1 := (div_lt_iff₀ ap).mpr (by simpa using he.2)
  obtain ⟨x,hx⟩ := latitude (ε / a) (by nlinarith)
  have hl : pairing (mom x) (toLie (1 : Lattice 1)) = ε := by
    rw [level,hx,mul_div_cancel₀ _ ap.ne']
  obtain ⟨m,hm⟩ := hf x hl (1/2) (periodAct _ x 1 (by simp [a,toLie]; ring))
  have hm' : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hm'' : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  omega
