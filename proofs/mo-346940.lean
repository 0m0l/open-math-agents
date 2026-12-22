import OMAStatements.S_mo_346940
open scoped Manifold ContDiff RealInnerProductSpace
open AlgebraicTopology CategoryTheory OMA.S_mo_346940
noncomputable section
namespace OMA_Helpers
open Topology Filter Bundle Metric
scoped instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
abbrev A := sphere (0 : ℂ) 1
abbrev X := A ⊕ A
abbrev I := model 1
abbrev J := 𝓘(ℝ, ℂ)

-- The two components have radii 1 and 10 in the complex plane.
def L := (10 : ℝ) • ContinuousLinearMap.id ℝ ℂ
def emb : X → ℂ := Sum.elim Subtype.val (fun z => (10 : ℝ) • (z : ℂ))

lemma smooth : ContMDiff I J ∞ emb :=
  ContMDiff.sumElim contMDiff_coe_sphere
    ((L.contDiff.contMDiff).comp contMDiff_coe_sphere)
abbrev D (x : X) : E 1 →L[ℝ] ℂ := mfderiv I J emb x

lemma injD (x : X) : Function.Injective (D x) := by
  cases x with
  | inl z =>
    have e := mfderiv_comp z (smooth.mdifferentiable (by simp) (Sum.inl z))
      ((ContMDiff.inl (M' := A) (I := I) (n := ∞)).mdifferentiable (by simp) z)
    rw [mfderiv_sumInl (p := Sum.inl z)] at e
    have q : mfderiv I J (emb ∘ Sum.inl) z = D (Sum.inl z) := e
    rw [← q]
    exact injective_mvfderiv_subtypeVal_sphere (n := 1) z
  | inr z =>
    have e := mfderiv_comp z (smooth.mdifferentiable (by simp) (Sum.inr z))
      ((ContMDiff.inr (M := A) (I := I) (n := ∞)).mdifferentiable (by simp) z)
    rw [mfderiv_sumInr] at e
    have e' := mfderiv_comp z ((L.contDiff.contMDiff (n := ∞)).mdifferentiable (by simp) (z : ℂ))
      ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).mdifferentiable (by simp) z)
    rw [mfderiv_eq_fderiv, L.fderiv] at e'
    have hL : Function.Injective L := by
      exact smul_right_injective ℂ (by norm_num : (10 : ℝ) ≠ 0)
    have q : D (Sum.inr z) = L.comp (mfderiv I J (Subtype.val : A → ℂ) z) :=
      e.symm.trans e'
    rw [q]
    exact hL.comp (injective_mvfderiv_subtypeVal_sphere (n := 1) z)

-- Pull back the real inner product along the derivative of the embedding.
abbrev V := E 1
def form (d : V →L[ℝ] ℂ) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V ℂ ℝ).flip d).comp ((innerSL ℝ (E := ℂ)).comp d)
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 800000 in
lemma form_smooth : ContDiff ℝ ∞ form := by
  unfold form
  exact ((ContinuousLinearMap.compL ℝ V ℂ ℝ).flip.contDiff).clm_comp
    (contDiff_const.clm_comp contDiff_id)

set_option maxHeartbeats 800000 in
def g : ContMDiffRiemannianMetric I ∞ V (TangentSpace I : X → Type) where
  inner x := form (D x)
  symm x v w := real_inner_comm (D x w) (D x v)
  pos x v hv := by
    change 0 < ⟪D x v, D x v⟫
    exact real_inner_self_pos.mpr (fun e => hv (injD x (e.trans (map_zero _).symm)))
  isVonNBounded x := by
    obtain ⟨K, -, hK⟩ := (D x).toLinearMap.injective_iff_antilipschitz.mp (injD x)
    change Bornology.IsVonNBounded ℝ {v : V | form (D x) v v < 1}
    apply (NormedSpace.isVonNBounded_iff ℝ).mpr
    apply (hK.isBounded_preimage (isBounded_ball (x := (0 : ℂ)) (r := 1))).subset
    intro v hv
    change ⟪D x v, D x v⟫ < 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    change dist (D x v) 0 < 1
    rw [dist_zero_right]
    nlinarith
  contMDiff := by
    intro x
    apply (contMDiffAt_hom_bundle _).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    have hd := (smooth x).mfderiv_const (m := ∞) (by simp)
    apply (form_smooth.contMDiff.contMDiffAt.comp x hd).congr_of_eventuallyEq
    filter_upwards [(trivializationAt V (TangentSpace I : X → Type) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)] with y hy
    ext v w
    erw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₃ := ℝ) (E₃ := Bundle.Trivial X ℝ) hy hy (Set.mem_univ _)]
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
    erw [← Trivialization.symmL_apply (R := ℝ) _ hy v, ← Trivialization.symmL_apply (R := ℝ) _ hy w]
    rfl

abbrev U := 𝓘(ℝ, ℝ)
def circ (t : ℝ) : A := ⟨circleMap 0 1 t, by simp⟩
def γ (t : ℝ) : X := Sum.inl (circ t)

lemma smγ : ContMDiff U I ∞ γ := by
  apply ContMDiff.inl.comp
  apply ContMDiff.codRestrict_sphere
  exact (contDiff_circleMap 0 1).contMDiff

lemma γarg (x : A) : γ (Complex.arg (x : ℂ)) = Sum.inl x := by
  apply congrArg Sum.inl
  apply Subtype.ext
  have hx : ‖(x : ℂ)‖ = 1 := by simp
  simpa [circ, circleMap, hx] using Complex.norm_mul_exp_arg_mul_I (x : ℂ)

lemma speed : ∀ t, ‖deriv (circleMap 0 1) t‖ = 1 := by
  intro t
  rw [(hasDerivAt_circleMap 0 1 t).deriv]
  simp

lemma vel (p : ℝ → X) (hp : ContMDiff U I ∞ p) (t : ℝ) :
    deriv (emb ∘ p) t = D (p t) (mfderiv U I p t (1 : ℝ)) := by
  rw [deriv, ← mfderiv_eq_fderiv, mfderiv_comp t (smooth.mdifferentiable (by simp) _)
    (hp.mdifferentiable (by simp) _)]
  rfl

-- A map preserving speeds sends the first circle to a set of diameter at most 2π.
lemma short (f : Diff 1 X)
    (hf : ∀ (x : X) (v : E 1),
      ⟪D (f x) (mfderiv I I f x v), D (f x) (mfderiv I I f x v)⟫ =
        ⟪D x v, D x v⟫)
    (z w : A) : ‖emb (f (Sum.inl z)) - emb (f (Sum.inl w))‖ < 10 := by
  have hp := f.contMDiff.comp smγ
  have hd : Differentiable ℝ (emb ∘ (f ∘ γ)) :=
    (contMDiff_iff_contDiff.mp (smooth.comp hp)).differentiable (by simp)
  have bound (t : ℝ) : ‖deriv (emb ∘ (f ∘ γ)) t‖ ≤ 1 := by
    have e := hf (γ t) (mfderiv U I γ t (1 : ℝ))
    have v := vel (f ∘ γ) hp t
    rw [mfderiv_comp t (f.contMDiff.mdifferentiable (by simp) _) (smγ.mdifferentiable (by simp) _)] at v
    rw [v]
    rw [← vel γ smγ t, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
    have q : ‖deriv (emb ∘ γ) t‖ = 1 := speed t
    rw [q] at e
    exact le_of_sq_le_sq e.le (by norm_num)
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hd t) (fun t _ => bound t) (Set.mem_univ (Complex.arg (w : ℂ)))
      (Set.mem_univ (Complex.arg (z : ℂ)))
  simp only [Function.comp_apply, γarg, one_mul, Real.norm_eq_abs] at h
  refine lt_of_le_of_lt h ?_
  rw [abs_lt]
  constructor <;> linarith [Complex.neg_pi_lt_arg (w : ℂ), Complex.arg_le_pi (z : ℂ),
    Complex.neg_pi_lt_arg (z : ℂ), Complex.arg_le_pi (w : ℂ), Real.pi_lt_four]

-- Degree zero detects the component of each point.
open Limits HomologicalComplex
abbrev R := ModuleCat.of ℝ ℝ
abbrev T := TopCat.of X
abbrev S := TopCat.toSSet.obj T
abbrev vertex (x : X) := (TopCat.toSSetObj₀Equiv (X := T)).symm x
def pt (x : X) : R ⟶ (S.chainComplex R).homology 0 :=
  (S.chainComplex R).liftCycles (S.ιChainComplex (vertex x)) 0 (by simp) (by simp) ≫
    (S.chainComplex R).homologyπ 0

lemma pt_map (f : T ⟶ T) (x : X) : pt x ≫ (homology 0).map f = pt (f x) := by
  change pt x ≫ homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) R) 0 = _
  unfold pt
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, liftCycles_comp_cyclesMap]
  congr 2
  exact SSet.ι_chainComplexMap_f S S (TopCat.toSSet.map f) R (vertex x)
def tag : X → Bool := Sum.elim (fun _ => false) (fun _ => true)
def swap : Diff 1 X := ⟨Equiv.sumComm A A, ContMDiff.swap, ContMDiff.swap⟩

lemma pointEq (f : Diff 1 X) (h : pullback f = pullback swap) (x : X) :
    tag (f x) = tag (swap x) := by
  classical
  by_contra hn
  let i := SSet.π₀.mk (vertex (f x))
  let j := SSet.π₀.mk (vertex (swap x))
  have hij : i ≠ j := by
    intro he
    have hh : ZerothHomotopy.mk (f x) = ZerothHomotopy.mk (swap x) :=
      (TopCat.zerothHomotopyEquiv (X := T)).injective he
    have hj : Joined (f x) (swap x) := Quotient.exact hh
    have ht : Continuous tag := continuous_const.sumElim continuous_const
    obtain ⟨p⟩ := hj.map ht
    apply hn
    simpa using isPreconnected_univ.constant p.continuous.continuousOn
      (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval))
  let a : (S.chainComplex R).homology 0 ⟶ R := (S.homology₀Iso R).hom ≫
    Sigma.desc (fun k => if k = i then 𝟙 R else 0)
  have he := congrArg (fun m => pt x ≫ m) (congrFun (congrFun h 0) a)
  have aux (g : Diff 1 X) : pt x ≫ pullback g 0 a = pt (g x) ≫ a := by
    let u : T ⟶ T := TopCat.ofHom (⟨g, g.continuous⟩ : C(X,X))
    exact (Category.assoc (pt x) ((homology 0).map u) a).symm.trans
      (congrArg (fun m => m ≫ a) (pt_map u x))
  change pt x ≫ pullback f 0 a = pt x ≫ pullback swap 0 a at he
  rw [aux, aux] at he
  have hh (z : X) : pt z ≫ a = if SSet.π₀.mk (vertex z) = i then 𝟙 R else 0 := by
    unfold pt a
    erw [Category.assoc, ← Category.assoc ((S.chainComplex R).homologyπ 0),
      ← Category.assoc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom, Sigma.ι_desc]
  rw [hh, hh, if_pos rfl, if_neg (Ne.symm hij)] at he
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg (fun m : R ⟶ R => m (1 : ℝ)) he)

abbrev ident : Diff 1 X := Diffeomorph.refl I X ∞
def G : Set (Diff 1 X) := {ident, swap}

lemma isGroup : IsSubgroupOfDiff G := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro f hf
    rcases hf with rfl | hf
    · exact Or.inl rfl
    · change f = swap at hf
      subst f
      exact Or.inr rfl
  · intro f hf h hh
    change f = ident ∨ f = swap at hf
    change h = ident ∨ h = swap at hh
    rcases hf with rfl | rfl <;> rcases hh with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · left
      apply Diffeomorph.ext
      intro x
      cases x <;> rfl

lemma pre (f : Diff 1 X) (h : pullback f = pullback swap) (x : A) :
    ∃ z : A, f (Sum.inl z) = Sum.inr x := by
  obtain ⟨y, hy⟩ := f.surjective (Sum.inr x)
  cases y with
  | inl z => exact ⟨z, hy⟩
  | inr z =>
    have e := pointEq f h (Sum.inr z)
    change f (Sum.inr z) = Sum.inr x at hy
    rw [hy] at e
    exact Bool.noConfusion (show true = false from e)

-- The image would contain both endpoints of a diameter of the larger circle.
lemma impossible (f : Diff 1 X) (h : pullback f = pullback swap) (hp : Preserves g f) : False := by
  obtain ⟨z, hz⟩ := pre f h ⟨1, by simp⟩
  obtain ⟨w, hw⟩ := pre f h ⟨-1, by simp⟩
  have b := short f (fun x v => hp x v v) z w
  rw [hz, hw] at b
  change ‖(10 : ℝ) • (1 : ℂ) - (10 : ℝ) • (-1 : ℂ)‖ < 10 at b
  rw [← smul_sub, norm_smul, sub_neg_eq_add, one_add_one_eq_two] at b
  norm_num at b
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_346940.main := by
  refine ⟨1, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    g, G, isGroup, (Set.finite_singleton swap |>.insert ident).image _, ?_⟩
  rintro ⟨H, _, hp, he⟩
  have h : pullback swap ∈ pullback '' H := by
    rw [he]
    exact ⟨swap, Or.inr rfl, rfl⟩
  obtain ⟨f, hf, heq⟩ := h
  exact impossible f heq (hp f hf)
