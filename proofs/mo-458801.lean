import OMAStatements.S_mo_458801
import Mathlib

-- Problem: Dirichlet-to-Neumann map is analytic
-- Upstream: formal-conjectures statements/mo-458801.lean:0 (declaration OMA.S_mo_458801.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


-- part 1
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff

section Helpers
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

set_option maxHeartbeats 400000 in
lemma an_clm_comp {f : E → G →L[ℝ] H} {g : E → F →L[ℝ] G} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => (f y).comp (g y)) x := by
  have h := (ContinuousLinearMap.compL ℝ F G H).analyticAt_bilinear (f x, g x)
  exact h.comp₂ hf hg

set_option maxHeartbeats 400000 in
lemma an_clm_apply {f : E → G →L[ℝ] H} {g : E → G} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => (f y) (g y)) x := by
  have h := (ContinuousLinearMap.id ℝ (G →L[ℝ] H)).analyticAt_bilinear (f x, g x)
  exact h.comp₂ hf hg

end Helpers

section Abstract
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

/- compression of an operator to a closed subspace -/
set_option maxHeartbeats 400000 in
noncomputable def compr (V : Submodule ℝ L) [CompleteSpace V] (A : L →L[ℝ] L) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto ∘L A ∘L V.subtypeL

/- the Galerkin projection attached to an operator -/
set_option maxHeartbeats 400000 in
noncomputable def RR (V : Submodule ℝ L) [CompleteSpace V] (A : L →L[ℝ] L) : L →L[ℝ] L :=
  V.subtypeL ∘L Ring.inverse (compr V A) ∘L V.orthogonalProjectionOnto ∘L A

variable (V : Submodule ℝ L) [CompleteSpace V]

set_option maxHeartbeats 400000 in
lemma inner_proj (x : L) (v : L) (hv : v ∈ V) :
    inner ℝ ((V.orthogonalProjectionOnto x : V) : L) v = inner ℝ x v :=
  V.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨v, hv⟩ x

set_option maxHeartbeats 400000 in
lemma compr_analytic : AnalyticOnNhd ℝ (compr V) univ := by
  have : compr V = fun A => (((ContinuousLinearMap.compL ℝ V L V) V.orthogonalProjectionOnto).comp
      ((ContinuousLinearMap.compL ℝ V L L).flip V.subtypeL)) A := by
    ext A; rfl
  rw [this]
  exact fun A _ => ContinuousLinearMap.analyticAt _ A

set_option maxHeartbeats 400000 in
lemma RR_analytic {A : L →L[ℝ] L} (hA : IsUnit (compr V A)) : AnalyticAt ℝ (RR V) A := by
  have h1 : AnalyticAt ℝ (fun A => Ring.inverse (compr V A)) A := by
    have h0 : AnalyticAt ℝ (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (compr V A) :=
      @analyticAt_inverse ℝ _ (V →L[ℝ] V) _ _ _ hA.unit
    exact h0.comp (compr_analytic V A (mem_univ _))
  have h2 : AnalyticAt ℝ (fun A : L →L[ℝ] L => V.orthogonalProjectionOnto ∘L A) A := by
    exact ContinuousLinearMap.analyticAt ((ContinuousLinearMap.compL ℝ L L V) V.orthogonalProjectionOnto) A
  exact an_clm_comp (analyticAt_const (v := V.subtypeL)) (an_clm_comp h1 h2)

set_option maxHeartbeats 400000 in
lemma RR_mem (A : L →L[ℝ] L) (u : L) : RR V A u ∈ V := by
  simp [RR]

set_option maxHeartbeats 400000 in
lemma RR_orth {A : L →L[ℝ] L} (hA : IsUnit (compr V A)) (u v : L) (hv : v ∈ V) :
    inner ℝ (A (u - RR V A u)) v = 0 := by
  rw [← inner_proj V _ v hv]
  have : V.orthogonalProjectionOnto (A (u - RR V A u)) = 0 := by
    rw [map_sub, map_sub]
    have h : V.orthogonalProjectionOnto (A (RR V A u)) =
        (compr V A * Ring.inverse (compr V A)) (V.orthogonalProjectionOnto (A u)) := rfl
    rw [h, Ring.mul_inverse_cancel _ hA]; simp
  rw [this]; simp

set_option maxHeartbeats 400000 in
lemma RR_unique {A : L →L[ℝ] L} (hA : IsUnit (compr V A)) (u u' : L) (h : u - u' ∈ V)
    (ho : ∀ v ∈ V, inner ℝ (A u) v = 0) : u = u' - RR V A u' := by
  have h0 : V.orthogonalProjectionOnto (A u) = 0 := by
    apply Subtype.ext
    have h2 := inner_proj V (A u) _ (Submodule.coe_mem (V.orthogonalProjectionOnto (A u)))
    rw [ho _ (Submodule.coe_mem _)] at h2
    exact inner_self_eq_zero.mp h2
  have h1 : compr V A ⟨u - u', h⟩ = - V.orthogonalProjectionOnto (A u') := by
    have : compr V A ⟨u - u', h⟩ = V.orthogonalProjectionOnto (A (u - u')) := rfl
    rw [this, map_sub, map_sub, h0, zero_sub]
  have h2 : (⟨u - u', h⟩ : V) = - Ring.inverse (compr V A) (V.orthogonalProjectionOnto (A u')) := by
    have h3 := congrArg (fun w => (Ring.inverse (compr V A) : V →L[ℝ] V) w) h1
    beta_reduce at h3
    have h4 : (Ring.inverse (compr V A) : V →L[ℝ] V) (compr V A ⟨u - u', h⟩) =
      (Ring.inverse (compr V A) * compr V A : V →L[ℝ] V) ⟨u - u', h⟩ := rfl
    rw [h4, Ring.inverse_mul_cancel _ hA] at h3
    simpa using h3
  have h5 : u - u' = - RR V A u' := by
    have := congrArg (Subtype.val) h2
    simpa [RR] using this
  rw [sub_eq_add_neg, ← h5]; abel

set_option maxHeartbeats 400000 in
lemma compr_isUnit {A : L →L[ℝ] L} {c : ℝ} (hc : 0 < c)
    (h : ∀ v ∈ V, c * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) : IsUnit (compr V A) := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp (compr V A)
  have hB : IsCoercive B := by
    refine ⟨c, hc, fun u => ?_⟩
    have h1 : B u u = inner ℝ (A u) (u : L) := by
      change inner ℝ (compr V A u) u = _
      exact inner_proj V (A u) u u.2
    rw [h1]
    have := h u u.2
    simpa [pow_two, mul_assoc] using this
  have h2 : compr V A = (hB.continuousLinearEquivOfBilin : V →L[ℝ] V) := by
    ext1 v
    exact hB.unique_continuousLinearEquivOfBilin (fun w => rfl)
  rw [h2]
  exact ⟨ContinuousLinearEquiv.toUnit hB.continuousLinearEquivOfBilin, rfl⟩

end Abstract
end DN
end

-- part 2
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff

section Cm
variable {Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Classical in
/- restriction of a function to a set as a continuous map (zero if not continuous) -/
set_option maxHeartbeats 400000 in
noncomputable def cm (K : Set Z) (f : Z → Y) : C(↥K, Y) :=
  if h : ContinuousOn f K then ⟨K.restrict f, h.restrict⟩ else 0

set_option maxHeartbeats 400000 in
lemma cm_apply {K : Set Z} {f : Z → Y} (h : ContinuousOn f K) (z : K) : cm K f z = f z := by
  simp only [cm, h, dite_true]; rfl

set_option maxHeartbeats 400000 in
lemma cm_congr {K : Set Z} {f g : Z → Y} (h : EqOn f g K) : cm K f = cm K g := by
  by_cases hf : ContinuousOn f K
  · have hg : ContinuousOn g K := hf.congr (fun x hx => (h hx).symm)
    ext z; rw [cm_apply hf, cm_apply hg]; exact h z.2
  · have hg : ¬ ContinuousOn g K := fun hg => hf (hg.congr h)
    simp [cm, hf, hg]

/- swap the arguments -/
set_option maxHeartbeats 400000 in
noncomputable def swapC (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] (K : Set Z) [CompactSpace K] :
    C(↥K, S →L[ℝ] Y) →L[ℝ] (S →L[ℝ] C(↥K, Y)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (c : C(↥K, S →L[ℝ] Y)) (v : S) => (⟨fun z => c z v, by fun_prop⟩ : C(↥K, Y)))
      (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)) 1
    (by
      intro c v
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro z
      simp only [LinearMap.mk₂_apply, ContinuousMap.coe_mk]
      calc ‖c z v‖ ≤ ‖c z‖ * ‖v‖ := (c z).le_opNorm v
        _ ≤ 1 * ‖c‖ * ‖v‖ := by rw [one_mul]; gcongr; exact c.norm_coe_le_norm z)

set_option maxHeartbeats 400000 in
lemma swapC_apply (S : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] (K : Set Z) [CompactSpace K]
    (c : C(↥K, S →L[ℝ] Y)) (v : S) (z : K) : swapC S K c v z = c z v := rfl

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

set_option maxHeartbeats 400000 in
lemma curry_cont {O : Set S} {K : Set Z} [CompactSpace K] {F : S × Z → Y}
    (hF : ContinuousOn F (O ×ˢ K)) : ContinuousOn (fun s => cm K (fun z => F (s, z))) O := by
  rw [continuousOn_iff_continuous_restrict]
  let G : C(↥O × ↥K, Y) := ⟨fun p => F (p.1, p.2), by
    apply hF.comp_continuous (by fun_prop)
    intro x; exact ⟨x.1.2, x.2.2⟩⟩
  have h := G.curry.continuous
  convert h using 1
  ext s z
  have hc : ContinuousOn (fun z => F (s, z)) K :=
    hF.comp (by fun_prop) (fun z hz => ⟨s.2, hz⟩)
  simp only [Set.restrict_apply]
  rw [cm_apply hc]; rfl

set_option maxHeartbeats 400000 in
lemma curry_deriv {O : Set S} (hO : IsOpen O) {K : Set Z} [CompactSpace K] {F : S × Z → Y}
    {F' : S × Z → S →L[ℝ] Y} (hF : ContinuousOn F (O ×ˢ K)) (hF' : ContinuousOn F' (O ×ˢ K))
    (hd : ∀ s ∈ O, ∀ z ∈ K, HasFDerivAt (fun s => F (s, z)) (F' (s, z)) s) {s : S} (hs : s ∈ O) :
    HasFDerivAt (fun s => cm K (fun z => F (s, z))) (swapC S K (cm K (fun z => F' (s, z)))) s := by
  have hcF : ∀ s ∈ O, ContinuousOn (fun z => F (s, z)) K := fun s hs =>
    hF.comp (by fun_prop) (fun z hz => ⟨hs, hz⟩)
  have hcF' : ∀ s ∈ O, ContinuousOn (fun z => F' (s, z)) K := fun s hs =>
    hF'.comp (by fun_prop) (fun z hz => ⟨hs, hz⟩)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 := (curry_cont hF').continuousAt (hO.mem_nhds hs)
  rw [Metric.continuousAt_iff] at h1
  obtain ⟨δ, hδ, h1⟩ := h1 ε hε
  obtain ⟨δ', hδ', h2⟩ := Metric.isOpen_iff.mp hO s hs
  filter_upwards [Metric.ball_mem_nhds s (lt_min hδ hδ')] with x hx
  have hx1 : x ∈ Metric.ball s δ := Metric.ball_subset_ball (min_le_left _ _) hx
  have hx2 : x ∈ O := h2 (Metric.ball_subset_ball (min_le_right _ _) hx)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro z
  simp only [ContinuousMap.sub_apply, swapC_apply]
  rw [cm_apply (hcF x hx2), cm_apply (hcF s hs), cm_apply (hcF' s hs)]
  have := (convex_ball s (min δ δ')).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun s => F (s, z)) (f' := fun s => F' (s, z)) (φ := F' (s, z)) (C := ε) (x := s) (y := x)
    (fun y hy => (hd y (h2 (Metric.ball_subset_ball (min_le_right _ _) hy)) z z.2).hasFDerivWithinAt)
    (fun y hy => by
      have h3 := h1 (Metric.ball_subset_ball (min_le_left _ _) hy : y ∈ Metric.ball s δ)
      rw [dist_eq_norm] at h3
      have h4 := ContinuousMap.norm_coe_le_norm (cm K (fun z => F' (y, z)) - cm K (fun z => F' (s, z))) z
      rw [ContinuousMap.sub_apply, cm_apply (hcF' s hs),
        cm_apply (hcF' y (h2 (Metric.ball_subset_ball (min_le_right _ _) hy)))] at h4
      exact h4.trans h3.le)
    (Metric.mem_ball_self (lt_min hδ hδ')) hx
  exact this

set_option maxHeartbeats 400000 in
lemma partial_deriv {O : Set S} (hO : IsOpen O) {K : Set Z} {F : S × Z → Y}
    (hF : DifferentiableOn ℝ F (O ×ˢ K)) {s : S} (hs : s ∈ O) {z : Z} (hz : z ∈ K) :
    HasFDerivAt (fun s => F (s, z))
      ((fderivWithin ℝ F (O ×ˢ K) (s, z)).comp (ContinuousLinearMap.inl ℝ S Z)) s := by
  have hm : (s, z) ∈ O ×ˢ K := ⟨hs, hz⟩
  have h0 : DifferentiableWithinAt ℝ F (O ×ˢ K) (s, z) := hF (s, z) hm
  have h1 := h0.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun s : S => (s, z)) (ContinuousLinearMap.inl ℝ S Z) O s :=
    (hasFDerivAt_prodMk_left s z).hasFDerivWithinAt
  have hmt : MapsTo (fun s : S => (s, z)) O (O ×ˢ K) := fun x hx => mk_mem_prod hx hz
  have h3 := h1.comp s h2 hmt
  exact h3.hasFDerivAt (hO.mem_nhds hs)

set_option maxHeartbeats 400000 in
lemma curry_smooth_nat {O : Set S} (hO : IsOpen O) {K : Set Z} [CompactSpace K]
    (hK : UniqueDiffOn ℝ K) (n : ℕ) : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : S × Z → Y} (hF : ContDiffOn ℝ ∞ F (O ×ˢ K)),
    ContDiffOn ℝ n (fun s => cm K (fun z => F (s, z))) O := by
  induction n with
  | zero =>
    intro Y _ _ F hF
    exact contDiffOn_zero.mpr (curry_cont hF.continuousOn)
  | succ n ih =>
    intro Y _ _ F hF
    have hU : UniqueDiffOn ℝ (O ×ˢ K) := hO.uniqueDiffOn.prod hK
    let F' : S × Z → S →L[ℝ] Y := fun p =>
      (fderivWithin ℝ F (O ×ˢ K) p).comp (ContinuousLinearMap.inl ℝ S Z)
    have hF' : ContDiffOn ℝ ∞ F' (O ×ˢ K) := by
      have := hF.fderivWithin hU (m := ∞) (by simp)
      exact this.clm_comp contDiffOn_const
    have hd : ∀ s ∈ O, HasFDerivAt (fun s => cm K (fun z => F (s, z)))
        (swapC S K (cm K (fun z => F' (s, z)))) s := fun s hs =>
      curry_deriv hO hF.continuousOn hF'.continuousOn
        (fun s hs z hz => partial_deriv hO (hF.differentiableOn (by simp)) hs hz) hs
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ n (fun s => swapC S K (cm K (fun z => F' (s, z)))) O :=
by
      have h2 : ContDiff ℝ n (swapC (Y := Y) S K : C(↥K, S →L[ℝ] Y) → (S →L[ℝ] C(↥K, Y))) :=
        ContinuousLinearMap.contDiff _
      have h3 := ih hF'
      exact h2.comp_contDiffOn h3
    exact h1.congr (fun s hs => (hd s hs).fderiv)

set_option maxHeartbeats 400000 in
lemma curry_smooth {O : Set S} (hO : IsOpen O) {K : Set Z} [CompactSpace K]
    (hK : UniqueDiffOn ℝ K) {F : S × Z → Y} (hF : ContDiffOn ℝ ∞ F (O ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun s => cm K (fun z => F (s, z))) O :=
  contDiffOn_infty.mpr (fun n => curry_smooth_nat hO hK n hF)

end Cm

section Mul
variable {D : Type} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] {m : Measure D} [IsFiniteMeasure m]

open scoped ENNReal

/- multiplication by a continuous function on the square integrable functions -/
set_option maxHeartbeats 400000 in
noncomputable def Mul (m : Measure D) [IsFiniteMeasure m] : C(D, ℝ) →L[ℝ] (Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).holderL m ∞ 2 2).comp (ContinuousMap.toLp (E := ℝ) ∞ m ℝ)

set_option maxHeartbeats 400000 in
lemma Mul_coe (c : C(D, ℝ)) (f : Lp ℝ 2 m) : (Mul m c f : D → ℝ) =ᵐ[m] fun x => c x * f x := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (ContinuousMap.toLp (E := ℝ) ∞ m ℝ c) f
  have h2 := ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) m c
  filter_upwards [h1, h2] with x hx hx2
  change ((ContinuousLinearMap.lsmul ℝ ℝ).holder 2 (ContinuousMap.toLp (E := ℝ) ∞ m ℝ c) f) x = _
  rw [hx, hx2]; simp

/- continuous functions as square integrable functions -/
set_option maxHeartbeats 400000 in
noncomputable abbrev tL (m : Measure D) [IsFiniteMeasure m] : C(D, ℝ) →L[ℝ] Lp ℝ 2 m :=
  ContinuousMap.toLp (E := ℝ) 2 m ℝ

set_option maxHeartbeats 400000 in
lemma tL_coe (c : C(D, ℝ)) : (tL m c : D → ℝ) =ᵐ[m] c := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) m c

set_option maxHeartbeats 400000 in
lemma inner_L2 (f g : Lp ℝ 2 m) : inner ℝ f g = ∫ x, f x * g x ∂m := by
  rw [MeasureTheory.L2.inner_def]
  congr 1; ext x; simp [mul_comm]

set_option maxHeartbeats 400000 in
lemma inner_tL (f g : C(D, ℝ)) : inner ℝ (tL m f) (tL m g) = ∫ x, f x * g x ∂m := by
  rw [inner_L2]
  apply integral_congr_ae
  filter_upwards [tL_coe f, tL_coe g] with x h1 h2
  rw [h1, h2]

set_option maxHeartbeats 400000 in
lemma inner_tL_right (f : Lp ℝ 2 m) (g : C(D, ℝ)) : inner ℝ f (tL m g) = ∫ x, f x * g x ∂m := by
  rw [inner_L2]
  apply integral_congr_ae
  filter_upwards [tL_coe g] with x h1
  rw [h1]

set_option maxHeartbeats 400000 in
lemma Mul_tL (c f : C(D, ℝ)) : Mul m c (tL m f) = tL m (c * f) := by
  apply Lp.ext
  filter_upwards [Mul_coe c (tL m f), tL_coe f, tL_coe (c * f)] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

end Mul

section Ent
variable {κ : Type} [Fintype κ] [DecidableEq κ] {β : κ → Type} [∀ q, NormedAddCommGroup (β q)] [∀ q, InnerProductSpace ℝ (β q)]
  [∀ q, CompleteSpace (β q)]

/- matrix entries of operators on a finite Hilbert sum -/
set_option maxHeartbeats 400000 in
noncomputable def ent (p q : κ) : (β p →L[ℝ] β q) →L[ℝ] (PiLp 2 β →L[ℝ] PiLp 2 β) :=
  let P : PiLp 2 β →L[ℝ] β p := PiLp.proj 2 β p
  let Q : PiLp 2 β →L[ℝ] β q := PiLp.proj 2 β q
  let Q' : β q →L[ℝ] PiLp 2 β := ContinuousLinearMap.adjoint Q
  let R : (β p →L[ℝ] β q) →L[ℝ] (PiLp 2 β →L[ℝ] β q) :=
    (ContinuousLinearMap.compL ℝ (PiLp 2 β) (β p) (β q)).flip P
  let T : (PiLp 2 β →L[ℝ] β q) →L[ℝ] (PiLp 2 β →L[ℝ] PiLp 2 β) :=
    ContinuousLinearMap.compL ℝ (PiLp 2 β) (β q) (PiLp 2 β) Q'
  T.comp R

set_option maxHeartbeats 400000 in
lemma inner_ent (p q : κ) (T : β p →L[ℝ] β q) (u v : PiLp 2 β) :
    inner ℝ (ent p q T u) v = inner ℝ (T (u p)) (v q) := by
  have h := ContinuousLinearMap.adjoint_inner_left (PiLp.proj 2 β q : PiLp 2 β →L[ℝ] β q) v (T (u p))
  exact h

end Ent
end DN
end

-- part 4
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section LP
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 400000 in
lemma lint_scale (q : X) {t : ℝ} (ht : 0 < t) {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (q + t • (x - q)) ∂μ = ENNReal.ofReal ((t ^ Module.finrank ℝ X)⁻¹) * ∫⁻ x, F x ∂μ := by
  have h1 : ∫⁻ x, F (q + t • (x - q)) ∂μ = ∫⁻ x, F (q + t • x) ∂μ :=
    lintegral_sub_right_eq_self (fun x => F (q + t • x)) q
  have h2 : ∫⁻ x, F (q + t • x) ∂μ = ∫⁻ x, F (q + x) ∂(Measure.map (t • ·) μ) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
  rw [h1, h2, Measure.map_addHaar_smul μ ht.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self F q, abs_of_pos (by positivity)]
  rfl

set_option maxHeartbeats 400000 in
lemma lp_point {K : Set X} (hc : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {q : X} {l D ε : ℝ}
    (hl : 0 < l) (hε : 0 < ε) (hD : ∀ x ∈ K, ‖x - q‖ ≤ D)
    {f : X → ℝ} (hf : ContDiffOn ℝ 1 f K) {x : X} (hx : x ∈ K) {t0 : ℝ} (ht0 : t0 ∈ Icc l 1)
    (hxt : q + t0 • (x - q) ∈ K) :
    f x ^ 2 ≤ f (q + t0 • (x - q)) ^ 2 + ∫ t in t0..1,
      (ε * f (q + t • (x - q)) ^ 2 + ε⁻¹ * D ^ 2 * ‖fderivWithin ℝ f K (q + t • (x - q))‖ ^ 2) ∧
    ContinuousOn (fun t : ℝ => (ε * f (q + t • (x - q)) ^ 2 +
      ε⁻¹ * D ^ 2 * ‖fderivWithin ℝ f K (q + t • (x - q))‖ ^ 2)) (Icc t0 1) ∧
    ∀ t ∈ Icc t0 1, q + t • (x - q) ∈ K := by
  have hS : ∀ t ∈ Icc t0 1, q + t • (x - q) ∈ K := by
    intro t ht
    rcases eq_or_lt_of_le ht0.2 with h1 | h1
    · have : t = 1 := le_antisymm ht.2 (h1 ▸ ht.1)
      subst this; simpa using hx
    · have h2 : 0 < 1 - t0 := by linarith
      have := hc hxt hx (a := (1 - t) / (1 - t0)) (b := (t - t0) / (1 - t0))
        (div_nonneg (by linarith [ht.2]) h2.le) (div_nonneg (by linarith [ht.1]) h2.le)
        (by field_simp; ring)
      convert this using 1
      have h3 : (1 - t) / (1 - t0) * t0 + (t - t0) / (1 - t0) = t := by field_simp; ring
      have h4 : (1 - t) / (1 - t0) + (t - t0) / (1 - t0) = 1 := by field_simp; ring
      calc q + t • (x - q) = ((1 - t) / (1 - t0) + (t - t0) / (1 - t0)) • q +
            ((1 - t) / (1 - t0) * t0 + (t - t0) / (1 - t0)) • (x - q) := by rw [h3, h4, one_smul]
        _ = _ := by module
  have hSc : Continuous (fun t : ℝ => q + t • (x - q)) := by fun_prop
  have hfd := hf.continuousOn_fderivWithin hU le_rfl
  have hcont : ContinuousOn (fun t : ℝ => (ε * f (q + t • (x - q)) ^ 2 +
      ε⁻¹ * D ^ 2 * ‖fderivWithin ℝ f K (q + t • (x - q))‖ ^ 2)) (Icc t0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => f (q + t • (x - q))) (Icc t0 1) :=
      hf.continuousOn.comp hSc.continuousOn hS
    have h2 : ContinuousOn (fun t : ℝ => fderivWithin ℝ f K (q + t • (x - q))) (Icc t0 1) :=
      hfd.comp hSc.continuousOn hS
    exact (continuousOn_const.mul (h1.pow 2)).add (continuousOn_const.mul (h2.norm.pow 2))
  refine ⟨?_, hcont, hS⟩
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a := t0) (b := 1)
    (g := fun t => f (q + t • (x - q)) ^ 2)
    (g' := fun t => 2 * f (q + t • (x - q)) * fderivWithin ℝ f K (q + t • (x - q)) (x - q))
    (φ := fun t : ℝ => (ε * f (q + t • (x - q)) ^ 2 +
      ε⁻¹ * D ^ 2 * ‖fderivWithin ℝ f K (q + t • (x - q))‖ ^ 2)) ht0.2
    (by
      have h1 : ContinuousOn (fun t : ℝ => f (q + t • (x - q))) (Icc t0 1) :=
        hf.continuousOn.comp hSc.continuousOn hS
      exact h1.pow 2)
    (by
      intro t ht
      have h1 : HasFDerivWithinAt f (fderivWithin ℝ f K (q + t • (x - q))) K (q + t • (x - q)) :=
        (hf.differentiableOn one_ne_zero _ (hS t (Ioo_subset_Icc_self ht))).hasFDerivWithinAt
      have h2 : HasDerivWithinAt (fun t : ℝ => q + t • (x - q)) (x - q) (Icc t0 1) t := by
        have := ((hasDerivAt_id t).smul_const (x - q)).const_add q
        simpa using this.hasDerivWithinAt
      have h3 := h1.comp_hasDerivWithinAt t h2 hS
      have h4 : HasDerivAt (fun t : ℝ => f (q + t • (x - q)))
          (fderivWithin ℝ f K (q + t • (x - q)) (x - q)) t :=
        h3.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have h5 := h4.pow 2
      have h6 := h5.hasDerivWithinAt (s := Ioi t)
      refine h6.congr_deriv ?_
      simp)
    (hcont.integrableOn_Icc)
    (by
      intro t ht
      have hab : fderivWithin ℝ f K (q + t • (x - q)) (x - q) ≤
          ‖fderivWithin ℝ f K (q + t • (x - q))‖ * D := by
        refine (le_abs_self _).trans (((fderivWithin ℝ f K (q + t • (x - q))).le_opNorm _).trans ?_)
        gcongr; exact hD x hx
      have hab' : |fderivWithin ℝ f K (q + t • (x - q)) (x - q)| ≤
          ‖fderivWithin ℝ f K (q + t • (x - q))‖ * D := by
        refine (((fderivWithin ℝ f K (q + t • (x - q))).le_opNorm _).trans ?_)
        gcongr; exact hD x hx
      set a := f (q + t • (x - q))
      set b := fderivWithin ℝ f K (q + t • (x - q)) (x - q)
      set c := ‖fderivWithin ℝ f K (q + t • (x - q))‖
      have h6 : b ^ 2 ≤ (c * D) ^ 2 := sq_le_sq' (by linarith [abs_le.mp hab']) hab
      have h7 : 2 * a * b ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := by
        have : ε * a ^ 2 + ε⁻¹ * b ^ 2 - 2 * a * b = ε * (a - ε⁻¹ * b) ^ 2 := by
          field_simp; ring
        nlinarith [mul_nonneg hε.le (sq_nonneg (a - ε⁻¹ * b))]
      have h8 : ε⁻¹ * b ^ 2 ≤ ε⁻¹ * (c * D) ^ 2 := by gcongr
      calc 2 * a * b ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := h7
        _ ≤ ε * a ^ 2 + ε⁻¹ * (c * D) ^ 2 := by linarith
        _ = _ := by ring)
  simp only [one_smul, add_sub_cancel] at key
  linarith

set_option maxHeartbeats 400000 in
lemma LP {K : Set X} (hK : IsCompact K) (hc : Convex ℝ K) (hU : UniqueDiffOn ℝ K) (q : X) {l : ℝ}
    (hl : 0 < l) (hl1 : l < 1) : ∃ C : ℝ, 0 < C ∧ ∀ f : X → ℝ, ContDiffOn ℝ 1 f K →
      ∀ N : Set X, MeasurableSet N → (∀ x ∈ K, q + l • (x - q) ∈ K → q + l • (x - q) ∈ N) →
      (∀ x ∈ K, ∃ t ∈ Icc l 1, q + t • (x - q) ∈ K ∧ (t = l ∨ f (q + t • (x - q)) = 0)) →
      ∫ x in K, f x ^ 2 ∂μ ≤ C * (∫ x in K ∩ N, f x ^ 2 ∂μ + ∫ x in K, ‖fderivWithin ℝ f K x‖ ^ 2 ∂μ) := by
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 < D ∧ ∀ x ∈ K, ‖x - q‖ ≤ D := by
    obtain ⟨D, hD⟩ := (hK.isBounded.subset_closedBall q)
    exact ⟨max D 1, by positivity, fun x hx => (mem_closedBall_iff_norm.mp (hD hx)).trans (le_max_left _ _)⟩
  set n := Module.finrank ℝ X
  set ε : ℝ := l ^ n / 2 with hεd
  have hε : 0 < ε := by positivity
  refine ⟨2 * (l ^ n)⁻¹ + 2 * (l ^ n)⁻¹ * (ε⁻¹ * D ^ 2), by positivity, ?_⟩
  intro f hf N hN hKN hz
  have hfd := hf.continuousOn_fderivWithin hU le_rfl
  let hh : X → ℝ := fun y => ε * f y ^ 2 + ε⁻¹ * D ^ 2 * ‖fderivWithin ℝ f K y‖ ^ 2
  have hhc : ContinuousOn hh K := by
    exact (continuousOn_const.mul (hf.continuousOn.pow 2)).add (continuousOn_const.mul (hfd.norm.pow 2))
  have hh0 : ∀ y, 0 ≤ hh y := fun y => by positivity
  let H : X → ℝ≥0∞ := K.indicator (fun y => ENNReal.ofReal (hh y))
  let A : X → ℝ≥0∞ := (K ∩ N).indicator (fun y => ENNReal.ofReal (f y ^ 2))
  have hKm := hK.measurableSet
  have mInd : ∀ {g : X → ℝ}, ContinuousOn g K → Measurable (K.indicator (fun y => ENNReal.ofReal (g y))) := by
    intro g hg
    have h1 : ContinuousOn (fun y => ENNReal.ofReal (g y)) K := ENNReal.continuous_ofReal.comp_continuousOn hg
    classical
    have h2 := h1.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const hKm
    have h3 : K.indicator (fun y => ENNReal.ofReal (g y)) =
        K.piecewise (fun y => ENNReal.ofReal (g y)) (fun _ => 0) := by
      ext y; simp only [Set.indicator, Set.piecewise]
    rw [h3]; exact h2
  have hHm : Measurable H := mInd hhc
  have hAm : Measurable A := by
    have : A = N.indicator (K.indicator (fun y => ENNReal.ofReal (f y ^ 2))) := by
      rw [Set.indicator_indicator, inter_comm]
    rw [this]
    exact (mInd (hf.continuousOn.pow 2)).indicator hN
  have pt : ∀ x ∈ K, ENNReal.ofReal (f x ^ 2) ≤ A (q + l • (x - q)) +
      ∫⁻ t in Icc l 1, H (q + t • (x - q)) := by
    intro x hx
    obtain ⟨t0, ht0, hxt, hor⟩ := hz x hx
    obtain ⟨h1, h2, h3⟩ := lp_point hc hU hl hε hD hf hx ht0 hxt
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    refine (ENNReal.ofReal_add_le).trans ?_
    refine add_le_add ?_ ?_
    · rcases hor with rfl | h0
      · have : q + t0 • (x - q) ∈ K ∩ N := ⟨hxt, hKN x hx hxt⟩
        change _ ≤ A _
        have h5 : A (q + t0 • (x - q)) = ENNReal.ofReal (f (q + t0 • (x - q)) ^ 2) :=
          Set.indicator_of_mem this _
        rw [h5]
      · simp [h0]
    · rw [intervalIntegral.integral_of_le ht0.2, ofReal_integral_eq_lintegral_ofReal
        (h2.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ (fun t => hh0 _))]
      calc ∫⁻ t in Ioc t0 1, ENNReal.ofReal (hh (q + t • (x - q)))
          = ∫⁻ t in Ioc t0 1, H (q + t • (x - q)) := by
            apply setLIntegral_congr_fun measurableSet_Ioc
            intro t ht
            simp only [H, Set.indicator_of_mem (h3 t (Ioc_subset_Icc_self ht))]
        _ ≤ _ := lintegral_mono_set (fun t (ht : t ∈ Ioc t0 1) => (⟨ht0.1.trans ht.1.le, ht.2⟩ : t ∈ Icc l 1))
  have main : ∫⁻ x in K, ENNReal.ofReal (f x ^ 2) ∂μ ≤
      ENNReal.ofReal ((l ^ n)⁻¹) * ∫⁻ x, A x ∂μ + ENNReal.ofReal ((l ^ n)⁻¹) * ∫⁻ x, H x ∂μ := by
    calc ∫⁻ x in K, ENNReal.ofReal (f x ^ 2) ∂μ
        ≤ ∫⁻ x in K, (A (q + l • (x - q)) + ∫⁻ t in Icc l 1, H (q + t • (x - q))) ∂μ :=
          setLIntegral_mono' hKm pt
      _ ≤ ∫⁻ x, (A (q + l • (x - q)) + ∫⁻ t in Icc l 1, H (q + t • (x - q))) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, A (q + l • (x - q)) ∂μ + ∫⁻ x, (∫⁻ t in Icc l 1, H (q + t • (x - q))) ∂μ :=
          lintegral_add_left (hAm.comp (by fun_prop)) _
      _ ≤ _ := by
        refine add_le_add (lint_scale μ q hl hAm).le ?_
        rw [lintegral_lintegral_swap (by
          apply Measurable.aemeasurable
          exact hHm.comp (by fun_prop))]
        calc ∫⁻ t in Icc l 1, (∫⁻ x, H (q + t • (x - q)) ∂μ)
            ≤ ∫⁻ t in Icc l 1, ENNReal.ofReal ((l ^ n)⁻¹) * ∫⁻ x, H x ∂μ := by
              apply setLIntegral_mono' measurableSet_Icc
              intro t ht
              rw [lint_scale μ q (hl.trans_le ht.1) hHm]
              gcongr
              exact ht.1
          _ = (ENNReal.ofReal ((l ^ n)⁻¹) * ∫⁻ x, H x ∂μ) * volume (Icc l 1) := by
              rw [setLIntegral_const]
          _ ≤ _ := by
              rw [Real.volume_Icc]
              refine (mul_le_mul_right (?_ : ENNReal.ofReal (1 - l) ≤ 1) _).trans (mul_one _).le
              rw [ENNReal.ofReal_le_one]; linarith
  have i1 : IntegrableOn (fun x => f x ^ 2) K μ := (hf.continuousOn.pow 2).integrableOn_compact hK
  have i2 : IntegrableOn (fun x => ‖fderivWithin ℝ f K x‖ ^ 2) K μ :=
    (hfd.norm.pow 2).integrableOn_compact hK
  have i3 : IntegrableOn hh K μ := hhc.integrableOn_compact hK
  rw [lintegral_indicator (hKm.inter hN), lintegral_indicator hKm,
    ← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ (fun x => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal (i1.mono_set inter_subset_left) (ae_of_all _ (fun x => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ hh0),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (integral_nonneg (fun x => sq_nonneg _)))
      (mul_nonneg (by positivity) (integral_nonneg hh0)),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by positivity) (integral_nonneg (fun x => sq_nonneg _)))
      (mul_nonneg (by positivity) (integral_nonneg hh0)))] at main
  have e3 : ∫ x in K, hh x ∂μ = ε * ∫ x in K, f x ^ 2 ∂μ +
      ε⁻¹ * D ^ 2 * ∫ x in K, ‖fderivWithin ℝ f K x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
  rw [e3] at main
  have p1 : 0 ≤ ∫ x in K ∩ N, f x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have p2 : 0 ≤ ∫ x in K, ‖fderivWithin ℝ f K x‖ ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have h9 : (l ^ n)⁻¹ * (ε * ∫ x in K, f x ^ 2 ∂μ) = (∫ x in K, f x ^ 2 ∂μ) / 2 := by
    rw [hεd]; field_simp
  set a := ∫ x in K, f x ^ 2 ∂μ
  set b := ∫ x in K ∩ N, f x ^ 2 ∂μ
  set c := ∫ x in K, ‖fderivWithin ℝ f K x‖ ^ 2 ∂μ
  have h10 : a ≤ 2 * (l ^ n)⁻¹ * b + 2 * (l ^ n)⁻¹ * (ε⁻¹ * D ^ 2) * c := by linarith
  have h11 : 0 ≤ (l ^ n)⁻¹ * (ε⁻¹ * D ^ 2) * b := by positivity
  have h12 : 0 ≤ (l ^ n)⁻¹ * c := by positivity
  nlinarith

end LP
end DN
end

-- part 5
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Phi
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/- sliding map -/
set_option maxHeartbeats 400000 in
def Ph (χ : X → ℝ) (v z : X) : X := z + χ z • v

set_option maxHeartbeats 400000 in
noncomputable def dPh (χ : X → ℝ) (v z : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X + (fderiv ℝ χ z).smulRight v

set_option maxHeartbeats 400000 in
noncomputable def iPh (χ : X → ℝ) (v z : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (1 + fderiv ℝ χ z v)⁻¹ • (fderiv ℝ χ z).smulRight v

set_option maxHeartbeats 400000 in
lemma dPh_iPh {χ : X → ℝ} {v z : X} (h : 1 + fderiv ℝ χ z v ≠ 0) (x : X) :
    dPh χ v z (iPh χ v z x) = x := by
  simp only [dPh, iPh, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    map_sub, map_smul, smul_eq_mul]
  have : (1 + fderiv ℝ χ z v)⁻¹ * (1 + fderiv ℝ χ z v) = 1 := inv_mul_cancel₀ h
  generalize (1 + (fderiv ℝ χ z) v)⁻¹ = c at *
  generalize (fderiv ℝ χ z) v = b at *
  generalize (fderiv ℝ χ z) x = a at *
  trans x + (a * (1 - c * (1 + b))) • v
  · module
  · rw [this]; simp

set_option maxHeartbeats 400000 in
lemma iPh_dPh {χ : X → ℝ} {v z : X} (h : 1 + fderiv ℝ χ z v ≠ 0) (x : X) :
    iPh χ v z (dPh χ v z x) = x := by
  simp only [dPh, iPh, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul]
  have : (1 + fderiv ℝ χ z v)⁻¹ * (1 + fderiv ℝ χ z v) = 1 := inv_mul_cancel₀ h
  generalize (1 + (fderiv ℝ χ z) v)⁻¹ = c at *
  generalize (fderiv ℝ χ z) v = b at *
  generalize (fderiv ℝ χ z) x = a at *
  trans x + (a * (1 - c * (1 + b))) • v
  · module
  · rw [this]; simp

set_option maxHeartbeats 400000 in
lemma det_dPh (χ : X → ℝ) (v z : X) : (dPh χ v z).det = 1 + fderiv ℝ χ z v := by
  have h := LinearMap.transvection.det (f := (fderiv ℝ χ z : X →ₗ[ℝ] ℝ)) (v := v)
  exact h

set_option maxHeartbeats 400000 in
lemma hasFDerivAt_Ph {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (v z : X) :
    HasFDerivAt (Ph χ v) (dPh χ v z) z := by
  have h1 : HasFDerivAt χ (fderiv ℝ χ z) z := (hχ.differentiable (by simp) z).hasFDerivAt
  exact (hasFDerivAt_id z).add (h1.smul_const v)

set_option maxHeartbeats 400000 in
lemma contDiff_Ph {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : X) : ContDiff ℝ ∞ (Ph χ v) :=
  contDiff_id.add (hχ.smul contDiff_const)

set_option maxHeartbeats 400000 in
lemma abs_dchi {χ : X → ℝ} {C : ℝ≥0} (hC : LipschitzWith C χ) {v : X} (hv : C * ‖v‖ ≤ 1 / 2) (z : X) :
    |fderiv ℝ χ z v| ≤ 1 / 2 := by
  refine ((fderiv ℝ χ z).le_opNorm v).trans (le_trans ?_ hv)
  gcongr
  exact norm_fderiv_le_of_lipschitz ℝ hC

set_option maxHeartbeats 400000 in
lemma Ph_diffeo [CompleteSpace X] {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) {C : ℝ≥0} (hC : LipschitzWith C χ) {v : X}
    (hv : C * ‖v‖ ≤ 1 / 2) : ∃ Ψ : X → X, ContDiff ℝ ∞ Ψ ∧ (∀ z, Ph χ v (Ψ z) = z) ∧ ∀ z, Ψ (Ph χ v z) = z := by
  have hap : ApproximatesLinearOn (Ph χ v) ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) : X →L[ℝ] X) univ (1/2 : ℝ≥0) := by
    intro x _ y _
    have h1 : Ph χ v x - Ph χ v y - ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) : X →L[ℝ] X) (x - y) =
      (χ x - χ y) • v := by simp [Ph, sub_smul]; abel
    rw [h1, norm_smul]
    have h2 : ‖χ x - χ y‖ ≤ C * ‖x - y‖ := by
      have := hC.dist_le_mul x y; rwa [dist_eq_norm, dist_eq_norm] at this
    calc ‖χ x - χ y‖ * ‖v‖ ≤ (C * ‖x - y‖) * ‖v‖ := by gcongr
      _ = (C * ‖v‖) * ‖x - y‖ := by ring
      _ ≤ (1/2) * ‖x - y‖ := by gcongr
      _ = _ := by simp
  have hs : Subsingleton X ∨ (1/2 : ℝ≥0) < ‖(((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X).symm : X ≃L[ℝ] X) : X →L[ℝ] X)‖₊⁻¹ := by
    by_cases hX : Subsingleton X
    · exact Or.inl hX
    · right
      have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hX
      have h1 : ‖(((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X).symm : X ≃L[ℝ] X) : X →L[ℝ] X)‖₊ = 1 := by
        apply NNReal.eq
        simpa using ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := X)
      rw [h1]; norm_num
  let Θ := hap.toHomeomorph (Ph χ v) hs
  have hΘ : ∀ z, Θ z = Ph χ v z := fun z => rfl
  refine ⟨Θ.symm, ?_, fun z => Θ.apply_symm_apply z, fun z => Θ.symm_apply_apply z⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  have hd : ∀ y, 1 + fderiv ℝ χ y v ≠ 0 := by
    intro y; have := abs_le.mp (abs_dchi hC hv y); linarith [this.1]
  let f0 : X ≃L[ℝ] X := ContinuousLinearEquiv.equivOfInverse (dPh χ v (Θ.symm z)) (iPh χ v (Θ.symm z))
    (fun x => iPh_dPh (hd _) x) (fun x => dPh_iPh (hd _) x)
  have h := Θ.toOpenPartialHomeomorph.contDiffAt_symm (𝕜 := ℝ) (n := ∞) (f₀' := f0) (a := z) (by simp)
    (hasFDerivAt_Ph hχ v (Θ.symm z)) ((contDiff_Ph hχ v).contDiffAt)
  exact h

end Phi
end DN
end

-- part 6
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Geo
variable {k : ℕ}

/- model space of a chart -/
set_option maxHeartbeats 400000 in
abbrev XX (k : ℕ) := ℝ × (Fin k → ℝ)

set_option maxHeartbeats 400000 in
instance instHaarXX : (volume : Measure (XX k)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))).IsAddHaarMeasure

/- basis -/
set_option maxHeartbeats 400000 in
def ee : Fin (k+1) → XX k := Fin.cases (1, 0) (fun j => (0, Pi.single j 1))
/- coordinates -/
set_option maxHeartbeats 400000 in
noncomputable def co : Fin (k+1) → (XX k →L[ℝ] ℝ) :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ))
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)))

set_option maxHeartbeats 400000 in
@[simp] lemma ee_zero : (ee 0 : XX k) = (1, 0) := rfl
@[simp] lemma ee_succ (j : Fin k) : (ee j.succ : XX k) = (0, Pi.single j 1) := rfl
@[simp] lemma co_zero (x : XX k) : co 0 x = x.1 := rfl
@[simp] lemma co_succ (j : Fin k) (x : XX k) : co j.succ x = x.2 j := rfl

set_option maxHeartbeats 400000 in
lemma sum_co (x : XX k) : ∑ i, co i x • (ee i : XX k) = x := by
  rw [Fin.sum_univ_succ]
  ext j
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

set_option maxHeartbeats 400000 in
lemma clm_co (L : XX k →L[ℝ] ℝ) (x : XX k) : L x = ∑ i, co i x * L (ee i) := by
  conv_lhs => rw [← sum_co x]
  simp

/- half box -/
set_option maxHeartbeats 400000 in
def Kb (za : XX k) (R : ℝ) : Set (XX k) := Metric.closedBall za R ∩ {z | 0 ≤ z.1}

set_option maxHeartbeats 400000 in
lemma Kb_compact (za : XX k) (R : ℝ) : IsCompact (Kb za R) :=
  (isCompact_closedBall za R).inter_right (isClosed_le continuous_const continuous_fst)

set_option maxHeartbeats 400000 in
lemma Kb_convex (za : XX k) (R : ℝ) : Convex ℝ (Kb za R) :=
  (convex_closedBall za R).inter (convex_halfSpace_ge (LinearMap.isLinear (LinearMap.fst ℝ ℝ (Fin k → ℝ))) 0)

set_option maxHeartbeats 400000 in
lemma Kb_int {za : XX k} {R : ℝ} (hz : 0 ≤ za.1) (hR : 0 < R) : (interior (Kb za R)).Nonempty := by
  refine ⟨(za.1 + R/2, za.2), ?_⟩
  rw [mem_interior]
  refine ⟨Metric.ball za R ∩ {z | 0 < z.1}, ?_, Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_fst), ?_⟩
  · exact fun z hz => ⟨Metric.ball_subset_closedBall hz.1, (show (0:ℝ) < z.1 from hz.2).le⟩
  · refine ⟨?_, by simp; linarith⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    simp [abs_of_pos hR]; linarith

set_option maxHeartbeats 400000 in
lemma Kb_uniq {za : XX k} {R : ℝ} (hz : 0 ≤ za.1) (hR : 0 < R) : UniqueDiffOn ℝ (Kb za R) :=
  uniqueDiffOn_convex (Kb_convex za R) (Kb_int hz hR)

/- cutoff data -/
structure Cut (za : XX k) (R : ℝ) (χ : XX k → ℝ) (C : ℝ≥0) : Prop where
  smooth : ContDiff ℝ ∞ χ
  lip : LipschitzWith C χ
  supp : ∀ z, χ z ≠ 0 → z ∈ Metric.closedBall za (R/2)
  one : ∀ z ∈ Metric.closedBall za (R/4), χ z = 1
  nonneg : ∀ z, 0 ≤ χ z
  le_one : ∀ z, χ z ≤ 1

set_option maxHeartbeats 400000 in
lemma exists_cut (za : XX k) {R : ℝ} (hR : 0 < R) : ∃ χ C, Cut za R χ C := by
  let b : ContDiffBump za := ⟨R/4, R/2, by linarith, by linarith⟩
  have hs : ContDiff ℝ ∞ (b : XX k → ℝ) := b.contDiff
  obtain ⟨C, hC⟩ := hs.lipschitzWith_of_hasCompactSupport b.hasCompactSupport (by simp)
  refine ⟨b, C, hs, hC, ?_, fun z hz => b.one_of_mem_closedBall hz, fun z => b.nonneg, fun z => b.le_one⟩
  intro z hz
  have : z ∈ Function.support b := hz
  rw [b.support_eq] at this
  exact Metric.ball_subset_closedBall this

/- admissible shifts -/
set_option maxHeartbeats 400000 in
def Adm (R : ℝ) (C : ℝ≥0) (s : Fin k → ℝ) : Prop := C * ‖s‖ ≤ 1/2 ∧ ‖s‖ ≤ R/4

set_option maxHeartbeats 400000 in
lemma norm_zs (s : Fin k → ℝ) : ‖((0, s) : XX k)‖ = ‖s‖ := by
  rw [Prod.norm_def]; simp

variable {za : XX k} {R : ℝ} {χ : XX k → ℝ} {C : ℝ≥0}

set_option maxHeartbeats 400000 in
lemma Ph_fst (s : Fin k → ℝ) (z : XX k) : (Ph χ (0, s) z).1 = z.1 := by simp [Ph]

set_option maxHeartbeats 400000 in
lemma Ph_near (h : Cut za R χ C) {s : Fin k → ℝ} (hs : Adm R C s) {z : XX k} (hz : χ z ≠ 0) :
    Ph χ (0, s) z ∈ Metric.closedBall za (3*R/4) := by
  have h1 := h.supp z hz
  rw [mem_closedBall_iff_norm] at *
  have h2 : ‖χ z • ((0, s) : XX k)‖ ≤ R/4 := by
    rw [norm_smul, norm_zs, Real.norm_eq_abs, abs_of_nonneg (h.nonneg z)]
    calc χ z * ‖s‖ ≤ 1 * ‖s‖ := by gcongr; exact h.le_one z
      _ ≤ R/4 := by linarith [hs.2]
  calc ‖Ph χ (0, s) z - za‖ = ‖(z - za) + χ z • ((0, s) : XX k)‖ := by simp only [Ph]; congr 1; abel
    _ ≤ R/2 + R/4 := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

set_option maxHeartbeats 400000 in
lemma Ph_off {s : Fin k → ℝ} {z : XX k} (hz : χ z = 0) : Ph χ (0, s) z = z := by simp [Ph, hz]

set_option maxHeartbeats 400000 in
lemma Ph_maps (h : Cut za R χ C) (hR : 0 < R) {s : Fin k → ℝ} (hs : Adm R C s) {z : XX k} (hz : z ∈ Kb za R) :
    Ph χ (0, s) z ∈ Kb za R := by
  by_cases h0 : χ z = 0
  · rwa [Ph_off h0]
  · refine ⟨Metric.closedBall_subset_closedBall (by linarith) (Ph_near h hs h0), ?_⟩
    change 0 ≤ (Ph χ (0, s) z).1
    rw [Ph_fst]; exact hz.2

set_option maxHeartbeats 400000 in
lemma Ph_maps' (h : Cut za R χ C) (hR : 0 < R) {s : Fin k → ℝ} {z : XX k}
    (hz : Ph χ (0, s) z ∈ Kb za R) : z ∈ Kb za R := by
  by_cases h0 : χ z = 0
  · rwa [Ph_off h0] at hz
  · refine ⟨Metric.closedBall_subset_closedBall (by linarith) (h.supp z h0), ?_⟩
    have := hz.2
    change 0 ≤ (Ph χ (0, s) z).1 at this
    rwa [Ph_fst] at this

/- jacobian -/
set_option maxHeartbeats 400000 in
noncomputable def jac (χ : XX k → ℝ) (s : Fin k → ℝ) (z : XX k) : ℝ := 1 + fderiv ℝ χ z (0, s)

set_option maxHeartbeats 400000 in
lemma jac_bd (h : Cut za R χ C) {s : Fin k → ℝ} (hs : Adm R C s) (z : XX k) :
    1/2 ≤ jac χ s z ∧ jac χ s z ≤ 3/2 := by
  have := abs_le.mp (abs_dchi h.lip (v := ((0, s) : XX k)) (by rw [norm_zs]; exact hs.1) z)
  constructor <;> simp only [jac] <;> linarith [this.1, this.2]

set_option maxHeartbeats 400000 in
lemma cov (h : Cut za R χ C) (hR : 0 < R) {s : Fin k → ℝ} (hs : Adm R C s) (G : XX k → ℝ) :
    ∫ z in Kb za R, jac χ s z * G (Ph χ (0, s) z) = ∫ z in Kb za R, G z := by
  obtain ⟨Ψ, h1, h2, h3⟩ := Ph_diffeo h.smooth h.lip (v := ((0, s) : XX k)) (by rw [norm_zs]; exact hs.1)
  have him : Ph χ (0, s) '' Kb za R = Kb za R := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; exact Ph_maps h hR hs hy
    · intro hz; exact ⟨Ψ z, Ph_maps' h hR (by rwa [h2]), h2 z⟩
  have hi : InjOn (Ph χ (0, s)) (Kb za R) := fun x _ y _ hxy => by
    rw [← h3 x, ← h3 y, hxy]
  have := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (XX k))
    (Kb_compact za R).measurableSet (fun z _ => (hasFDerivAt_Ph h.smooth (0, s) z).hasFDerivWithinAt) hi G
  rw [him] at this
  rw [this]
  apply setIntegral_congr_fun (Kb_compact za R).measurableSet
  intro z hz
  beta_reduce
  rw [det_dPh, smul_eq_mul, abs_of_pos]; · rfl
  have := (jac_bd h hs z).1
  change 0 < jac χ s z
  linarith

set_option maxHeartbeats 400000 in
lemma fdw_comp (h : Cut za R χ C) (hz0 : 0 ≤ za.1) (hR : 0 < R) {s : Fin k → ℝ} (hs : Adm R C s) {f : XX k → ℝ}
    (hf : DifferentiableOn ℝ f (Kb za R)) {z : XX k} (hz : z ∈ Kb za R) :
    fderivWithin ℝ (f ∘ Ph χ (0, s)) (Kb za R) z =
      (fderivWithin ℝ f (Kb za R) (Ph χ (0, s) z)).comp (dPh χ (0, s) z) := by
  have h1 := (hf _ (Ph_maps h hR hs hz)).hasFDerivWithinAt
  have h2 := (hasFDerivAt_Ph h.smooth (0, s) z).hasFDerivWithinAt (s := Kb za R)
  exact (h1.comp z h2 (fun y hy => Ph_maps h hR hs hy)).fderivWithin (Kb_uniq hz0 hR z hz)

set_option maxHeartbeats 400000 in
lemma fdw_comp' (h : Cut za R χ C) (hz0 : 0 ≤ za.1) (hR : 0 < R) {s : Fin k → ℝ} (hs : Adm R C s) {f : XX k → ℝ}
    (hf : DifferentiableOn ℝ f (Kb za R)) {z : XX k} (hz : z ∈ Kb za R) (x : XX k) :
    fderivWithin ℝ f (Kb za R) (Ph χ (0, s) z) x =
      fderivWithin ℝ (f ∘ Ph χ (0, s)) (Kb za R) z (iPh χ (0, s) z x) := by
  rw [fdw_comp h hz0 hR hs hf hz, ContinuousLinearMap.comp_apply, dPh_iPh]
  have := (jac_bd h hs z).1
  change jac χ s z ≠ 0
  linarith

/- bilinear integrand -/
set_option maxHeartbeats 400000 in
noncomputable def bf (K : Set (XX k)) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ) (f w : XX k → ℝ) (z : XX k) : ℝ :=
  ∑ i, ∑ j, A i j z * fderivWithin ℝ f K z (ee j) * fderivWithin ℝ w K z (ee i)

/- transported coefficients -/
set_option maxHeartbeats 400000 in
noncomputable def As (χ : XX k → ℝ) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ) (s : Fin k → ℝ)
    (i j : Fin (k+1)) (z : XX k) : ℝ :=
  jac χ s z * ∑ i', ∑ j', A i' j' (Ph χ (0, s) z) * co j (iPh χ (0, s) z (ee j')) * co i (iPh χ (0, s) z (ee i'))

set_option maxHeartbeats 400000 in
lemma bf_As (h : Cut za R χ C) (hz0 : 0 ≤ za.1) (hR : 0 < R) {s : Fin k → ℝ} (hs : Adm R C s)
    (A : Fin (k+1) → Fin (k+1) → XX k → ℝ) {f w : XX k → ℝ}
    (hf : DifferentiableOn ℝ f (Kb za R)) (hw : DifferentiableOn ℝ w (Kb za R)) {z : XX k} (hz : z ∈ Kb za R) :
    bf (Kb za R) (As χ A s) (f ∘ Ph χ (0, s)) (w ∘ Ph χ (0, s)) z =
      jac χ s z * bf (Kb za R) A f w (Ph χ (0, s) z) := by
  simp only [bf, As]
  simp_rw [fdw_comp' h hz0 hR hs hf hz, fdw_comp' h hz0 hR hs hw hz]
  generalize fderivWithin ℝ (f ∘ Ph χ (0, s)) (Kb za R) z = F
  generalize fderivWithin ℝ (w ∘ Ph χ (0, s)) (Kb za R) z = W
  have e1 : ∀ i' j', F (iPh χ (0, s) z (ee j')) * W (iPh χ (0, s) z (ee i')) =
      ∑ i, ∑ j, co j (iPh χ (0, s) z (ee j')) * co i (iPh χ (0, s) z (ee i')) * (F (ee j) * W (ee i)) := by
    intro i' j'
    rw [clm_co F, clm_co W, Finset.sum_mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [mul_assoc, e1]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have sw : ∀ T : Fin (k+1) → Fin (k+1) → Fin (k+1) → Fin (k+1) → ℝ,
      ∑ i, ∑ j, ∑ i', ∑ j', T i j i' j' = ∑ i', ∑ j', ∑ i, ∑ j, T i j i' j' := by
    intro T
    calc ∑ i, ∑ j, ∑ i', ∑ j', T i j i' j' = ∑ i, ∑ i', ∑ j', ∑ j, T i j i' j' := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i' _
          rw [Finset.sum_comm]
      _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i' _
          rw [Finset.sum_comm]
  rw [sw]
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro j' _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

end Geo
end DN
end

-- part 7
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Loc
variable {k : ℕ}

/- measure on a subset -/
set_option maxHeartbeats 400000 in
noncomputable abbrev mK (K : Set (XX k)) : Measure ↥K := Measure.comap Subtype.val volume

set_option maxHeartbeats 400000 in
instance instCompKb (za : XX k) (R : ℝ) : CompactSpace ↥(Kb za R) :=
  isCompact_iff_compactSpace.mp (Kb_compact za R)

set_option maxHeartbeats 400000 in
instance instFinKb (za : XX k) (R : ℝ) : IsFiniteMeasure (mK (Kb za R)) := by
  constructor
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe (Kb_compact za R).measurableSet).measurableSet_image' hs) _ MeasurableSet.univ]
  simp only [image_univ, Subtype.range_coe_subtype, setOf_mem_eq]
  exact (Kb_compact za R).measure_lt_top

set_option maxHeartbeats 400000 in
lemma int_mK {K : Set (XX k)} (hK : MeasurableSet K) (f : XX k → ℝ) : ∫ z, f z ∂(mK K) = ∫ z in K, f z :=
  integral_subtype_comap hK f

set_option maxHeartbeats 400000 in
lemma cdo_add {K : Set (XX k)} {w w' : XX k → ℝ} (hw : ContDiffOn ℝ ∞ w K) (hw' : ContDiffOn ℝ ∞ w' K) :
    ContDiffOn ℝ ∞ (w + w') K := hw.add hw'
set_option maxHeartbeats 400000 in
lemma cdo_sub {K : Set (XX k)} {w w' : XX k → ℝ} (hw : ContDiffOn ℝ ∞ w K) (hw' : ContDiffOn ℝ ∞ w' K) :
    ContDiffOn ℝ ∞ (w - w') K := hw.sub hw'
set_option maxHeartbeats 400000 in
lemma cdo_smul {K : Set (XX k)} {w : XX k → ℝ} (c : ℝ) (hw : ContDiffOn ℝ ∞ w K) :
    ContDiffOn ℝ ∞ (c • w) K := contDiffOn_const.smul hw
set_option maxHeartbeats 400000 in
lemma cdo_zero {K : Set (XX k)} : ContDiffOn ℝ ∞ (0 : XX k → ℝ) K := contDiffOn_const (c := (0:ℝ))

/- function and its first derivatives -/
set_option maxHeartbeats 400000 in
noncomputable def pd (K : Set (XX k)) (q : Option (Fin (k+1))) (w : XX k → ℝ) (z : XX k) : ℝ :=
  match q with
  | none => w z
  | some i => fderivWithin ℝ w K z (ee i)

set_option maxHeartbeats 400000 in
@[simp] lemma pd_none (K : Set (XX k)) (w : XX k → ℝ) : pd K none w = w := rfl
@[simp] lemma pd_some (K : Set (XX k)) (i : Fin (k+1)) (w : XX k → ℝ) (z : XX k) :
    pd K (some i) w z = fderivWithin ℝ w K z (ee i) := rfl

set_option maxHeartbeats 400000 in
lemma pd_smooth {K : Set (XX k)} (hK : UniqueDiffOn ℝ K) (q : Option (Fin (k+1))) {w : XX k → ℝ}
    (hw : ContDiffOn ℝ ∞ w K) : ContDiffOn ℝ ∞ (pd K q w) K := by
  cases q with
  | none => exact hw
  | some i => exact (hw.fderivWithin hK (m := ∞) (by simp)).clm_apply contDiffOn_const

set_option maxHeartbeats 400000 in
lemma pd_add {K : Set (XX k)} (hK : UniqueDiffOn ℝ K) (q : Option (Fin (k+1))) {w w' : XX k → ℝ}
    (hw : ContDiffOn ℝ ∞ w K) (hw' : ContDiffOn ℝ ∞ w' K) {z : XX k} (hz : z ∈ K) :
    pd K q (w + w') z = pd K q w z + pd K q w' z := by
  cases q with
  | none => rfl
  | some i =>
    simp only [pd_some]
    rw [fderivWithin_add (hK z hz) (hw.differentiableOn (by simp) z hz) (hw'.differentiableOn (by simp) z hz)]
    rfl

set_option maxHeartbeats 400000 in
lemma pd_smul {K : Set (XX k)} (hK : UniqueDiffOn ℝ K) (q : Option (Fin (k+1))) {w : XX k → ℝ} (c : ℝ)
    (hw : ContDiffOn ℝ ∞ w K) {z : XX k} (hz : z ∈ K) :
    pd K q (c • w) z = c * pd K q w z := by
  cases q with
  | none => rfl
  | some i =>
    simp only [pd_some]
    rw [fderivWithin_const_smul (hK z hz) (hw.differentiableOn (by simp) z hz)]
    rfl

variable (za : XX k) (R : ℝ)

/- local energy space -/
set_option maxHeartbeats 400000 in
abbrev LL := PiLp 2 (fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R)))

/- jet -/
set_option maxHeartbeats 400000 in
noncomputable def JJ (w : XX k → ℝ) : LL za R :=
  WithLp.toLp 2 (fun q => tL (mK (Kb za R)) (cm (Kb za R) (pd (Kb za R) q w)))

set_option maxHeartbeats 400000 in
lemma JJ_apply (w : XX k → ℝ) (q) : JJ za R w q = tL (mK (Kb za R)) (cm (Kb za R) (pd (Kb za R) q w)) := rfl

variable {za R}

set_option maxHeartbeats 400000 in
lemma JJ_add (hz : 0 ≤ za.1) (hR : 0 < R) {w w' : XX k → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Kb za R)) (hw' : ContDiffOn ℝ ∞ w' (Kb za R)) :
    JJ za R (w + w') = JJ za R w + JJ za R w' := by
  have hK := Kb_uniq hz hR
  ext1 q
  change JJ za R (w + w') q = JJ za R w q + JJ za R w' q
  simp only [JJ_apply]
  rw [← map_add]; congr 1
  ext z
  rw [ContinuousMap.add_apply, cm_apply (pd_smooth hK q (cdo_add hw hw')).continuousOn, cm_apply (pd_smooth hK q hw).continuousOn,
    cm_apply (pd_smooth hK q hw').continuousOn, pd_add hK q hw hw' z.2]

set_option maxHeartbeats 400000 in
lemma JJ_smul (hz : 0 ≤ za.1) (hR : 0 < R) {w : XX k → ℝ} (c : ℝ)
    (hw : ContDiffOn ℝ ∞ w (Kb za R)) : JJ za R (c • w) = c • JJ za R w := by
  have hK := Kb_uniq hz hR
  ext1 q
  change JJ za R (c • w) q = c • JJ za R w q
  simp only [JJ_apply]
  rw [← map_smul]; congr 1
  ext z
  rw [ContinuousMap.smul_apply, cm_apply (pd_smooth hK q (cdo_smul c hw)).continuousOn,
    cm_apply (pd_smooth hK q hw).continuousOn, pd_smul hK q c hw z.2]; rfl

set_option maxHeartbeats 400000 in
lemma JJ_sub (hz : 0 ≤ za.1) (hR : 0 < R) {w w' : XX k → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Kb za R)) (hw' : ContDiffOn ℝ ∞ w' (Kb za R)) :
    JJ za R (w - w') = JJ za R w - JJ za R w' := by
  have h1 : w - w' = w + (-1 : ℝ) • w' := by simp [sub_eq_add_neg]
  rw [h1, JJ_add hz hR hw (cdo_smul _ hw'), JJ_smul hz hR _ hw']; simp [sub_eq_add_neg]

set_option maxHeartbeats 400000 in
lemma JJ_congr {w w' : XX k → ℝ} (h : EqOn w w' (Kb za R)) : JJ za R w = JJ za R w' := by
  ext1 q
  change JJ za R w q = JJ za R w' q
  simp only [JJ_apply]; congr 1
  apply cm_congr
  intro z hz
  cases q with
  | none => exact h hz
  | some i => simp only [pd_some]; rw [fderivWithin_congr h (h hz)]

set_option maxHeartbeats 400000 in
lemma JJ_inner (hz : 0 ≤ za.1) (hR : 0 < R) {w w' : XX k → ℝ} (q : Option (Fin (k+1)))
    (hw : ContDiffOn ℝ ∞ w (Kb za R)) (hw' : ContDiffOn ℝ ∞ w' (Kb za R)) :
    inner ℝ (JJ za R w q) (JJ za R w' q) = ∫ z in Kb za R, pd (Kb za R) q w z * pd (Kb za R) q w' z := by
  have hK := Kb_uniq hz hR
  rw [JJ_apply, JJ_apply, inner_tL, ← int_mK (Kb_compact za R).measurableSet]
  congr 1; ext z
  rw [cm_apply (pd_smooth hK q hw).continuousOn, cm_apply (pd_smooth hK q hw').continuousOn]

set_option maxHeartbeats 400000 in
lemma JJ_norm (hz : 0 ≤ za.1) (hR : 0 < R) {w : XX k → ℝ} (hw : ContDiffOn ℝ ∞ w (Kb za R)) :
    ‖JJ za R w‖ ^ 2 = ∑ q, ∫ z in Kb za R, pd (Kb za R) q w z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro q _
  rw [JJ_inner hz hR q hw hw]
  congr 1; ext z; ring

/- operator of a coefficient matrix -/
set_option maxHeartbeats 400000 in
noncomputable def Op (za : XX k) (R : ℝ) (b : Fin (k+1) → Fin (k+1) → C(↥(Kb za R), ℝ)) : LL za R →L[ℝ] LL za R :=
  ∑ i, ∑ j, ent (β := fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R))) (some j) (some i)
    (Mul (mK (Kb za R)) (b i j))

set_option maxHeartbeats 400000 in
lemma Op_inner (b : Fin (k+1) → Fin (k+1) → C(↥(Kb za R), ℝ)) (u v : LL za R) :
    inner ℝ (Op za R b u) v = ∑ i, ∑ j, inner ℝ (Mul (mK (Kb za R)) (b i j) (u (some j))) (v (some i)) := by
  simp only [Op, ContinuousLinearMap.sum_apply, sum_inner, inner_ent]

set_option maxHeartbeats 400000 in
lemma pdbd {K : Set (XX k)} (hK : IsCompact K) {f : XX k → ℝ} (hf : ContinuousOn f K) : IntegrableOn f K :=
  hf.integrableOn_compact hK

set_option maxHeartbeats 400000 in
lemma Op_JJ (hz : 0 ≤ za.1) (hR : 0 < R) {A : Fin (k+1) → Fin (k+1) → XX k → ℝ}
    (hA : ∀ i j, ContinuousOn (A i j) (Kb za R)) {f w : XX k → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Kb za R)) (hw : ContDiffOn ℝ ∞ w (Kb za R)) :
    inner ℝ (Op za R (fun i j => cm (Kb za R) (A i j)) (JJ za R f)) (JJ za R w) =
      ∫ z in Kb za R, bf (Kb za R) A f w z := by
  have hK := Kb_uniq hz hR
  have hc : ∀ i j, ContinuousOn (fun z => A i j z * fderivWithin ℝ f (Kb za R) z (ee j) * fderivWithin ℝ w (Kb za R) z (ee i)) (Kb za R) :=
    fun i j => ((hA i j).mul (pd_smooth hK (some j) hf).continuousOn).mul (pd_smooth hK (some i) hw).continuousOn
  rw [Op_inner]
  simp only [bf]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => pdbd (Kb_compact za R) (hc i j)))]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finset_sum _ (fun j _ => pdbd (Kb_compact za R) (hc i j))]
  apply Finset.sum_congr rfl; intro j _
  rw [JJ_apply, JJ_apply, Mul_tL, inner_tL, ← int_mK (Kb_compact za R).measurableSet]
  congr 1; ext z
  rw [ContinuousMap.mul_apply, cm_apply (hA i j), cm_apply (pd_smooth hK _ hf).continuousOn, cm_apply (pd_smooth hK _ hw).continuousOn]
  rfl

/- local test functions -/
structure Vloc (za : XX k) (R : ℝ) (w : XX k → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ w (Kb za R)
  far : ∀ z ∈ Kb za R, z ∉ Metric.closedBall za (3*R/4) → w z = 0
  bd : ∀ z ∈ Kb za R, z.1 = 0 → w z = 0

set_option maxHeartbeats 400000 in
noncomputable def Vl0 (hz : 0 ≤ za.1) (hR : 0 < R) : Submodule ℝ (LL za R) where
  carrier := {v | ∃ w, Vloc za R w ∧ JJ za R w = v}
  add_mem' := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    exact ⟨w + w', ⟨cdo_add hw.smooth hw'.smooth, fun z h1 h2 => by simp [hw.far z h1 h2, hw'.far z h1 h2],
      fun z h1 h2 => by simp [hw.bd z h1 h2, hw'.bd z h1 h2]⟩, JJ_add hz hR hw.smooth hw'.smooth⟩
  zero_mem' := ⟨(0:ℝ) • 0, ⟨cdo_smul _ cdo_zero, by simp, by simp⟩, by
    rw [JJ_smul hz hR _ cdo_zero]; simp⟩
  smul_mem' := by
    rintro c _ ⟨w, hw, rfl⟩
    exact ⟨c • w, ⟨cdo_smul c hw.smooth, fun z h1 h2 => by simp [hw.far z h1 h2],
      fun z h1 h2 => by simp [hw.bd z h1 h2]⟩, JJ_smul hz hR c hw.smooth⟩

set_option maxHeartbeats 400000 in
noncomputable def Vl (hz : 0 ≤ za.1) (hR : 0 < R) : Submodule ℝ (LL za R) := (Vl0 hz hR).topologicalClosure

set_option maxHeartbeats 400000 in
instance instVlc (hz : 0 ≤ za.1) (hR : 0 < R) : CompleteSpace (Vl hz hR) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

set_option maxHeartbeats 400000 in
lemma opnorm_sq (L : XX k →L[ℝ] ℝ) : ‖L‖ ^ 2 ≤ (k+1) * ∑ i, L (ee i) ^ 2 := by
  have h1 : ‖L‖ ≤ ∑ i, |L (ee i)| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    intro x
    rw [clm_co L x, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [abs_mul, mul_comm]
    gcongr
    refine Fin.cases ?_ (fun j => ?_) i
    · exact norm_fst_le x
    · exact (norm_le_pi_norm x.2 j).trans (norm_snd_le x)
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (k+1)))) (f := fun i => |L (ee i)|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h2
  calc ‖L‖ ^ 2 ≤ (∑ i, |L (ee i)|) ^ 2 := by gcongr
    _ ≤ _ := by exact_mod_cast h2

set_option maxHeartbeats 400000 in
lemma poinc (hk : 0 < k) (hz : 0 ≤ za.1) (hR : 0 < R) : ∃ C : ℝ, 0 < C ∧ ∀ w, Vloc za R w →
    ∫ z in Kb za R, w z ^ 2 ≤ C * ∑ i, ∫ z in Kb za R, fderivWithin ℝ w (Kb za R) z (ee i) ^ 2 := by
  have hK := Kb_uniq hz hR
  let q : XX k := za + (0, Pi.single ⟨0, hk⟩ (2*R))
  have hq : ‖q - za‖ = 2 * R := by
    simp only [q, add_sub_cancel_left]
    rw [norm_zs, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
  obtain ⟨C, hC, h⟩ := LP (volume : Measure (XX k)) (Kb_compact za R) (Kb_convex za R) hK q (l := 1/4) (by norm_num) (by norm_num)
  have hfar : ∀ x ∈ Kb za R, 5*R/4 ≤ ‖q + (1/4:ℝ) • (x - q) - za‖ := by
    intro x hx
    have h1 : q + (1/4:ℝ) • (x - q) - za = (3/4:ℝ) • (q - za) + (1/4:ℝ) • (x - za) := by module
    have h2 : ‖(1/4:ℝ) • (x - za)‖ ≤ R/4 := by
      rw [norm_smul]; have := mem_closedBall_iff_norm.mp hx.1
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have h3 : ‖(3/4:ℝ) • (q - za)‖ = 3*R/2 := by
      rw [norm_smul, hq, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
    rw [h1]
    have := norm_sub_le_norm_add ((3/4:ℝ) • (q - za)) ((1/4:ℝ) • (x - za))
    linarith
  refine ⟨C * (k+1), by positivity, fun w hw => ?_⟩
  have h1 := h w (hw.smooth.of_le (by simp)) ∅ MeasurableSet.empty
    (fun x hx hx2 => by
      have h2 := hfar x hx
      have h3 := mem_closedBall_iff_norm.mp hx2.1
      linarith)
    (by
      intro x hx
      by_cases hx3 : x ∈ Metric.closedBall za (3*R/4)
      · have hcont : ContinuousOn (fun t : ℝ => ‖q + t • (x - q) - za‖) (Icc (1/4) 1) := by fun_prop
        have hiv := intermediate_value_Icc' (by norm_num : (1/4:ℝ) ≤ 1) hcont
        have hm : R ∈ Icc ‖q + (1:ℝ) • (x - q) - za‖ ‖q + (1/4:ℝ) • (x - q) - za‖ := by
          constructor
          · have := mem_closedBall_iff_norm.mp hx.1
            simpa using this
          · have := hfar x hx; linarith
        obtain ⟨t, ht, ht2⟩ := hiv hm
        beta_reduce at ht2
        have hin : q + t • (x - q) ∈ Kb za R := by
          refine ⟨mem_closedBall_iff_norm.mpr ht2.le, ?_⟩
          have : (q + t • (x - q)).1 = (1 - t) * za.1 + t * x.1 := by
            simp [q]; ring
          change 0 ≤ (q + t • (x - q)).1
          rw [this]
          have h4 : 0 ≤ x.1 := hx.2
          have h5 := ht.1; have h6 := ht.2
          have : 0 ≤ 1 - t := by linarith
          have : 0 ≤ t := by linarith
          positivity
        refine ⟨t, ht, hin, Or.inr (hw.far _ hin ?_)⟩
        rw [mem_closedBall_iff_norm, ht2]; linarith
      · refine ⟨1, by norm_num, by simpa using hx, Or.inr ?_⟩
        simpa using hw.far x hx hx3)
  simp only [inter_empty, Measure.restrict_empty, integral_zero_measure, zero_add] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  have ic : ∀ i : Fin (k+1), IntegrableOn (fun z => fderivWithin ℝ w (Kb za R) z (ee i) ^ 2) (Kb za R) := fun i =>
    pdbd (Kb_compact za R) ((pd_smooth hK (some i) hw.smooth).continuousOn.pow 2)
  rw [← integral_finset_sum _ (fun i _ => ic i), ← integral_const_mul]
  apply setIntegral_mono_on
  · exact pdbd (Kb_compact za R) (((hw.smooth.fderivWithin hK (m := ∞) (by simp)).continuousOn).norm.pow 2)
  · exact (integrable_finset_sum _ (fun i _ => ic i)).const_mul _
  · exact (Kb_compact za R).measurableSet
  · intro z _; exact opnorm_sq _

set_option maxHeartbeats 400000 in
lemma Vl_coer (hk : 0 < k) (hz : 0 ≤ za.1) (hR : 0 < R) {A : Fin (k+1) → Fin (k+1) → XX k → ℝ}
    (hA : ∀ i j, ContinuousOn (A i j) (Kb za R)) {c : ℝ} (hc : 0 < c)
    (hel : ∀ z ∈ Kb za R, ∀ ξ : Fin (k+1) → ℝ, c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j z * ξ j * ξ i) :
    IsUnit (compr (Vl hz hR) (Op za R (fun i j => cm (Kb za R) (A i j)))) := by
  have hK := Kb_uniq hz hR
  obtain ⟨C, hC, hP⟩ := poinc hk hz hR
  have key : ∀ v ∈ Vl hz hR, (c / (1 + C)) * ‖v‖ ^ 2 ≤ inner ℝ (Op za R (fun i j => cm (Kb za R) (A i j)) v) v := by
    intro v hv
    have hcl : IsClosed {v : LL za R | (c / (1 + C)) * ‖v‖ ^ 2 ≤ inner ℝ (Op za R (fun i j => cm (Kb za R) (A i j)) v) v} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hsub : ((Vl0 hz hR : Submodule ℝ (LL za R)) : Set (LL za R)) ⊆ {v : LL za R | (c / (1 + C)) * ‖v‖ ^ 2 ≤ inner ℝ (Op za R (fun i j => cm (Kb za R) (A i j)) v) v} := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_setOf_eq, Op_JJ hz hR hA hw.smooth hw.smooth, JJ_norm hz hR hw.smooth, Fintype.sum_option]
      simp only [pd_none, pd_some]
      have ic : ∀ i : Fin (k+1), IntegrableOn (fun z => fderivWithin ℝ w (Kb za R) z (ee i) ^ 2) (Kb za R) := fun i =>
        pdbd (Kb_compact za R) ((pd_smooth hK (some i) hw.smooth).continuousOn.pow 2)
      have h1 : c * ∑ i, ∫ z in Kb za R, fderivWithin ℝ w (Kb za R) z (ee i) ^ 2 ≤ ∫ z in Kb za R, bf (Kb za R) A w w z := by
        rw [← integral_finset_sum _ (fun i _ => ic i), ← integral_const_mul]
        apply setIntegral_mono_on
        · exact (integrable_finset_sum _ (fun i _ => ic i)).const_mul _
        · apply pdbd (Kb_compact za R)
          change ContinuousOn (fun z => bf (Kb za R) A w w z) _
          simp only [bf]
          exact continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ =>
            ((hA i j).mul (pd_smooth hK (some j) hw.smooth).continuousOn).mul (pd_smooth hK (some i) hw.smooth).continuousOn))
        · exact (Kb_compact za R).measurableSet
        · intro z hz; exact hel z hz (fun i => fderivWithin ℝ w (Kb za R) z (ee i))
      refine le_trans ?_ h1
      have h2 := hP w hw
      set S := ∑ i, ∫ z in Kb za R, fderivWithin ℝ w (Kb za R) z (ee i) ^ 2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact closure_minimal hsub hcl hv
  exact compr_isUnit _ (by positivity) key

end Loc
end DN
end

-- part 8
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Slide
variable {k : ℕ} {za : XX k} {R : ℝ} {χ : XX k → ℝ} {C : ℝ≥0}

set_option maxHeartbeats 400000 in
lemma ee_norm (i : Fin (k+1)) : ‖(ee i : XX k)‖ ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Prod.norm_def]
  · rw [ee_succ, norm_zs, Pi.norm_single]; simp

set_option maxHeartbeats 400000 in
lemma cdo_Ph (h : Cut za R χ C) (hR : 0 < R) {s : Fin k → ℝ} (hs : Adm R C s) {f : XX k → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Kb za R)) : ContDiffOn ℝ ∞ (f ∘ Ph χ (0, s)) (Kb za R) :=
  hf.comp (contDiff_Ph h.smooth (0, s)).contDiffOn (fun z hz => Ph_maps h hR hs hz)

set_option maxHeartbeats 400000 in
lemma JJ_bound (h : Cut za R χ C) (hz : 0 ≤ za.1) (hR : 0 < R) : ∃ B : ℝ, 0 < B ∧ ∀ s, Adm R C s → ∀ f,
    ContDiffOn ℝ ∞ f (Kb za R) → ‖JJ za R (f ∘ Ph χ (0, s))‖ ≤ B * ‖JJ za R f‖ := by
  have hK := Kb_uniq hz hR
  have hKc := Kb_compact za R
  have hKm := hKc.measurableSet
  set n : ℝ := (k:ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by simp [hn]
  refine ⟨3 * n, by positivity, fun s hs f hf => ?_⟩
  have hg := cdo_Ph h hR hs hf
  apply le_of_sq_le_sq _ (by positivity)
  have mono : ∀ G : XX k → ℝ, ContinuousOn G (Kb za R) → (∀ z, 0 ≤ G z) → 
      ∫ z in Kb za R, G (Ph χ (0, s) z) ≤ 2 * ∫ z in Kb za R, G z := by
    intro G hG hG0
    rw [← cov h hR hs G, ← integral_const_mul]
    have c1 : ContinuousOn (fun z => G (Ph χ (0, s) z)) (Kb za R) :=
      hG.comp (contDiff_Ph h.smooth (0, s)).continuous.continuousOn (fun z hz => Ph_maps h hR hs hz)
    have c2 : Continuous (jac χ s) := by
      have := h.smooth.continuous_fderiv (by simp)
      unfold jac; fun_prop
    apply setIntegral_mono_on (pdbd hKc c1) (pdbd hKc (continuousOn_const.mul (c2.continuousOn.mul c1))) hKm
    intro z _
    have := (jac_bd h hs z).1
    have h0 := hG0 (Ph χ (0, s) z)
    change G (Ph χ (0, s) z) ≤ 2 * (jac χ s z * G (Ph χ (0, s) z))
    nlinarith
  have hp : ∀ i : Fin (k+1), ContinuousOn (fun z => fderivWithin ℝ f (Kb za R) z (ee i)) (Kb za R) :=
    fun i => (pd_smooth hK (some i) hf).continuousOn
  have ic : ∀ i : Fin (k+1), IntegrableOn (fun z => fderivWithin ℝ f (Kb za R) z (ee i) ^ 2) (Kb za R) := fun i =>
    pdbd hKc ((hp i).pow 2)
  set S := ∑ i, ∫ z in Kb za R, fderivWithin ℝ f (Kb za R) z (ee i) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => integral_nonneg (fun z => sq_nonneg _))
  have b1 : ∫ z in Kb za R, (f ∘ Ph χ (0, s)) z ^ 2 ≤ 2 * ∫ z in Kb za R, f z ^ 2 :=
    mono (fun z => f z ^ 2) (hf.continuousOn.pow 2) (fun z => sq_nonneg _)
  have b2 : ∀ i : Fin (k+1), ∫ z in Kb za R, fderivWithin ℝ (f ∘ Ph χ (0, s)) (Kb za R) z (ee i) ^ 2 ≤ 9/2 * n * S := by
    intro i
    have e1 : ∫ z in Kb za R, (9/4 * n * ∑ l, fderivWithin ℝ f (Kb za R) z (ee l) ^ 2) = 9/4 * n * S := by
      rw [integral_const_mul, integral_finset_sum _ (fun i _ => ic i)]
    have h1 := mono (fun z => 9/4 * n * ∑ l, fderivWithin ℝ f (Kb za R) z (ee l) ^ 2)
      (continuousOn_const.mul (continuousOn_finset_sum _ (fun i _ => (hp i).pow 2))) (fun z => by positivity)
    rw [e1] at h1
    refine le_trans ?_ (h1.trans (by linarith))
    have c3 : ContinuousOn (fun z => 9/4 * n * ∑ l, fderivWithin ℝ f (Kb za R) (Ph χ (0, s) z) (ee l) ^ 2) (Kb za R) :=
      (continuousOn_const.mul (continuousOn_finset_sum _ (fun i _ => (hp i).pow 2))).comp
        (contDiff_Ph h.smooth (0, s)).continuous.continuousOn (fun z hz => Ph_maps h hR hs hz)
    apply setIntegral_mono_on (pdbd hKc ((pd_smooth hK (some i) hg).continuousOn.pow 2)) (pdbd hKc c3) hKm
    intro z hz'
    change fderivWithin ℝ (f ∘ Ph χ (0, s)) (Kb za R) z (ee i) ^ 2 ≤ _
    rw [fdw_comp h hz hR hs (hf.differentiableOn (by simp)) hz', ContinuousLinearMap.comp_apply]
    set L := fderivWithin ℝ f (Kb za R) (Ph χ (0, s) z)
    have h2 : ‖dPh χ (0, s) z (ee i)‖ ≤ 3/2 := by
      simp only [dPh, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
      refine (norm_add_le _ _).trans ?_
      have h3 := ee_norm (k := k) i
      have h4 : ‖(fderiv ℝ χ z) (ee i) • ((0, s) : XX k)‖ ≤ 1/2 := by
        rw [norm_smul, norm_zs]
        calc ‖(fderiv ℝ χ z) (ee i)‖ * ‖s‖ ≤ (C * 1) * ‖s‖ := by
              gcongr
              refine ((fderiv ℝ χ z).le_opNorm _).trans ?_
              gcongr
              exact norm_fderiv_le_of_lipschitz ℝ h.lip
          _ ≤ 1/2 := by rw [mul_one]; exact hs.1
      linarith
    have h5 : |L (dPh χ (0, s) z (ee i))| ≤ ‖L‖ * (3/2) := (L.le_opNorm _).trans (by gcongr)
    calc L (dPh χ (0, s) z (ee i)) ^ 2 = |L (dPh χ (0, s) z (ee i))| ^ 2 := (sq_abs _).symm
      _ ≤ (‖L‖ * (3/2)) ^ 2 := by gcongr
      _ = 9/4 * ‖L‖ ^ 2 := by ring
      _ ≤ 9/4 * (n * ∑ l, L (ee l) ^ 2) := by gcongr; exact opnorm_sq L
      _ = _ := by ring
  rw [mul_pow, JJ_norm hz hR hg, JJ_norm hz hR hf, Fintype.sum_option, Fintype.sum_option]
  simp only [pd_none, pd_some]
  rw [← hS]
  have b3 : ∑ i : Fin (k+1), ∫ z in Kb za R, fderivWithin ℝ (f ∘ Ph χ (0, s)) (Kb za R) z (ee i) ^ 2 ≤ n * (9/2 * n * S) := by
    refine (Finset.sum_le_sum (fun i _ => b2 i)).trans ?_
    simp [hn]
  have h0 : 0 ≤ ∫ z in Kb za R, f z ^ 2 := integral_nonneg (fun z => sq_nonneg _)
  have h6 : 1 ≤ n ^ 2 := by nlinarith
  have h7 : 0 ≤ (n^2 - 1) * ∫ z in Kb za R, f z ^ 2 := mul_nonneg (by linarith) h0
  have h8 : 0 ≤ n^2 * S := by positivity
  nlinarith

/- joint slide -/
set_option maxHeartbeats 400000 in
lemma cd_joint (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × XX k => Ph χ (0, p.1) p.2) := by
  unfold Ph
  have h1 : ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × XX k => χ p.2) := hχ.comp contDiff_snd
  exact contDiff_snd.add (h1.smul (contDiff_const.prodMk contDiff_fst))

set_option maxHeartbeats 400000 in
lemma cd_dchi (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × XX k => fderiv ℝ χ p.2) :=
  (hχ.fderiv_right (m := ∞) (by simp)).comp contDiff_snd

set_option maxHeartbeats 400000 in
lemma cd_jac (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × XX k => jac χ p.1 p.2) :=
  contDiff_const.add ((cd_dchi hχ).clm_apply (contDiff_const.prodMk contDiff_fst))

set_option maxHeartbeats 400000 in
lemma As_smooth (h : Cut za R χ C) (hR : 0 < R) {O : Set (Fin k → ℝ)} (hO : ∀ s ∈ O, Adm R C s)
    {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (Kb za R)) (i j) :
    ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × XX k => As χ A p.1 i j p.2) (O ×ˢ Kb za R) := by
  have h1 : ∀ x : XX k, ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × XX k => iPh χ (0, p.1) p.2 x) (O ×ˢ Kb za R) := by
    intro x
    simp only [iPh, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    have h2 : ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × XX k => (1 + (fderiv ℝ χ p.2) (0, p.1))⁻¹) (O ×ˢ Kb za R) := by
      refine (cd_jac h.smooth).contDiffOn.inv ?_
      rintro ⟨s, z⟩ hp
      have := (jac_bd h (hO s hp.1) z).1
      change jac χ s z ≠ 0
      linarith
    have h3 : ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × XX k => (fderiv ℝ χ p.2 x) • ((0, p.1) : XX k)) :=
      ((cd_dchi h.smooth).clm_apply contDiff_const).smul (contDiff_const.prodMk contDiff_fst)
    exact contDiffOn_const.sub (h2.smul h3.contDiffOn)
  have h4 : ∀ i' j', ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × XX k => A i' j' (Ph χ (0, p.1) p.2)) (O ×ˢ Kb za R) :=
    fun i' j' => (hA i' j').comp (cd_joint h.smooth).contDiffOn (fun p hp => Ph_maps h hR (hO _ hp.1) hp.2)
  have h5 : ∀ (l : Fin (k+1)) (x : XX k), ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × XX k => co l (iPh χ (0, p.1) p.2 x)) (O ×ˢ Kb za R) :=
    fun l x => contDiffOn_const.clm_apply (h1 x)
  simp only [As]
  refine (cd_jac h.smooth).contDiffOn.mul ?_
  refine ContDiffOn.sum (fun i' _ => ContDiffOn.sum (fun j' _ => ?_))
  exact ((h4 i' j').mul (h5 j _)).mul (h5 i _)

set_option maxHeartbeats 400000 in
lemma pdPh_smooth (h : Cut za R χ C) (hz : 0 ≤ za.1) (hR : 0 < R) {O : Set (Fin k → ℝ)} (hO : ∀ s ∈ O, Adm R C s)
    {f : XX k → ℝ} (hf : ContDiffOn ℝ ∞ f (Kb za R)) (q) :
    ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × XX k => pd (Kb za R) q (f ∘ Ph χ (0, p.1)) p.2) (O ×ˢ Kb za R) := by
  have hm : MapsTo (fun p : (Fin k → ℝ) × XX k => Ph χ (0, p.1) p.2) (O ×ˢ Kb za R) (Kb za R) :=
    fun p hp => Ph_maps h hR (hO _ hp.1) hp.2
  cases q with
  | none => exact hf.comp (cd_joint h.smooth).contDiffOn hm
  | some i =>
    have h1 : ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × XX k => fderivWithin ℝ f (Kb za R) (Ph χ (0, p.1) p.2)
        (dPh χ (0, p.1) p.2 (ee i))) (O ×ˢ Kb za R) := by
      refine ((hf.fderivWithin (Kb_uniq hz hR) (m := ∞) (by simp)).comp (cd_joint h.smooth).contDiffOn hm).clm_apply ?_
      simp only [dPh, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
      exact contDiffOn_const.add (((cd_dchi h.smooth).clm_apply contDiff_const).smul (contDiff_const.prodMk contDiff_fst)).contDiffOn
    refine h1.congr ?_
    rintro ⟨s, z⟩ hp
    simp only [pd_some]
    rw [fdw_comp h hz hR (hO s hp.1) (hf.differentiableOn (by simp)) hp.2]; rfl

set_option maxHeartbeats 400000 in
lemma JJPh_smooth (h : Cut za R χ C) (hz : 0 ≤ za.1) (hR : 0 < R) {O : Set (Fin k → ℝ)} (hOo : IsOpen O)
    (hO : ∀ s ∈ O, Adm R C s) {f : XX k → ℝ} (hf : ContDiffOn ℝ ∞ f (Kb za R)) :
    ContDiffOn ℝ ∞ (fun s => JJ za R (f ∘ Ph χ (0, s))) O := by
  have h1 : ContDiffOn ℝ ∞ (fun s => fun q : Option (Fin (k+1)) => 
      tL (mK (Kb za R)) (cm (Kb za R) (pd (Kb za R) q (f ∘ Ph χ (0, s))))) O := by
    rw [contDiffOn_pi]
    intro q
    exact (ContinuousLinearMap.contDiff (tL (mK (Kb za R)))).comp_contDiffOn (curry_smooth hOo (Kb_uniq hz hR)
      (pdPh_smooth h hz hR hO hf q))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R)))).symm.contDiff.comp_contDiffOn h1

set_option maxHeartbeats 400000 in
lemma OpAs_smooth (h : Cut za R χ C) (hz : 0 ≤ za.1) (hR : 0 < R) {O : Set (Fin k → ℝ)} (hOo : IsOpen O)
    (hO : ∀ s ∈ O, Adm R C s) 
    {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (Kb za R)) :
    ContDiffOn ℝ ∞ (fun s => Op za R (fun i j => cm (Kb za R) (As χ A s i j))) O := by
  simp only [Op]
  refine ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ => ?_))
  exact ((ent (β := fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R))) (some j) (some i)).contDiff.comp
    (Mul (mK (Kb za R))).contDiff).comp_contDiffOn (curry_smooth hOo (Kb_uniq hz hR) (As_smooth h hR hO hA i j))

end Slide
end DN
end

-- part 9
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Slide2
variable {k : ℕ} {za : XX k} {R : ℝ} {χ : XX k → ℝ} {C : ℝ≥0}

set_option maxHeartbeats 400000 in
lemma As_zero (A : Fin (k+1) → Fin (k+1) → XX k → ℝ) (i j) (z : XX k) : As χ A 0 i j z = A i j z := by
  have h0 : ((0, 0) : XX k) = 0 := rfl
  simp only [As, jac, iPh, Ph, h0, map_zero, smul_zero, add_zero, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, sub_zero, one_mul]
  have hc : ∀ i j : Fin (k+1), co i (ee j : XX k) = if i = j then 1 else 0 := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · simp [Fin.succ_ne_zero, eq_comm]
    · simp [Fin.succ_ne_zero]
    · simp [Pi.single_apply]
  simp [hc]

set_option maxHeartbeats 400000 in
lemma Vloc_pull (h : Cut za R χ C) (hR : 0 < R) {s : Fin k → ℝ} (hs : Adm R C s) {w : XX k → ℝ} (hw : Vloc za R w) :
    ∃ w', Vloc za R w' ∧ w' ∘ Ph χ (0, s) = w := by
  obtain ⟨Ψ, h1, h2, h3⟩ := Ph_diffeo h.smooth h.lip (v := ((0, s) : XX k)) (by rw [norm_zs]; exact hs.1)
  have hm : ∀ z ∈ Kb za R, Ψ z ∈ Kb za R := fun z hz => Ph_maps' h hR (s := s) (by rwa [h2])
  refine ⟨w ∘ Ψ, ⟨hw.smooth.comp h1.contDiffOn hm, ?_, ?_⟩, ?_⟩
  · intro z hz hz2
    by_cases h0 : χ (Ψ z) = 0
    · have h4 : Ψ z = z := by have := h2 z; rwa [Ph_off h0] at this
      change w (Ψ z) = 0
      rw [h4]; exact hw.far z hz hz2
    · exact absurd (by have := Ph_near h hs h0; rwa [h2] at this) hz2
  · intro z hz hz2
    refine hw.bd _ (hm z hz) ?_
    have := Ph_fst (χ := χ) s (Ψ z)
    rw [h2] at this; rw [← this, hz2]
  · ext z; simp [h3]

set_option maxHeartbeats 400000 in
lemma slide (hk : 0 < k) (h : Cut za R χ C) (hz : 0 ≤ za.1) (hR : 0 < R)
    {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (Kb za R)) {c : ℝ} (hc : 0 < c)
    (hel : ∀ z ∈ Kb za R, ∀ ξ : Fin (k+1) → ℝ, c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j z * ξ j * ξ i)
    {W : ℕ → XX k → ℝ} (hW : ∀ n, ContDiffOn ℝ ∞ (W n) (Kb za R))
    (hWb : ∀ n, ∀ z ∈ Kb za R, z.1 = 0 → W n z = W 0 z) {U0 : LL za R}
    (hWc : Tendsto (fun n => JJ za R (W n)) atTop (𝓝 U0))
    (hWe : ∀ w, Vloc za R w → Tendsto (fun n => ∫ z in Kb za R, bf (Kb za R) A (W n) w z) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ, Adm R C s) ∧ ∃ U : (Fin k → ℝ) → LL za R,
      ContDiffOn ℝ ∞ U (Metric.ball 0 δ) ∧ 
      (∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ, Tendsto (fun n => JJ za R (W n ∘ Ph χ (0, s))) atTop (𝓝 (U s))) ∧
      ∃ M : ℝ, ∀ n, ∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ, ‖JJ za R (W n ∘ Ph χ (0, s))‖ ≤ M := by
  have hK := Kb_uniq hz hR
  obtain ⟨B, hB, hB2⟩ := JJ_bound h hz hR
  -- radius of admissibility
  obtain ⟨δ1, hδ1, hadm⟩ : ∃ δ1 : ℝ, 0 < δ1 ∧ ∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ1, Adm R C s := by
    refine ⟨min (1/(2*(C+1))) (R/4), by positivity, fun s hs => ?_⟩
    rw [mem_ball_zero_iff, lt_min_iff] at hs
    refine ⟨?_, hs.2.le⟩
    have h1 := hs.1
    rw [lt_div_iff₀ (by positivity)] at h1
    have : 0 ≤ ‖s‖ := norm_nonneg s
    nlinarith
  -- limits
  have hlim : ∀ s, Adm R C s → ∃ u, Tendsto (fun n => JJ za R (W n ∘ Ph χ (0, s))) atTop (𝓝 u) := by
    intro s hs
    apply cauchySeq_tendsto_of_complete
    have h1 := hWc.cauchySeq
    rw [Metric.cauchySeq_iff'] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 (ε / B) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h2 := hN n hn
    rw [dist_eq_norm, ← JJ_sub hz hR (hW _) (hW _)] at h2
    rw [dist_eq_norm, ← JJ_sub hz hR (cdo_Ph h hR hs (hW _)) (cdo_Ph h hR hs (hW _))]
    have h3 := hB2 s hs (W n - W N) (cdo_sub (hW _) (hW _))
    calc _ ≤ B * ‖JJ za R (W n - W N)‖ := h3
      _ < B * (ε / B) := by gcongr
      _ = ε := by field_simp
  classical
  let U : (Fin k → ℝ) → LL za R := fun s => if hs : Adm R C s then (hlim s hs).choose else 0
  have hU : ∀ s, Adm R C s → Tendsto (fun n => JJ za R (W n ∘ Ph χ (0, s))) atTop (𝓝 (U s)) := by
    intro s hs
    simp only [U, hs, dite_true]
    exact (hlim s hs).choose_spec
  let TT : (Fin k → ℝ) → (LL za R →L[ℝ] LL za R) := fun s => Op za R (fun i j => cm (Kb za R) (As χ A s i j))
  let u' : (Fin k → ℝ) → LL za R := fun s => JJ za R (W 0 ∘ Ph χ (0, s)) - JJ za R (W 0) + U0
  have hTs := OpAs_smooth h hz hR Metric.isOpen_ball hadm hA
  have hus : ContDiffOn ℝ ∞ u' (Metric.ball 0 δ1) :=
    ((JJPh_smooth h hz hR Metric.isOpen_ball hadm (hW 0)).sub contDiffOn_const).add contDiffOn_const
  have hAsc : ∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ1, ∀ i j, ContinuousOn (As χ A s i j) (Kb za R) := by
    intro s hs i j
    exact (As_smooth h hR hadm hA i j).continuousOn.comp (f := fun z => (s, z)) (by fun_prop) (fun z hz => ⟨hs, hz⟩)
  -- formula
  have hform : ∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ1, IsUnit (compr (Vl hz hR) (TT s)) →
      U s = u' s - RR (Vl hz hR) (TT s) (u' s) := by
    intro s hs hun
    have hsa := hadm s hs
    apply RR_unique _ hun
    · have h1 : Tendsto (fun n => JJ za R (W n ∘ Ph χ (0, s)) - (JJ za R (W 0 ∘ Ph χ (0, s)) - JJ za R (W 0) + JJ za R (W n)))
          atTop (𝓝 (U s - u' s)) := (hU s hsa).sub (hWc.const_add _)
      refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h1 (Eventually.of_forall (fun n => ?_))
      apply Submodule.le_topologicalClosure
      refine ⟨W n ∘ Ph χ (0, s) - (W 0 ∘ Ph χ (0, s) - W 0 + W n), ⟨?_, ?_, ?_⟩, ?_⟩
      · exact cdo_sub (cdo_Ph h hR hsa (hW _)) (cdo_add (cdo_sub (cdo_Ph h hR hsa (hW _)) (hW _)) (hW _))
      · intro z hzK hz2
        have h0 : χ z = 0 := by
          by_contra h0
          exact hz2 (Metric.closedBall_subset_closedBall (by linarith) (h.supp z h0))
        simp [Ph_off h0]
      · intro z hzK hz2
        have e1 := hWb n z hzK hz2
        have e2 := hWb n _ (Ph_maps h hR hsa hzK) (by rw [Ph_fst, hz2])
        simp [e1, e2]
      · rw [JJ_sub hz hR (cdo_Ph h hR hsa (hW _)) (cdo_add (cdo_sub (cdo_Ph h hR hsa (hW _)) (hW _)) (hW _)),
          JJ_add hz hR (cdo_sub (cdo_Ph h hR hsa (hW _)) (hW _)) (hW _), JJ_sub hz hR (cdo_Ph h hR hsa (hW _)) (hW _)]
    · intro v hv
      have hcl : IsClosed {v : LL za R | inner ℝ (TT s (U s)) v = 0} := isClosed_eq (by fun_prop) (by fun_prop)
      have hsub : ((Vl0 hz hR : Submodule ℝ (LL za R)) : Set (LL za R)) ⊆ {v : LL za R | inner ℝ (TT s (U s)) v = 0} := by
        rintro _ ⟨w, hw, rfl⟩
        rw [mem_setOf_eq]
        obtain ⟨w', hw', rfl⟩ := Vloc_pull h hR hsa hw
        have h1 : Tendsto (fun n => inner ℝ (TT s (JJ za R (W n ∘ Ph χ (0, s)))) (JJ za R (w' ∘ Ph χ (0, s)))) atTop
            (𝓝 (inner ℝ (TT s (U s)) (JJ za R (w' ∘ Ph χ (0, s))))) := 
          Tendsto.inner (((TT s).continuous.tendsto _).comp (hU s hsa)) tendsto_const_nhds
        refine tendsto_nhds_unique h1 ((hWe w' hw').congr (fun n => ?_))
        rw [Op_JJ hz hR (hAsc s hs) (cdo_Ph h hR hsa (hW n)) hw.smooth, ← cov h hR hsa]
        apply setIntegral_congr_fun (Kb_compact za R).measurableSet
        intro z hzK
        exact (bf_As h hz hR hsa A ((hW n).differentiableOn (by simp)) (hw'.smooth.differentiableOn (by simp)) hzK).symm
      exact closure_minimal hsub hcl hv
  -- units
  have h0 : (0 : Fin k → ℝ) ∈ Metric.ball (0 : Fin k → ℝ) δ1 := Metric.mem_ball_self hδ1
  have hu0 : IsUnit (compr (Vl hz hR) (TT 0)) := by
    have : TT 0 = Op za R (fun i j => cm (Kb za R) (A i j)) := by
      simp only [TT]; congr 1; ext i j z
      rw [cm_apply (hAsc 0 h0 i j), cm_apply (hA i j).continuousOn, As_zero]
    rw [this]
    exact Vl_coer hk hz hR (fun i j => (hA i j).continuousOn) hc hel
  have hcomp : ContinuousAt (fun s => compr (Vl hz hR) (TT s)) 0 := by
    have h1 : ContinuousAt TT 0 := hTs.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0)
    exact ContinuousAt.comp (g := compr (Vl hz hR)) ((compr_analytic (Vl hz hR) (TT 0) (mem_univ _)).continuousAt) h1
  have hopen : IsOpen {x : (Vl hz hR) →L[ℝ] (Vl hz hR) | IsUnit x} := by
    have := @Units.isOpen ((Vl hz hR) →L[ℝ] (Vl hz hR)) _ _
    exact this
  have hev : ∀ᶠ s in 𝓝 (0 : Fin k → ℝ), IsUnit (compr (Vl hz hR) (TT s)) :=
    hcomp.preimage_mem_nhds (hopen.mem_nhds hu0)
  obtain ⟨δ2, hδ2, hun⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hb1 : Metric.ball (0 : Fin k → ℝ) (min δ1 δ2) ⊆ Metric.ball 0 δ1 := Metric.ball_subset_ball (min_le_left _ _)
  have hb2 : Metric.ball (0 : Fin k → ℝ) (min δ1 δ2) ⊆ Metric.ball 0 δ2 := Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => hadm s (hb1 hs), U, ?_, fun s hs => hU s (hadm s (hb1 hs)), ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun s => u' s - RR (Vl hz hR) (TT s) (u' s)) (Metric.ball 0 (min δ1 δ2)) := by
      intro s hs
      have e1 : ContDiffAt ℝ ∞ TT s := (hTs s (hb1 hs)).contDiffAt (Metric.isOpen_ball.mem_nhds (hb1 hs))
      have e2 : ContDiffAt ℝ ∞ u' s := (hus s (hb1 hs)).contDiffAt (Metric.isOpen_ball.mem_nhds (hb1 hs))
      have e3 : ContDiffAt ℝ ∞ (fun s => RR (Vl hz hR) (TT s)) s :=
        ContDiffAt.comp (g := RR (Vl hz hR)) s (RR_analytic (Vl hz hR) (hun s (hb2 hs))).contDiffAt e1
      exact (e2.sub (e3.clm_apply e2)).contDiffWithinAt
    exact h1.congr (fun s hs => hform s (hb1 hs) (hun s (hb2 hs)))
  · obtain ⟨M, hM⟩ := hWc.norm.bddAbove_range
    refine ⟨B * M, fun n s hs => (hB2 s (hadm s (hb1 hs)) _ (hW n)).trans ?_⟩
    gcongr
    exact hM ⟨n, rfl⟩

end Slide2
end DN
end

-- part 10
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Cube
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/- cube -/
set_option maxHeartbeats 400000 in
def Cu (k : ℕ) (δ : ℝ) : Set (Fin k → ℝ) := Icc 0 (fun _ => δ)

set_option maxHeartbeats 400000 in
lemma Cu_compact (k : ℕ) (δ : ℝ) : IsCompact (Cu k δ) := isCompact_Icc

set_option maxHeartbeats 400000 in
lemma mem_Cu {k : ℕ} {δ : ℝ} {t : Fin k → ℝ} : t ∈ Cu k δ ↔ ∀ j, t j ∈ Icc 0 δ := by
  simp only [Cu, mem_Icc, Pi.le_def]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

set_option maxHeartbeats 400000 in
lemma cube_fub {n : ℕ} (δ : ℝ) (j : Fin (n+1)) {G : (Fin (n+1) → ℝ) → H} (hG : ContinuousOn G (Cu (n+1) δ)) :
    ∫ t in Cu (n+1) δ, G t = ∫ r in Cu n δ, ∫ τ in Icc 0 δ, G (j.insertNth τ r) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm
  have he : ∀ z : ℝ × (Fin n → ℝ), e z = j.insertNth z.1 z.2 := fun z => rfl
  have hpre : e ⁻¹' (Cu (n+1) δ) = (Icc 0 δ) ×ˢ (Cu n δ) := by
    ext z
    simp only [mem_preimage, he, mem_prod, mem_Cu]
    rw [Fin.forall_iff_succAbove j]
    simp
  have hem : MeasurableEmbedding e := e.measurableEmbedding
  rw [← mp.setIntegral_preimage_emb hem, hpre]
  have hint : IntegrableOn (fun z => G (e z)) (Icc 0 δ ×ˢ Cu n δ) (volume.prod volume) := by
    have h1 := hG.integrableOn_compact (μ := volume) (Cu_compact (n+1) δ)
    have h2 := (mp.integrableOn_comp_preimage hem).mpr h1
    rw [hpre] at h2; exact h2
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  have := integral_prod_symm (fun z => G (e z)) hint
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, this]; rfl

set_option maxHeartbeats 400000 in
lemma one_dim {δ : ℝ} (hδ : 0 ≤ δ) {g g' : ℝ → H} (hg : ∀ τ ∈ Icc 0 δ, HasDerivAt g (g' τ) τ)
    (hg' : ContinuousOn g' (Icc 0 δ)) :
    ∫ τ in Icc 0 δ, (g τ - (δ - τ) • g' τ) = ∫ τ in Icc 0 δ, g 0 := by
  have hgc : ContinuousOn g (Icc 0 δ) := fun τ hτ => (hg τ hτ).continuousAt.continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ,
    ← intervalIntegral.integral_of_le hδ]
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := δ) (f := fun τ => (τ - δ) • g τ)
    (f' := fun τ => g τ - (δ - τ) • g' τ) (by
      intro τ hτ
      rw [uIcc_of_le hδ] at hτ
      have h2 := ((hasDerivAt_id τ).sub_const δ).smul (hg τ hτ)
      refine h2.congr_deriv ?_
      simp only [id]; module) (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hδ]
      exact hgc.sub ((by fun_prop : ContinuousOn (fun τ : ℝ => δ - τ) (Icc 0 δ)).smul hg'))
  rw [h1]; simp

set_option maxHeartbeats 400000 in
lemma cube_id {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin k) {F F' : (Fin k → ℝ) → H}
    (hF : ContinuousOn F (Cu k δ)) (hF' : ContinuousOn F' (Cu k δ))
    (hd : ∀ t ∈ Cu k δ, HasDerivAt (fun τ => F (Function.update t j τ)) (F' t) (t j)) :
    ∫ t in Cu k δ, (F t - (δ - t j) • F' t) = ∫ t in Cu k δ, F (Function.update t j 0) := by
  cases k with
  | zero => exact j.elim0
  | succ n =>
    have hup : ContinuousOn (fun t : Fin (n+1) → ℝ => F (Function.update t j 0)) (Cu (n+1) δ) := by
      apply hF.comp (by fun_prop)
      intro t ht
      rw [mem_Cu] at ht ⊢
      intro i
      by_cases hij : i = j
      · subst hij; simp [hδ]
      · simp only [Function.update_of_ne hij]; exact ht i
    have hG1 : ContinuousOn (fun t : Fin (n+1) → ℝ => F t - (δ - t j) • F' t) (Cu (n+1) δ) :=
      hF.sub ((by fun_prop : ContinuousOn (fun t : Fin (n+1) → ℝ => δ - t j) (Cu (n+1) δ)).smul hF')
    rw [cube_fub δ j hG1, cube_fub δ j hup]
    apply setIntegral_congr_fun (Cu_compact n δ).measurableSet
    intro r hr
    have hins : ∀ τ ∈ Icc 0 δ, (j.insertNth τ r : Fin (n+1) → ℝ) ∈ Cu (n+1) δ := by
      intro τ hτ
      rw [mem_Cu] at hr ⊢
      rw [Fin.forall_iff_succAbove j]
      simpa using ⟨hτ, hr⟩
    have h1 := one_dim hδ (g := fun τ => F (j.insertNth τ r)) (g' := fun τ => F' (j.insertNth τ r)) (by
      intro τ hτ
      have := hd _ (hins τ hτ)
      simpa [Fin.update_insertNth] using this) (by
      apply hF'.comp _ hins
      apply Continuous.continuousOn
      exact Continuous.finInsertNth j continuous_id continuous_const)
    simpa [Fin.update_insertNth] using h1

end Cube

section GGdef
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ}

/- iterated representation -/
set_option maxHeartbeats 400000 in
noncomputable def GG (δ : ℝ) (N : ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → H) :
    List (Fin k) → ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → H
  | [], ψ => N ψ
  | j :: l, ψ => fun s => GG δ N l ψ s - fderiv ℝ (GG δ N l (fun t => (δ - t j) * ψ t)) s (Pi.single j 1)

set_option maxHeartbeats 400000 in
lemma GG_smooth (δ : ℝ) {N : ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → H} {O : Set (Fin k → ℝ)} (hO : IsOpen O)
    (hN : ∀ ψ, Continuous ψ → ContDiffOn ℝ ∞ (N ψ) O) (l : List (Fin k)) :
    ∀ ψ, Continuous ψ → ContDiffOn ℝ ∞ (GG δ N l ψ) O := by
  induction l with
  | nil => exact hN
  | cons j l ih =>
    intro ψ hψ
    have h1 := ih (fun t => (δ - t j) * ψ t) (by fun_prop)
    exact (ih ψ hψ).sub ((h1.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const)

set_option maxHeartbeats 400000 in
lemma ibp0 {f : (Fin k → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : Fin k → ℝ) :
    ∫ s, fderiv ℝ f s v = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Fin k → ℝ)))
    (f := fun _ : Fin k → ℝ => (1:ℝ)) (f' := fun _ => 0) (g := f) (g' := fun s => fderiv ℝ f s v) (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by
      simpa using (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) v)))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => by simpa using (hasFDerivAt_const (1:ℝ) x).hasLineDerivAt v)
    (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v)
  simpa using h

/- test curves -/
structure TC (O : Set (Fin k → ℝ)) (Φ : (Fin k → ℝ) → H) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  comp : HasCompactSupport Φ
  sub : tsupport Φ ⊆ O

set_option maxHeartbeats 400000 in
lemma TC.der {O : Set (Fin k → ℝ)} {Φ : (Fin k → ℝ) → H} (h : TC O Φ) (v : Fin k → ℝ) :
    TC O (fun s => fderiv ℝ Φ s v) :=
  ⟨(h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.comp.fderiv_apply (𝕜 := ℝ) v,
    (tsupport_fderiv_apply_subset ℝ v).trans h.sub⟩

set_option maxHeartbeats 400000 in
lemma pair_smooth {O : Set (Fin k → ℝ)} (hO : IsOpen O) {G Φ : (Fin k → ℝ) → H} (hG : ContDiffOn ℝ ∞ G O) (h : TC O Φ) :
    ContDiff ℝ ∞ (fun s => (inner ℝ (G s) (Φ s) : ℝ)) ∧ HasCompactSupport (fun s => (inner ℝ (G s) (Φ s) : ℝ)) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s ∈ O
    · exact ((hG s hs).contDiffAt (hO.mem_nhds hs)).inner ℝ h.smooth.contDiffAt
    · have h1 : s ∉ tsupport Φ := fun hs' => hs (h.sub hs')
      have h2 : (fun s => (inner ℝ (G s) (Φ s) : ℝ)) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h1] with x hx
        rw [hx]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · apply h.comp.mono
    intro s hs
    simp only [Function.mem_support] at hs ⊢
    intro h0; apply hs; rw [h0]; simp

set_option maxHeartbeats 400000 in
lemma ibp {O : Set (Fin k → ℝ)} (hO : IsOpen O) {G Φ : (Fin k → ℝ) → H} (hG : ContDiffOn ℝ ∞ G O) (h : TC O Φ)
    (v : Fin k → ℝ) : ∫ s, (inner ℝ (fderiv ℝ G s v) (Φ s) : ℝ) = - ∫ s, (inner ℝ (G s) (fderiv ℝ Φ s v) : ℝ) := by
  obtain ⟨h1, h2⟩ := pair_smooth hO hG h
  have h3 := ibp0 (h1.of_le (by simp)) h2 v
  have hG' : ContDiffOn ℝ ∞ (fun s => fderiv ℝ G s v) O := 
    (hG.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
  obtain ⟨a1, a2⟩ := pair_smooth hO hG' h
  obtain ⟨b1, b2⟩ := pair_smooth hO hG (h.der v)
  rw [eq_neg_iff_add_eq_zero, ← integral_add (a1.continuous.integrable_of_hasCompactSupport a2)
    (b1.continuous.integrable_of_hasCompactSupport b2), ← h3]
  congr 1; ext s
  by_cases hs : s ∈ O
  · have d1 := ((hG.differentiableOn (by simp) s hs).differentiableAt (hO.mem_nhds hs)).hasFDerivAt
    have d2 := (h.smooth.differentiable (by simp) s).hasFDerivAt
    rw [(d1.inner ℝ d2).fderiv]
    simp [fderivInnerCLM_apply, add_comm]
  · have h1 : s ∉ tsupport Φ := fun hs' => hs (h.sub hs')
    have h2 : (fun s => (inner ℝ (G s) (Φ s) : ℝ)) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h1] with x hx
      rw [hx]; simp
    have h3 : Φ s = 0 := image_eq_zero_of_notMem_tsupport h1
    have h4 : fderiv ℝ Φ s = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.mp h1).fderiv_eq]; simp
    rw [h2.fderiv_eq, h3, h4]; simp

set_option maxHeartbeats 400000 in
lemma GG_weak (δ : ℝ) {N : ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → H} {Nn : ℕ → ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → H}
    {O : Set (Fin k → ℝ)} (hO : IsOpen O)
    (hN : ∀ ψ, Continuous ψ → ContDiffOn ℝ ∞ (N ψ) O) (hNn : ∀ n ψ, Continuous ψ → ContDiffOn ℝ ∞ (Nn n ψ) O)
    (hlim : ∀ ψ, Continuous ψ → ∀ s ∈ O, Tendsto (fun n => Nn n ψ s) atTop (𝓝 (N ψ s)))
    (hbd : ∀ ψ, Continuous ψ → ∃ M : ℝ, ∀ n, ∀ s ∈ O, ‖Nn n ψ s‖ ≤ M) (l : List (Fin k)) :
    ∀ ψ, Continuous ψ → ∀ Φ, TC O Φ → Tendsto (fun n => ∫ s, (inner ℝ (GG δ (Nn n) l ψ s) (Φ s) : ℝ)) atTop
      (𝓝 (∫ s, (inner ℝ (GG δ N l ψ s) (Φ s) : ℝ))) := by
  induction l with
  | nil =>
    intro ψ hψ Φ hΦ
    obtain ⟨M, hM⟩ := hbd ψ hψ
    apply tendsto_integral_of_dominated_convergence (fun s => M * ‖Φ s‖)
    · intro n
      exact (pair_smooth hO (hNn n ψ hψ) hΦ).1.continuous.aestronglyMeasurable
    · exact (hΦ.smooth.continuous.norm.integrable_of_hasCompactSupport hΦ.comp.norm).const_mul _
    · intro n
      refine ae_of_all _ (fun s => ?_)
      by_cases hs : s ∈ O
      · exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM n s hs)
      · have h3 : Φ s = 0 := image_eq_zero_of_notMem_tsupport (fun hs' => hs (hΦ.sub hs'))
        simp [h3]
    · refine ae_of_all _ (fun s => ?_)
      by_cases hs : s ∈ O
      · exact (hlim ψ hψ s hs).inner tendsto_const_nhds
      · have h3 : Φ s = 0 := image_eq_zero_of_notMem_tsupport (fun hs' => hs (hΦ.sub hs'))
        simp [h3]
  | cons j l ih =>
    intro ψ hψ Φ hΦ
    have hψ' : Continuous (fun t : Fin k → ℝ => (δ - t j) * ψ t) := by fun_prop
    have key : ∀ N' : ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → H, (∀ ψ, Continuous ψ → ContDiffOn ℝ ∞ (N' ψ) O) →
        ∫ s, (inner ℝ (GG δ N' (j :: l) ψ s) (Φ s) : ℝ) = (∫ s, (inner ℝ (GG δ N' l ψ s) (Φ s) : ℝ)) +
          ∫ s, (inner ℝ (GG δ N' l (fun t => (δ - t j) * ψ t) s) (fderiv ℝ Φ s (Pi.single j 1)) : ℝ) := by
      intro N' hN'
      have g1 := GG_smooth δ hO hN' l ψ hψ
      have g2 := GG_smooth δ hO hN' l _ hψ'
      have e1 := ibp hO g2 hΦ (Pi.single j 1)
      have g3 : ContDiffOn ℝ ∞ (fun s => fderiv ℝ (GG δ N' l (fun t => (δ - t j) * ψ t)) s (Pi.single j 1)) O := 
        (g2.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
      obtain ⟨a1, a2⟩ := pair_smooth hO g1 hΦ
      obtain ⟨b1, b2⟩ := pair_smooth hO g3 hΦ
      rw [← neg_eq_iff_eq_neg] at e1
      rw [← e1, ← sub_eq_add_neg, ← integral_sub (a1.continuous.integrable_of_hasCompactSupport a2)
        (b1.continuous.integrable_of_hasCompactSupport b2)]
      congr 1; ext s
      simp only [GG]; rw [inner_sub_left]
    rw [key N hN]
    simp_rw [fun n => key (Nn n) (hNn n)]
    exact (ih ψ hψ Φ hΦ).add (ih _ hψ' _ (hΦ.der _))

end GGdef
end DN
end

-- part 11
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Exact
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {k : ℕ}

open Classical in
/- kill coordinates -/
set_option maxHeartbeats 400000 in
noncomputable def ZZ (l : List (Fin k)) (t : Fin k → ℝ) : Fin k → ℝ := fun i => if i ∈ l then 0 else t i

set_option maxHeartbeats 400000 in
lemma ZZ_cont (l : List (Fin k)) : Continuous (ZZ l) := by
  unfold ZZ
  apply continuous_pi; intro i
  split_ifs <;> fun_prop

set_option maxHeartbeats 400000 in
lemma ZZ_mem {l : List (Fin k)} {δ : ℝ} (hδ : 0 ≤ δ) {t : Fin k → ℝ} (ht : t ∈ Cu k δ) : ZZ l t ∈ Cu k δ := by
  rw [mem_Cu] at ht ⊢
  intro i; unfold ZZ
  split_ifs
  · exact ⟨le_rfl, hδ⟩
  · exact ht i

set_option maxHeartbeats 400000 in
lemma ZZ_upd {l : List (Fin k)} {j : Fin k} (hj : j ∉ l) (t : Fin k → ℝ) (τ : ℝ) :
    ZZ l (Function.update t j τ) = ZZ l t + (τ - t j) • Pi.single j 1 := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [ZZ, hj]
  · simp [ZZ, Function.update_of_ne hij, Pi.single_eq_of_ne hij]

set_option maxHeartbeats 400000 in
lemma ZZ_upd0 {l : List (Fin k)} {j : Fin k} (t : Fin k → ℝ) :
    ZZ l (Function.update t j 0) = ZZ (j :: l) t := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [ZZ]
  · simp [ZZ, Function.update_of_ne hij, hij]

set_option maxHeartbeats 400000 in
lemma diff_int {f : (Fin k → ℝ) → H} {V O : Set (Fin k → ℝ)} (hV : IsOpen V) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f V) {δ : ℝ} (hδ : 0 ≤ δ) (hOV : ∀ s ∈ O, ∀ t ∈ Cu k δ, s + t ∈ V)
    (l : List (Fin k)) {ψ : (Fin k → ℝ) → ℝ} (hψ : Continuous ψ) {s : Fin k → ℝ} (hs : s ∈ O) :
    HasFDerivAt (fun s => ∫ t in Cu k δ, ψ t • f (s + ZZ l t)) (∫ t in Cu k δ, ψ t • fderiv ℝ f (s + ZZ l t)) s := by
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hs)
  have hcf := hf.continuousOn
  have hcf' := (hf.continuousOn_fderiv_of_isOpen hV (by simp))
  have hC := Cu_compact k δ
  have hm : ∀ s ∈ O, MapsTo (fun t => s + ZZ l t) (Cu k δ) V := fun s hs t ht => hOV s hs _ (ZZ_mem hδ ht)
  have hZ := ZZ_cont (k := k) l
  have c1 : ∀ s ∈ O, ContinuousOn (fun t => ψ t • f (s + ZZ l t)) (Cu k δ) := fun s hs =>
    hψ.continuousOn.smul (hcf.comp (by fun_prop) (hm s hs))
  have c2 : ∀ s ∈ O, ContinuousOn (fun t => ψ t • fderiv ℝ f (s + ZZ l t)) (Cu k δ) := fun s hs =>
    hψ.continuousOn.smul (hcf'.comp (by fun_prop) (hm s hs))
  have c3 : ContinuousOn (fun p : (Fin k → ℝ) × (Fin k → ℝ) => ψ p.2 • fderiv ℝ f (p.1 + ZZ l p.2)) 
      (Metric.closedBall s ε ×ˢ Cu k δ) := by
    have h1 : ContinuousOn (fun p : (Fin k → ℝ) × (Fin k → ℝ) => fderiv ℝ f (p.1 + ZZ l p.2)) (Metric.closedBall s ε ×ˢ Cu k δ) :=
      hcf'.comp (by fun_prop) (fun p hp => hm _ (hεO hp.1) hp.2)
    exact (hψ.comp continuous_snd).continuousOn.smul h1
  obtain ⟨M, hM⟩ := ((isCompact_closedBall s ε).prod hC).exists_bound_of_continuousOn c3
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.closedBall s ε) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds s hε)
  · filter_upwards [hO.mem_nhds hs] with s' hs'
    exact (c1 s' hs').aestronglyMeasurable hC.measurableSet
  · exact (c1 s hs).integrableOn_compact hC
  · exact (c2 s hs).aestronglyMeasurable hC.measurableSet
  · rw [ae_restrict_iff' hC.measurableSet]
    exact ae_of_all _ (fun t ht s' hs' => hM (s', t) ⟨hs', ht⟩)
  · exact integrableOn_const hC.measure_lt_top.ne
  · rw [ae_restrict_iff' hC.measurableSet]
    refine ae_of_all _ (fun t ht s' hs' => ?_)
    have h1 := ((hf.differentiableOn (by simp) _ (hm s' (hεO hs') ht)).differentiableAt (hV.mem_nhds (hm s' (hεO hs') ht))).hasFDerivAt
    have h2 : HasFDerivAt (fun s' : Fin k → ℝ => s' + ZZ l t) (ContinuousLinearMap.id ℝ _) s' := (hasFDerivAt_id s').add_const _
    exact (h1.comp s' h2).const_smul (ψ t)

set_option maxHeartbeats 400000 in
lemma GG_exact {f : (Fin k → ℝ) → H} {V O : Set (Fin k → ℝ)} (hV : IsOpen V) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f V) {δ : ℝ} (hδ : 0 ≤ δ) (hOV : ∀ s ∈ O, ∀ t ∈ Cu k δ, s + t ∈ V)
    {N : ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → H} 
    (hN : ∀ ψ, Continuous ψ → ∀ s ∈ O, N ψ s = ∫ t in Cu k δ, ψ t • f (s + t)) (l : List (Fin k)) (hl : l.Nodup) :
    ∀ ψ, Continuous ψ → (∀ j ∈ l, ∀ t τ, ψ (Function.update t j τ) = ψ t) → ∀ s ∈ O,
      GG δ N l ψ s = ∫ t in Cu k δ, ψ t • f (s + ZZ l t) := by
  induction l with
  | nil =>
    intro ψ hψ _ s hs
    simp only [GG]
    rw [hN ψ hψ s hs]
    have : ∀ t : Fin k → ℝ, ZZ [] t = t := fun t => by ext i; simp [ZZ]
    simp [this]
  | cons j l ih =>
    intro ψ hψ hind s hs
    rw [List.nodup_cons] at hl
    have hjl := hl.1
    have hψ' : Continuous (fun t : Fin k → ℝ => (δ - t j) * ψ t) := by fun_prop
    have i1 := ih hl.2 ψ hψ (fun i hi => hind i (List.mem_cons_of_mem _ hi)) s hs
    have i2 := ih hl.2 _ hψ' (fun i hi t τ => by
      have hij : j ≠ i := fun h => hjl (h ▸ hi)
      beta_reduce
      rw [hind i (List.mem_cons_of_mem _ hi), Function.update_of_ne hij])
    have d1 := diff_int hV hO hf hδ hOV l hψ' hs
    have hC := Cu_compact k δ
    have hm : MapsTo (fun t => s + ZZ l t) (Cu k δ) V := fun t ht => hOV s hs _ (ZZ_mem hδ ht)
    have hZ := ZZ_cont (k := k) l
    have hcf := hf.continuousOn
    have hcf' := (hf.continuousOn_fderiv_of_isOpen hV (by simp))
    have c1 : ContinuousOn (fun t => ψ t • f (s + ZZ l t)) (Cu k δ) := hψ.continuousOn.smul (hcf.comp (by fun_prop) hm)
    have c2 : ContinuousOn (fun t => fderiv ℝ f (s + ZZ l t)) (Cu k δ) := hcf'.comp (by fun_prop) hm
    have c3 : ContinuousOn (fun t => ψ t • fderiv ℝ f (s + ZZ l t) (Pi.single j 1)) (Cu k δ) :=
      hψ.continuousOn.smul (c2.clm_apply continuousOn_const)
    have d2 : fderiv ℝ (GG δ N l (fun t => (δ - t j) * ψ t)) s (Pi.single j 1) =
        ∫ t in Cu k δ, (δ - t j) • (ψ t • fderiv ℝ f (s + ZZ l t) (Pi.single j 1)) := by
      have e1 : GG δ N l (fun t => (δ - t j) * ψ t) =ᶠ[𝓝 s] (fun s => ∫ t in Cu k δ, ((δ - t j) * ψ t) • f (s + ZZ l t)) := by
        filter_upwards [hO.mem_nhds hs] with s' hs' using i2 s' hs'
      rw [e1.fderiv_eq, d1.fderiv, ContinuousLinearMap.integral_apply]
      · congr 1; ext t; simp [mul_smul]
      · exact (hψ'.continuousOn.smul c2).integrableOn_compact hC
    have hcu := cube_id hδ j c1 c3 (by
      intro t ht
      have h1 : HasFDerivAt f (fderiv ℝ f (s + ZZ l t)) (s + ZZ l t) :=
        ((hf.differentiableOn (by simp) _ (hm ht)).differentiableAt (hV.mem_nhds (hm ht))).hasFDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => s + ZZ l (Function.update t j τ)) (Pi.single j 1) (t j) := by
        simp only [ZZ_upd hjl]
        have := (((hasDerivAt_id (t j)).sub_const (t j)).smul_const (Pi.single j (1:ℝ) : Fin k → ℝ)).const_add (ZZ l t)
        simpa using this.const_add s
      have h3 : s + ZZ l (Function.update t j (t j)) = s + ZZ l t := by simp
      rw [← h3] at h1
      have h4 := (h1.comp_hasDerivAt (t j) h2).const_smul (ψ t)
      rw [h3] at h4
      refine h4.congr_of_eventuallyEq (Eventually.of_forall (fun τ => ?_))
      simp only [Function.comp, Pi.smul_apply]
      rw [hind j List.mem_cons_self])
    have c4 : ContinuousOn (fun t => (δ - t j) • (ψ t • fderiv ℝ f (s + ZZ l t) (Pi.single j 1))) (Cu k δ) :=
      ((by fun_prop : Continuous (fun t : Fin k → ℝ => δ - t j)).continuousOn).smul c3
    simp only [GG]
    rw [i1, d2, ← integral_sub (c1.integrableOn_compact hC) (c4.integrableOn_compact hC), hcu]
    congr 1; ext t
    rw [hind j List.mem_cons_self, ZZ_upd0]

set_option maxHeartbeats 400000 in
lemma GG_full {f : (Fin k → ℝ) → H} {V O : Set (Fin k → ℝ)} (hV : IsOpen V) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f V) {δ : ℝ} (hδ : 0 < δ) (hOV : ∀ s ∈ O, ∀ t ∈ Cu k δ, s + t ∈ V)
    {N : ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → H} 
    (hN : ∀ ψ, Continuous ψ → ∀ s ∈ O, N ψ s = ∫ t in Cu k δ, ψ t • f (s + t)) {s : Fin k → ℝ} (hs : s ∈ O) :
    GG δ N (List.finRange k) (fun _ => (δ ^ k)⁻¹) s = f s := by
  rw [GG_exact hV hO hf hδ.le hOV hN (List.finRange k) (List.nodup_finRange k) _ continuous_const (by simp) s hs]
  have : ∀ t : Fin k → ℝ, ZZ (List.finRange k) t = 0 := fun t => by ext i; simp [ZZ]
  simp only [this, add_zero]
  rw [setIntegral_const, smul_smul]
  have hv : (volume : Measure (Fin k → ℝ)).real (Cu k δ) = δ ^ k := by
    rw [Measure.real, Cu, Real.volume_Icc_pi_toReal (a := 0) (b := fun _ => δ) (fun i => hδ.le)]; simp
  rw [hv, mul_inv_cancel₀ (by positivity), one_smul]

end Exact

section TT
variable {D1 D2 D3 : Type} 
  [TopologicalSpace D1] [CompactSpace D1] [MeasurableSpace D1] [BorelSpace D1] [SecondCountableTopology D1] [T2Space D1]
  [TopologicalSpace D2] [CompactSpace D2] [MeasurableSpace D2] [BorelSpace D2] [SecondCountableTopology D2] 
  [TopologicalSpace D3] [CompactSpace D3] [MeasurableSpace D3] [BorelSpace D3] [SecondCountableTopology D3] [T2Space D3]
  (m1 : Measure D1) [IsFiniteMeasure m1] (m2 : Measure D2) [IsFiniteMeasure m2] (m3 : Measure D3) [IsFiniteMeasure m3]
  [m3.WeaklyRegular]

set_option maxHeartbeats 400000 in
lemma cint {D : Type} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D] (m : Measure D) [IsFiniteMeasure m]
    {f : D → ℝ} (hf : Continuous f) : Integrable f m := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/- integration by parts -/
set_option maxHeartbeats 400000 in
noncomputable def SS (ψ : C(D2, ℝ)) (j : C(D1 × D2, D3)) : C(D3, ℝ) →ₗ[ℝ] C(D1, ℝ) where
  toFun c := ⟨fun x => ∫ t, ψ t * c (j (x, t)) ∂m2, by
    have h : Continuous (Function.uncurry (fun (x : D1) (t : D2) => ψ t * c (j (x, t)))) :=
      (ψ.continuous.comp continuous_snd).mul (c.continuous.comp j.continuous)
    have := continuous_parametric_integral_of_continuous (μ := m2) h isCompact_univ
    simpa using this⟩
  map_add' c c' := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
    rw [integral_add (cint m2 (by fun_prop)) (cint m2 (by fun_prop))]
  map_smul' a c := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1; ext t; ring

set_option maxHeartbeats 400000 in
lemma SS_apply (ψ : C(D2, ℝ)) (j : C(D1 × D2, D3)) (c : C(D3, ℝ)) (x : D1) :
    SS m2 ψ j c x = ∫ t, ψ t * c (j (x, t)) ∂m2 := rfl

set_option maxHeartbeats 400000 in
lemma csc (f g : C(D2, ℝ)) : (∫ t, f t * g t ∂m2) ^ 2 ≤ (∫ t, f t * f t ∂m2) * ∫ t, g t * g t ∂m2 := by
  rw [← inner_tL, ← inner_tL, ← inner_tL]
  have h := abs_real_inner_le_norm (tL m2 f) (tL m2 g)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow, ← sq_abs]
  gcongr

set_option maxHeartbeats 400000 in
lemma exists_T (ψ : C(D2, ℝ)) (j : C(D1 × D2, D3))
    (hj : ∀ c : C(D3, ℝ), (∀ x, 0 ≤ c x) → ∫ p, c (j p) ∂(m1.prod m2) ≤ ∫ x, c x ∂m3) :
    ∃ T : Lp ℝ 2 m3 →L[ℝ] Lp ℝ 2 m1, ∀ c : C(D3, ℝ), T (tL m3 c) = tL m1 (SS m2 ψ j c) := by
  let f : C(D3, ℝ) →ₗ[ℝ] Lp ℝ 2 m1 := (tL m1 : C(D1, ℝ) →ₗ[ℝ] Lp ℝ 2 m1).comp (SS m2 ψ j)
  let e : C(D3, ℝ) →ₗ[ℝ] Lp ℝ 2 m3 := (tL m3 : C(D3, ℝ) →ₗ[ℝ] Lp ℝ 2 m3)
  have hd : DenseRange e := ContinuousMap.toLp_denseRange ℝ m3 ℝ (by simp)
  set B := ∫ t, ψ t * ψ t ∂m2
  have hB : 0 ≤ B := integral_nonneg (fun t => mul_self_nonneg _)
  have hn : ∀ c, ‖f c‖ ≤ √B * ‖e c‖ := by
    intro c
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hB, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change inner ℝ (tL m1 (SS m2 ψ j c)) (tL m1 (SS m2 ψ j c)) ≤ B * inner ℝ (tL m3 c) (tL m3 c)
    rw [inner_tL, inner_tL]
    have h1 := hj (c * c) (fun x => mul_self_nonneg _)
    simp only [ContinuousMap.mul_apply] at h1
    rw [integral_prod _ (cint _ (by fun_prop))] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hB)
    rw [← integral_const_mul]
    have hcc : Continuous (fun x : D1 => ∫ t, c (j (x, t)) * c (j (x, t)) ∂m2) := by
      have h : Continuous (Function.uncurry (fun (x : D1) (t : D2) => c (j (x, t)) * c (j (x, t)))) :=
        (c.continuous.comp j.continuous).mul (c.continuous.comp j.continuous)
      have := continuous_parametric_integral_of_continuous (μ := m2) h isCompact_univ
      simpa using this
    apply integral_mono (cint m1 (by fun_prop)) (cint m1 (by fun_prop))
    intro x
    beta_reduce
    rw [SS_apply, ← pow_two]
    exact csc m2 ψ ⟨fun t => c (j (x, t)), by fun_prop⟩
  exact ⟨f.extendOfNorm e, fun c => LinearMap.extendOfNorm_eq hd ⟨_, hn⟩ c⟩

end TT
end DN
end

-- part 12
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Rep
variable {k : ℕ}

set_option maxHeartbeats 400000 in
lemma comap_fin {X : Type} [MeasureSpace X] {S : Set X} (hS : MeasurableSet S) (h : volume S < ⊤) :
    IsFiniteMeasure (Measure.comap (Subtype.val : ↥S → X) volume) := by
  constructor
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hs) _ MeasurableSet.univ]
  simpa using h

/- measure on an interval -/
set_option maxHeartbeats 400000 in
noncomputable abbrev mI (a b : ℝ) : Measure ↥(Icc a b) := Measure.comap Subtype.val volume
/- measure on a cube -/
set_option maxHeartbeats 400000 in
noncomputable abbrev mC (k : ℕ) (δ : ℝ) : Measure ↥(Cu k δ) := Measure.comap Subtype.val volume

set_option maxHeartbeats 400000 in
instance instFinI (a b : ℝ) : IsFiniteMeasure (mI a b) := comap_fin measurableSet_Icc isCompact_Icc.measure_lt_top
set_option maxHeartbeats 400000 in
instance instFinC (k : ℕ) (δ : ℝ) : IsFiniteMeasure (mC k δ) :=
  comap_fin (Cu_compact k δ).measurableSet (Cu_compact k δ).measure_lt_top
set_option maxHeartbeats 400000 in
instance instCompC (k : ℕ) (δ : ℝ) : CompactSpace ↥(Cu k δ) := isCompact_iff_compactSpace.mp (Cu_compact k δ)

/- left end -/
set_option maxHeartbeats 400000 in
noncomputable def la (za : XX k) (R : ℝ) : ℝ := max 0 (za.1 - R/4)
set_option maxHeartbeats 400000 in
noncomputable def lb (za : XX k) (R : ℝ) : ℝ := za.1 + R/4

set_option maxHeartbeats 400000 in
lemma la_lt {za : XX k} {R : ℝ} (hz : 0 ≤ za.1) (hR : 0 < R) : la za R < lb za R := by
  unfold la lb; rw [max_lt_iff]; constructor <;> linarith

set_option maxHeartbeats 400000 in
lemma mem_near {za : XX k} {R r : ℝ} (hR : 0 < R) (hr : R/4 ≤ r) {x : ℝ} (hx : x ∈ Icc (la za R) (lb za R)) {y : Fin k → ℝ} (hy : ‖y‖ ≤ r) :
    (x, za.2 + y) ∈ Metric.closedBall za r ∩ {z : XX k | 0 ≤ z.1} := by
  obtain ⟨h1, h2⟩ := hx
  unfold la at h1; unfold lb at h2
  rw [max_le_iff] at h1
  refine ⟨?_, h1.1⟩
  rw [mem_closedBall_iff_norm, Prod.norm_def, max_le_iff]
  constructor
  · simp only [Prod.fst_sub, Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.2]
  · simpa using hy

set_option maxHeartbeats 400000 in
lemma mem_near' {za : XX k} {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x ∈ Icc (la za R) (lb za R)) {y : Fin k → ℝ} (hy : ‖y‖ ≤ R) :
    (x, za.2 + y) ∈ Kb za R := mem_near hR (by linarith) hx hy

set_option maxHeartbeats 400000 in
lemma Cu_norm {δ : ℝ} (hδ : 0 ≤ δ) {t : Fin k → ℝ} (ht : t ∈ Cu k δ) : ‖t‖ ≤ δ := by
  rw [pi_norm_le_iff_of_nonneg hδ]
  intro i
  have := mem_Cu.mp ht i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

/- slice of a derivative -/
set_option maxHeartbeats 400000 in
noncomputable def slc (za : XX k) (R : ℝ) (q : Option (Fin (k+1))) (W : XX k → ℝ) (y : Fin k → ℝ) :
    C(↥(Icc (la za R) (lb za R)), ℝ) := cm (Icc (la za R) (lb za R)) (fun x => pd (Kb za R) q W (x, za.2 + y))

/- slice as square integrable function -/
set_option maxHeartbeats 400000 in
noncomputable def sl (za : XX k) (R : ℝ) (q : Option (Fin (k+1))) (W : XX k → ℝ) (y : Fin k → ℝ) :
    Lp ℝ 2 (mI (la za R) (lb za R)) := tL (mI (la za R) (lb za R)) (slc za R q W y)

set_option maxHeartbeats 400000 in
lemma slc_apply {za : XX k} {R : ℝ} (hz : 0 ≤ za.1) (hR : 0 < R) (q : Option (Fin (k+1))) {W : XX k → ℝ}
    (hW : ContDiffOn ℝ ∞ W (Kb za R)) {y : Fin k → ℝ} (hy : ‖y‖ ≤ R) (x : ↥(Icc (la za R) (lb za R))) :
    slc za R q W y x = pd (Kb za R) q W (x, za.2 + y) := by
  unfold slc
  rw [cm_apply]
  exact (pd_smooth (Kb_uniq hz hR) q hW).continuousOn.comp (by fun_prop) (fun x hx => mem_near' hR hx hy)

set_option maxHeartbeats 400000 in
lemma slc_gen_smooth {za : XX k} {R : ℝ} (hz : 0 ≤ za.1) (hR : 0 < R) {F : XX k → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Kb za R)) :
    ContDiffOn ℝ ∞ (fun y : Fin k → ℝ => cm (Icc (la za R) (lb za R)) (fun x => F (x, za.2 + y))) (Metric.ball 0 R) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : (Fin k → ℝ) × ℝ => F (p.2, za.2 + p.1))
      (Metric.ball 0 R ×ˢ Icc (la za R) (lb za R)) := by
    refine hF.comp (by fun_prop) ?_
    rintro ⟨y, x⟩ hp
    exact mem_near' hR hp.2 (mem_ball_zero_iff.mp hp.1).le
  exact curry_smooth Metric.isOpen_ball (uniqueDiffOn_Icc (la_lt hz hR)) h1

set_option maxHeartbeats 400000 in
lemma slc_smooth {za : XX k} {R : ℝ} (hz : 0 ≤ za.1) (hR : 0 < R) (q : Option (Fin (k+1))) {W : XX k → ℝ}
    (hW : ContDiffOn ℝ ∞ W (Kb za R)) : ContDiffOn ℝ ∞ (slc za R q W) (Metric.ball 0 R) :=
  slc_gen_smooth hz hR (pd_smooth (Kb_uniq hz hR) q hW)

set_option maxHeartbeats 400000 in
lemma sl_smooth {za : XX k} {R : ℝ} (hz : 0 ≤ za.1) (hR : 0 < R) (q : Option (Fin (k+1))) {W : XX k → ℝ}
    (hW : ContDiffOn ℝ ∞ W (Kb za R)) : ContDiffOn ℝ ∞ (sl za R q W) (Metric.ball 0 R) :=
  (tL (mI (la za R) (lb za R))).contDiff.comp_contDiffOn (slc_smooth hz hR q hW)

variable {za : XX k} {R : ℝ} {χ : XX k → ℝ} {C : ℝ≥0}

set_option maxHeartbeats 400000 in
lemma pd_Ph (h : Cut za R χ C) (hz : 0 ≤ za.1) (hR : 0 < R) {s : Fin k → ℝ} (hs : Adm R C s) (q : Option (Fin (k+1)))
    {W : XX k → ℝ} (hW : ContDiffOn ℝ ∞ W (Kb za R)) {z : XX k} (hzK : z ∈ Kb za R) (hz4 : z ∈ Metric.closedBall za (R/4)) :
    pd (Kb za R) q (W ∘ Ph χ (0, s)) z = pd (Kb za R) q W (z + (0, s)) := by
  have h1 : χ z = 1 := h.one z hz4
  have h2 : Ph χ (0, s) z = z + (0, s) := by simp [Ph, h1]
  have h3 : fderiv ℝ χ z = 0 := by
    apply IsLocalMax.fderiv_eq_zero
    exact Eventually.of_forall (fun y => by rw [h1]; exact h.le_one y)
  cases q with
  | none => simp only [pd_none, Function.comp]; rw [h2]
  | some i =>
    simp only [pd_some]
    rw [fdw_comp h hz hR hs (hW.differentiableOn (by simp)) hzK, h2]
    simp [dPh, h3]

/- embedding of the small box -/
set_option maxHeartbeats 400000 in
def jj (za : XX k) {R : ℝ} (hR : 0 < R) : C(↥(Icc (la za R) (lb za R)) × ↥(Cu k (R/4)), ↥(Kb za R)) :=
  ⟨fun p => ⟨(p.1, za.2 + p.2), mem_near' hR p.1.2 ((Cu_norm (by linarith) p.2.2).trans (by linarith))⟩, by fun_prop⟩

set_option maxHeartbeats 400000 in
lemma jj_int (hz : 0 ≤ za.1) (hR : 0 < R) (c : C(↥(Kb za R), ℝ)) (hc : ∀ x, 0 ≤ c x) :
    ∫ p, c (jj za hR p) ∂((mI (la za R) (lb za R)).prod (mC k (R/4))) ≤ ∫ x, c x ∂(mK (Kb za R)) := by
  classical
  let g : XX k → ℝ := fun z => if h : z ∈ Kb za R then c ⟨z, h⟩ else 0
  have hgc : ∀ z : ↥(Kb za R), g z = c z := fun z => by simp [g]
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    simp only [g]; split_ifs
    · exact hc _
    · exact le_rfl
  have hgcont : ContinuousOn g (Kb za R) := by
    rw [continuousOn_iff_continuous_restrict]
    exact c.continuous.congr (fun z => (hgc z).symm)
  have hKc := Kb_compact za R
  let v : XX k := (0, za.2)
  let K1 : Set (XX k) := Icc (la za R) (lb za R) ×ˢ Cu k (R/4)
  have hK1 : IsCompact K1 := isCompact_Icc.prod (Cu_compact k _)
  have hmaps : MapsTo (fun z : XX k => z + v) K1 (Kb za R) := by
    intro z hz1
    have : z + v = (z.1, za.2 + z.2) := by ext <;> simp [v, add_comm]
    change z + v ∈ _
    rw [this]
    exact mem_near' hR hz1.1 ((Cu_norm (by linarith) hz1.2).trans (by linarith))
  have e1 : ∫ p, c (jj za hR p) ∂((mI (la za R) (lb za R)).prod (mC k (R/4))) = ∫ z in K1, g (z + v) := by
    rw [integral_prod _ (cint _ (by fun_prop))]
    have h1 : IntegrableOn (fun z : XX k => g (z + v)) K1 (volume.prod volume) :=
      (hgcont.comp (by fun_prop) hmaps).integrableOn_compact hK1
    rw [Measure.volume_eq_prod, setIntegral_prod _ h1, 
      ← integral_subtype_comap measurableSet_Icc (fun x : ℝ => ∫ y in Cu k (R/4), g (((x, y) : XX k) + v))]
    congr 1; ext x
    rw [← integral_subtype_comap (Cu_compact k _).measurableSet (fun y => g ((((x : ℝ), y) : XX k) + v))]
    congr 1; ext t
    rw [← hgc]
    congr 1
    ext <;> simp [jj, v, add_comm]
  have e2 : ∫ z in K1, g (z + v) = ∫ z in (fun z => z + v) '' K1, g z := by
    have mp := measurePreserving_add_right (volume : Measure (XX k)) v
    rw [mp.setIntegral_image_emb (measurableEmbedding_addRight v)]
  rw [e1, e2]
  simp_rw [← hgc]
  rw [int_mK hKc.measurableSet g]
  apply setIntegral_mono_set (hgcont.integrableOn_compact hKc) (ae_of_all _ hg0)
  exact (image_subset_iff.mpr hmaps).eventuallyLE

set_option maxHeartbeats 400000 in
lemma Rep (hk : 0 < k) (hz : 0 ≤ za.1) (hR : 0 < R)
    {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (Kb za R)) {c : ℝ} (hc : 0 < c)
    (hel : ∀ z ∈ Kb za R, ∀ ξ : Fin (k+1) → ℝ, c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j z * ξ j * ξ i)
    {W : ℕ → XX k → ℝ} (hW : ∀ n, ContDiffOn ℝ ∞ (W n) (Kb za R))
    (hWb : ∀ n, ∀ z ∈ Kb za R, z.1 = 0 → W n z = W 0 z) {U0 : LL za R}
    (hWc : Tendsto (fun n => JJ za R (W n)) atTop (𝓝 U0))
    (hWe : ∀ w, Vloc za R w → Tendsto (fun n => ∫ z in Kb za R, bf (Kb za R) A (W n) w z) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R/4 ∧ ∃ u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R)),
      (∀ q, ContDiffOn ℝ ∞ (u q) (Metric.ball 0 δ)) ∧ ∀ q Φ, TC (Metric.ball 0 δ) Φ →
        Tendsto (fun n => ∫ s, (inner ℝ (sl za R q (W n) s) (Φ s) : ℝ)) atTop (𝓝 (∫ s, (inner ℝ (u q s) (Φ s) : ℝ))) := by
  obtain ⟨χ, C, h⟩ := exists_cut za hR
  obtain ⟨δ0, hδ0, hadm0, U, hU, hUl, M, hM⟩ := slide hk h hz hR hA hc hel hW hWb hWc hWe
  set δ := min δ0 (R/4)
  have hδ : 0 < δ := lt_min hδ0 (by linarith)
  have hsub : Metric.ball (0 : Fin k → ℝ) δ ⊆ Metric.ball 0 δ0 := Metric.ball_subset_ball (min_le_left _ _)
  have hadm : ∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ, Adm R C s := fun s hs => hadm0 s (hsub hs)
  have hC := Cu_compact k (R/4)
  have hT : ∀ ψ : (Fin k → ℝ) → ℝ, ∃ T : Lp ℝ 2 (mK (Kb za R)) →L[ℝ] Lp ℝ 2 (mI (la za R) (lb za R)),
      ∀ hψ : Continuous ψ, ∀ c : C(↥(Kb za R), ℝ), T (tL _ c) = 
        tL _ (SS (mC k (R/4)) ⟨fun t => ψ t, by fun_prop⟩ (jj za hR) c) := by
    intro ψ
    by_cases hψ : Continuous ψ
    · obtain ⟨T, hT⟩ := exists_T (mI (la za R) (lb za R)) (mC k (R/4)) (mK (Kb za R)) ⟨fun t => ψ t, by fun_prop⟩ (jj za hR)
        (jj_int hz hR)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hψ⟩
  choose T hT using hT
  refine ⟨δ, hδ, min_le_right _ _, 
    fun q => GG (R/4) (fun ψ s => T ψ (U s q)) (List.finRange k) (fun _ => ((R/4) ^ k)⁻¹), ?_⟩
  have smN : ∀ q ψ, Continuous ψ → ContDiffOn ℝ ∞ (fun s => T ψ (U s q)) (Metric.ball 0 δ) := by
    intro q ψ _
    exact ((T ψ).contDiff.comp (PiLp.proj 2 (fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R))) q : LL za R →L[ℝ] _).contDiff).comp_contDiffOn
      (hU.mono hsub)
  have smNn : ∀ q n ψ, Continuous ψ → ContDiffOn ℝ ∞ (fun s => T ψ (JJ za R (W n ∘ Ph χ (0, s)) q)) (Metric.ball 0 δ) := by
    intro q n ψ _
    exact ((T ψ).contDiff.comp (PiLp.proj 2 (fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R))) q : LL za R →L[ℝ] _).contDiff).comp_contDiffOn
      (JJPh_smooth h hz hR Metric.isOpen_ball hadm (hW n))
  refine ⟨fun q => GG_smooth (R/4) Metric.isOpen_ball (smN q) _ _ continuous_const, ?_⟩
  intro q Φ hΦ
  have hweak := GG_weak (R/4) (N := fun ψ s => T ψ (U s q)) (Nn := fun n ψ s => T ψ (JJ za R (W n ∘ Ph χ (0, s)) q))
    Metric.isOpen_ball (smN q) (fun n => smNn q n) (by
      intro ψ _ s hs
      exact ((((T ψ).comp (PiLp.proj 2 (fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R))) q : LL za R →L[ℝ] _)).continuous.tendsto _).comp
        (hUl s (hsub hs)))) (by
      intro ψ _
      refine ⟨‖T ψ‖ * M, fun n s hs => ((T ψ).le_opNorm _).trans ?_⟩
      gcongr
      exact (PiLp.norm_apply_le _ q).trans (hM n s (hsub hs))) (List.finRange k) (fun _ => ((R/4) ^ k)⁻¹) continuous_const Φ hΦ
  refine hweak.congr (fun n => ?_)
  congr 1; ext s
  by_cases hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ
  swap
  · have h3 : Φ s = 0 := image_eq_zero_of_notMem_tsupport (fun hs' => hs (hΦ.sub hs'))
    rw [h3]; simp
  congr 1
  have hOV : ∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ, ∀ t ∈ Cu k (R/4), s + t ∈ Metric.ball (0 : Fin k → ℝ) R := by
    intro s hs t ht
    rw [mem_ball_zero_iff]
    have h1 := (hadm s hs).2
    have h2 := Cu_norm (by linarith : 0 ≤ R/4) ht
    linarith [norm_add_le s t]
  refine GG_full Metric.isOpen_ball Metric.isOpen_ball (sl_smooth hz hR q (hW n)) (by linarith : 0 < R/4) hOV ?_ hs
  intro ψ hψ s hs
  have hcc : ContinuousOn (fun t => ψ t • slc za R q (W n) (s + t)) (Cu k (R/4)) :=
    hψ.continuousOn.smul ((slc_smooth hz hR q (hW n)).continuousOn.comp (by fun_prop) (fun t ht => hOV s hs t ht))
  have hint := hcc.integrableOn_compact (μ := volume) hC
  rw [JJ_apply, hT ψ hψ]
  have e1 : ∀ t, ψ t • sl za R q (W n) (s + t) = tL (mI (la za R) (lb za R)) (ψ t • slc za R q (W n) (s + t)) := by
    intro t; rw [map_smul]; rfl
  simp_rw [e1]
  rw [ContinuousLinearMap.integral_comp_comm _ hint]
  congr 1
  ext x
  rw [SS_apply, ContinuousMap.integral_apply hint]
  have e2 := integral_subtype_comap (μ := volume) hC.measurableSet (fun t => (ψ t • slc za R q (W n) (s + t)) x)
  rw [← e2]
  congr 1; ext t
  have hm4 := mem_near (za := za) hR le_rfl x.2 (Cu_norm (by linarith : 0 ≤ R/4) t.2)
  have hmK : ((x : ℝ), za.2 + (t : Fin k → ℝ)) ∈ Kb za R := ⟨Metric.closedBall_subset_closedBall (by linarith) hm4.1, hm4.2⟩
  have e3 : cm (Kb za R) (pd (Kb za R) q (W n ∘ Ph χ (0, s))) (jj za hR (x, t)) = 
      pd (Kb za R) q (W n ∘ Ph χ (0, s)) ((x : ℝ), za.2 + (t : Fin k → ℝ)) := by
    rw [cm_apply (pd_smooth (Kb_uniq hz hR) q (cdo_Ph h hR (hadm s hs) (hW n))).continuousOn]; rfl
  simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  rw [e3, pd_Ph h hz hR (hadm s hs) q (hW n) hmK hm4.1, slc_apply hz hR q (hW n) (mem_ball_zero_iff.mp (hOV s hs t t.2)).le]
  congr 2
  ext i
  · simp
  · simp only [Prod.snd_add, Pi.add_apply]; ring

end Rep
end DN
end

-- part 13
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section OneD
variable {a b : ℝ} (hab : a < b)

/- extension by constants -/
set_option maxHeartbeats 400000 in
noncomputable def ex (r : C(↥(Icc a b), ℝ)) (x : ℝ) : ℝ := r (projIcc a b hab.le x)

set_option maxHeartbeats 400000 in
lemma ex_cont (r : C(↥(Icc a b), ℝ)) : Continuous (ex hab r) := r.continuous.comp continuous_projIcc

set_option maxHeartbeats 400000 in
lemma ex_mem (r : C(↥(Icc a b), ℝ)) (x : ↥(Icc a b)) : ex hab r x = r x := by
  simp [ex]

set_option maxHeartbeats 400000 in
lemma ex_of (r : C(↥(Icc a b), ℝ)) {x : ℝ} (hx : x ∈ Icc a b) : ex hab r x = r ⟨x, hx⟩ := ex_mem hab r ⟨x, hx⟩

set_option maxHeartbeats 400000 in
lemma int_mI (f : ℝ → ℝ) : ∫ x, f x ∂(mI a b) = ∫ x in Icc a b, f x := integral_subtype_comap measurableSet_Icc f

set_option maxHeartbeats 400000 in
lemma int_mI' (r : C(↥(Icc a b), ℝ)) : ∫ x, r x ∂(mI a b) = ∫ x in Icc a b, ex hab r x := by
  rw [← int_mI]; congr 1; ext x; rw [ex_mem]

/- primitive as a linear map -/
set_option maxHeartbeats 400000 in
noncomputable def PZ0 : C(↥(Icc a b), ℝ) →ₗ[ℝ] C(↥(Icc a b), ℝ) where
  toFun r := ⟨fun x => ∫ ξ in a..(x:ℝ), ex hab r ξ, by
    have := intervalIntegral.continuous_primitive (μ := volume) (f := ex hab r) (fun a b => (ex_cont hab r).intervalIntegrable a b) a
    exact this.comp continuous_subtype_val⟩
  map_add' r r' := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw [← intervalIntegral.integral_add ((ex_cont hab r).intervalIntegrable _ _) ((ex_cont hab r').intervalIntegrable _ _)]
    rfl
  map_smul' c r := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]; rfl

set_option maxHeartbeats 400000 in
lemma one_sq : inner ℝ (tL (mI a b) 1) (tL (mI a b) 1) = max (b - a) 0 := by
  rw [inner_tL]
  simp only [ContinuousMap.one_apply, mul_one]
  rw [int_mI (fun _ => (1:ℝ))]
  simp [Measure.real, ENNReal.toReal_ofReal']

set_option maxHeartbeats 400000 in
lemma PZ0_bd (r : C(↥(Icc a b), ℝ)) : ‖PZ0 hab r‖ ≤ √(b - a) * ‖tL (mI a b) r‖ := by
  have hba : 0 ≤ b - a := by linarith
  have h1 : ∫ x in Icc a b, |ex hab r x| ≤ √(b - a) * ‖tL (mI a b) r‖ := by
    have h2 := csc (mI a b) 1 ⟨fun x => |r x|, by fun_prop⟩
    rw [← inner_tL 1 1, one_sq, max_eq_left hba] at h2
    simp only [ContinuousMap.one_apply, one_mul, ContinuousMap.coe_mk, abs_mul_abs_self] at h2
    rw [← inner_tL, real_inner_self_eq_norm_sq] at h2
    have h3 : ∫ x in Icc a b, |ex hab r x| = ∫ x, |r x| ∂(mI a b) := by
      rw [← int_mI]; congr 1; ext x; rw [ex_mem]
    rw [h3]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hba]; exact h2
  refine le_trans ?_ h1
  rw [ContinuousMap.norm_le _ (integral_nonneg (fun x => abs_nonneg _))]
  intro x
  change ‖∫ ξ in a..(x:ℝ), ex hab r ξ‖ ≤ _
  refine (intervalIntegral.norm_integral_le_integral_norm x.2.1).trans ?_
  rw [intervalIntegral.integral_of_le x.2.1]
  apply setIntegral_mono_set ((ex_cont hab r).abs.continuousOn.integrableOn_compact isCompact_Icc) (ae_of_all _ (fun x => abs_nonneg _))
  exact (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right x.2.2)).eventuallyLE

/- primitive -/
set_option maxHeartbeats 400000 in
noncomputable def PH : Lp ℝ 2 (mI a b) →L[ℝ] C(↥(Icc a b), ℝ) :=
  (PZ0 hab).extendOfNorm (tL (mI a b) : C(↥(Icc a b), ℝ) →ₗ[ℝ] Lp ℝ 2 (mI a b))

set_option maxHeartbeats 400000 in
lemma tL_dense : DenseRange (tL (mI a b)) := ContinuousMap.toLp_denseRange ℝ (mI a b) ℝ (by simp)

set_option maxHeartbeats 400000 in
lemma PH_tL (r : C(↥(Icc a b), ℝ)) : PH hab (tL (mI a b) r) = PZ0 hab r :=
  LinearMap.extendOfNorm_eq (tL_dense) ⟨_, PZ0_bd hab⟩ r

set_option maxHeartbeats 400000 in
lemma PH_tL_apply (r : C(↥(Icc a b), ℝ)) (x : ↥(Icc a b)) : PH hab (tL (mI a b) r) x = ∫ ξ in a..(x:ℝ), ex hab r ξ := by
  rw [PH_tL]; rfl

/- constants -/
set_option maxHeartbeats 400000 in
noncomputable def cst : ℝ →L[ℝ] C(↥(Icc a b), ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight 1

set_option maxHeartbeats 400000 in
lemma cst_apply (t : ℝ) (x : ↥(Icc a b)) : (cst t : C(↥(Icc a b), ℝ)) x = t := by simp [cst]

/- average -/
set_option maxHeartbeats 400000 in
noncomputable def avg : Lp ℝ 2 (mI a b) →L[ℝ] ℝ := (b - a)⁻¹ • innerSL ℝ (tL (mI a b) 1)

include hab in
set_option maxHeartbeats 400000 in
lemma avg_cst (t : ℝ) : avg (tL (mI a b) (cst t)) = t := by
  have h1 : tL (mI a b) (cst t) = t • tL (mI a b) 1 := by rw [← map_smul]; rfl
  simp only [avg, ContinuousLinearMap.smul_apply, innerSL_apply_apply]
  rw [h1, inner_smul_right, one_sq, max_eq_left (by linarith)]
  have : b - a ≠ 0 := by linarith
  simp; field_simp

/- first and second parts of the reconstruction -/
set_option maxHeartbeats 400000 in
noncomputable def EE1 : Lp ℝ 2 (mI a b) →L[ℝ] C(↥(Icc a b), ℝ) := cst.comp avg
set_option maxHeartbeats 400000 in
noncomputable def EE2 : Lp ℝ 2 (mI a b) →L[ℝ] C(↥(Icc a b), ℝ) :=
  PH hab - cst.comp (avg.comp ((tL (mI a b)).comp (PH hab)))

/- x-derivative relation -/
set_option maxHeartbeats 400000 in
def HX (r v : C(↥(Icc a b), ℝ)) : Prop := r = cst (r ⟨a, le_rfl, hab.le⟩) + PH hab (tL (mI a b) v)

set_option maxHeartbeats 400000 in
lemma HX_iff (r v : C(↥(Icc a b), ℝ)) : HX hab r v ↔ ∀ x : ↥(Icc a b), HasDerivWithinAt (ex hab r) (v x) (Icc a b) x := by
  constructor
  · intro h x
    have h1 : ∀ y ∈ Icc a b, ex hab r y = r ⟨a, le_rfl, hab.le⟩ + ∫ ξ in a..y, ex hab v ξ := by
      intro y hy
      rw [ex_of hab r hy]
      conv_lhs => rw [h]
      rw [ContinuousMap.add_apply, cst_apply, PH_tL_apply]
    have h2 : HasDerivAt (fun y => ∫ ξ in a..y, ex hab v ξ) (ex hab v x) x :=
      intervalIntegral.integral_hasDerivAt_right ((ex_cont hab v).intervalIntegrable _ _)
        ((ex_cont hab v).stronglyMeasurableAtFilter _ _) (ex_cont hab v).continuousAt
    rw [ex_mem] at h2
    exact ((h2.const_add _).hasDerivWithinAt).congr h1 (h1 x x.2)
  · intro h
    unfold HX
    ext x
    rw [ContinuousMap.add_apply, cst_apply, PH_tL_apply]
    have h1 : ∫ ξ in a..(x:ℝ), ex hab v ξ = ex hab r x - ex hab r a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.2.1 (ex_cont hab r).continuousOn
      · intro y hy
        have hy' : y ∈ Icc a b := ⟨hy.1.le, hy.2.le.trans x.2.2⟩
        have := (h ⟨y, hy'⟩).hasDerivAt (Icc_mem_nhds hy.1 (hy.2.trans_le x.2.2))
        rwa [← ex_of hab v hy'] at this
      · exact (ex_cont hab v).intervalIntegrable _ _
    rw [h1, ex_mem, ex_of hab r (⟨le_rfl, hab.le⟩ : a ∈ Icc a b)]; ring

set_option maxHeartbeats 400000 in
lemma EE_exact {r v : C(↥(Icc a b), ℝ)} (h : HX hab r v) : EE1 (tL (mI a b) r) + EE2 hab (tL (mI a b) v) = r := by
  have h1 : r - PH hab (tL (mI a b) v) = cst (r ⟨a, le_rfl, hab.le⟩) := by
    conv_lhs => rw [h]
    simp
  have h2 := congrArg (fun c => avg (tL (mI a b) c)) h1
  beta_reduce at h2
  rw [avg_cst hab, map_sub, map_sub] at h2
  simp only [EE1, EE2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply]
  conv_rhs => rw [h, ← h2]
  rw [map_sub]; abel

set_option maxHeartbeats 400000 in
lemma EE_HX (f : Lp ℝ 2 (mI a b)) (v : C(↥(Icc a b), ℝ)) : HX hab (EE1 f + EE2 hab (tL (mI a b) v)) v := by
  have h1 : EE1 f + EE2 hab (tL (mI a b) v) = cst (avg f - avg (tL (mI a b) (PH hab (tL (mI a b) v)))) + PH hab (tL (mI a b) v) := by
    simp only [EE1, EE2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, map_sub]; abel
  unfold HX
  rw [h1, ContinuousMap.add_apply, cst_apply, PH_tL_apply]
  simp

set_option maxHeartbeats 400000 in
lemma PH_ibp (h : Lp ℝ 2 (mI a b)) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hla : l a = 0) (hlb : l b = 0) :
    inner ℝ (tL (mI a b) (PH hab h)) (tL (mI a b) (cm (Icc a b) (deriv l))) = - inner ℝ h (tL (mI a b) (cm (Icc a b) l)) := by
  have hcl : IsClosed {h : Lp ℝ 2 (mI a b) | inner ℝ (tL (mI a b) (PH hab h)) (tL (mI a b) (cm (Icc a b) (deriv l))) =
    - inner ℝ h (tL (mI a b) (cm (Icc a b) l))} := isClosed_eq (by fun_prop) (by fun_prop)
  refine tL_dense.induction ?_ hcl h
  rintro _ ⟨c, rfl⟩
  rw [inner_tL, inner_tL]
  have hl' : Continuous (deriv l) := hl.continuous_deriv (by simp)
  have hX : HX hab (PH hab (tL (mI a b) c)) c := by
    unfold HX; rw [PH_tL_apply]; simp
  rw [HX_iff] at hX
  set r := PH hab (tL (mI a b) c)
  have e1 : ∫ x, r x * cm (Icc a b) (deriv l) x ∂(mI a b) = ∫ x in a..b, ex hab r x * deriv l x := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc, ← int_mI]
    congr 1; ext x; rw [ex_mem, cm_apply hl'.continuousOn]
  have e2 : ∫ x, c x * cm (Icc a b) l x ∂(mI a b) = ∫ x in a..b, ex hab c x * l x := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc, ← int_mI]
    congr 1; ext x; rw [ex_mem, cm_apply hl.continuous.continuousOn]
  rw [e1, e2]
  have h3 : ∫ x in a..b, (ex hab c x * l x + ex hab r x * deriv l x) = ex hab r b * l b - ex hab r a * l a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (f := fun x => ex hab r x * l x)
      ((ex_cont hab r).mul hl.continuous).continuousOn
    · intro y hy
      have h4 := (hX ⟨y, hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
      rw [← ex_of hab c (⟨hy.1.le, hy.2.le⟩ : y ∈ Icc a b)] at h4
      exact h4.mul ((hl.differentiable (by simp) y).hasDerivAt)
    · exact (((ex_cont hab c).mul hl.continuous).add ((ex_cont hab r).mul hl')).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun x => ex hab c x * l x) volume a b := ((ex_cont hab c).mul hl.continuous).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => ex hab r x * deriv l x) volume a b := ((ex_cont hab r).mul hl').intervalIntegrable _ _
  rw [hla, hlb, intervalIntegral.integral_add i1 i2] at h3
  linarith

/- test functions on the open interval -/
structure T1 (a b : ℝ) (l : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ l
  comp : HasCompactSupport l
  sub : tsupport l ⊆ Ioo a b

set_option maxHeartbeats 400000 in
lemma T1.out {l : ℝ → ℝ} (h : T1 a b l) {x : ℝ} (hx : x ∉ Ioo a b) : l x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h1 => hx (h.sub h1))

include hab in
set_option maxHeartbeats 400000 in
lemma T1_prim {w : ℝ → ℝ} (h : T1 a b w) (h0 : ∫ x in a..b, w x = 0) : ∃ l, T1 a b l ∧ deriv l = w := by
  have hw := h.smooth.continuous
  obtain ⟨a', b', ha', hb', hsub⟩ : ∃ a' b', a < a' ∧ b' < b ∧ tsupport w ⊆ Icc a' b' := by
    rcases (tsupport w).eq_empty_or_nonempty with he | hne
    · exact ⟨(a+b)/2, (a+b)/2, by linarith, by linarith, by rw [he]; exact empty_subset _⟩
    · obtain ⟨x0, h1, h2⟩ := h.comp.isCompact.exists_isLeast hne
      obtain ⟨x1, h3, h4⟩ := h.comp.isCompact.exists_isGreatest hne
      exact ⟨x0, x1, (h.sub h1).1, (h.sub h3).2, fun x hx => ⟨h2 hx, h4 hx⟩⟩
  have hz : ∀ x, x ∉ Icc a' b' → w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (fun h1 => hx (hsub h1))
  let l : ℝ → ℝ := fun x => ∫ ξ in a..x, w ξ
  have hd : ∀ x, HasDerivAt l (w x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _) (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have hdl : deriv l = w := by ext x; exact (hd x).deriv
  have hl0 : ∀ x, x ∉ Icc a' b' → l x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · apply intervalIntegral.integral_zero_ae
      refine ae_of_all _ (fun y hy => hz y (fun h5 => ?_))
      rcases le_total a x with h6 | h6
      · rw [uIoc_of_le h6] at hy; linarith [hy.2, h5.1]
      · rw [uIoc_of_ge h6] at hy; linarith [hy.2, h5.1]
    · have h7 : l x = - ∫ ξ in x..b, w ξ := by
        have := intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable a x) (hw.intervalIntegrable x b) (μ := volume)
        rw [h0] at this; simp only [l]; linarith
      rw [h7, neg_eq_zero]
      apply intervalIntegral.integral_zero_ae
      refine ae_of_all _ (fun y hy => hz y (fun h5 => ?_))
      rcases le_total x b with h6 | h6
      · rw [uIoc_of_le h6] at hy; linarith [hy.1, h5.2]
      · rw [uIoc_of_ge h6] at hy; linarith [hy.1, h5.2]
  have hts : tsupport l ⊆ Icc a' b' := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h8
    exact hx (hl0 x h8)
  refine ⟨l, ⟨?_, HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport l).trans hts),
    hts.trans (fun x hx => ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩)⟩, hdl⟩
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun x => (hd x).differentiableAt, by rw [hdl]; exact h.smooth⟩

set_option maxHeartbeats 400000 in
lemma T1_cm {l : ℝ → ℝ} (h : T1 a b l) (x : ↥(Icc a b)) : cm (Icc a b) l x = l x := cm_apply h.smooth.continuous.continuousOn x

include hab in
set_option maxHeartbeats 400000 in
lemma duBois0 {f : Lp ℝ 2 (mI a b)} (h : ∀ l, T1 a b l → inner ℝ f (tL (mI a b) (cm (Icc a b) (deriv l))) = 0) :
    ∃ t : ℝ, f = tL (mI a b) (cst t) := by
  -- normalized bump
  obtain ⟨κ, hκ, hκ1⟩ : ∃ κ, T1 a b κ ∧ ∫ x in a..b, κ x = 1 := by
    let β : ContDiffBump ((a+b)/2) := ⟨(b-a)/8, (b-a)/4, by linarith, by linarith⟩
    have hsub : Metric.closedBall ((a+b)/2) ((b-a)/4) ⊆ Ioo a b := by
      intro x hx
      rw [Real.closedBall_eq_Icc] at hx
      constructor <;> linarith [hx.1, hx.2]
    have hT : T1 a b (β.normed volume) := ⟨β.contDiff_normed, β.hasCompactSupport_normed, by rw [β.tsupport_normed_eq]; exact hsub⟩
    refine ⟨β.normed volume, hT, ?_⟩
    rw [← β.integral_normed (μ := volume), intervalIntegral.integral_of_le hab.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; exact hT.out (fun h1 => hx (Ioo_subset_Ioc_self h1))
  let F : ℝ → ℝ := fun x => if h : x ∈ Icc a b then f ⟨x, h⟩ else 0
  have hF : ∀ x : ↥(Icc a b), F x = f x := fun x => by
    simp only [F]; rw [dif_pos x.2]
  set t := inner ℝ f (tL (mI a b) (cm (Icc a b) κ)) with ht
  have key : ∀ w, T1 a b w → ∫ x in Icc a b, w x * (F x - t) = 0 := by
    intro w hw
    set m := ∫ x in a..b, w x with hm
    have hT : T1 a b (fun x => w x - m * κ x) := by
      refine ⟨hw.smooth.sub (contDiff_const.mul hκ.smooth), hw.comp.sub hκ.comp.mul_left, ?_⟩
      refine (tsupport_sub _ _).trans (union_subset hw.sub ((tsupport_mul_subset_right).trans hκ.sub))
    obtain ⟨l, hl, hl2⟩ := T1_prim hab hT (by
      rw [intervalIntegral.integral_sub (hw.smooth.continuous.intervalIntegrable _ _)
        ((hκ.smooth.continuous.const_mul m).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hκ1]; simp [hm])
    have h1 := h l hl
    rw [hl2] at h1
    have h2 : cm (Icc a b) (fun x => w x - m * κ x) = cm (Icc a b) w - m • cm (Icc a b) κ := by
      ext x
      rw [T1_cm hT, ContinuousMap.sub_apply, ContinuousMap.smul_apply, T1_cm hw, T1_cm hκ]; rfl
    rw [h2, map_sub, map_smul, inner_sub_right, inner_smul_right, ← ht, inner_tL_right] at h1
    have e0 : ∀ x : ↥(Icc a b), f x * cm (Icc a b) w x = F x * w x := fun x => by rw [hF, T1_cm hw]
    simp_rw [e0] at h1
    rw [int_mI (fun x => F x * w x)] at h1
    have i1 : IntegrableOn (fun x => F x * w x) (Icc a b) := by
      rw [integrableOn_iff_comap_subtypeVal measurableSet_Icc]
      have h3 : Integrable (fun x : ↥(Icc a b) => f x * cm (Icc a b) w x) (mI a b) :=
        (Lp.memLp f).integrable_mul (Lp.memLp (tL (mI a b) (cm (Icc a b) w)) |>.ae_eq (tL_coe _))
      exact h3.congr (ae_of_all _ (fun x => e0 x))
    have i2 : IntegrableOn w (Icc a b) := hw.smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc
    have e1 : ∀ x, w x * (F x - t) = F x * w x - t * w x := fun x => by ring
    simp_rw [e1]
    rw [integral_sub i1 (i2.const_mul t), integral_const_mul, integral_Icc_eq_integral_Ioc (f := w), ← intervalIntegral.integral_of_le hab.le,
      ← hm]
    linarith
  have hFi : IntegrableOn F (Icc a b) := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Icc]
    have h3 : Integrable (f : ↥(Icc a b) → ℝ) (mI a b) := (Lp.memLp f).integrable (by norm_num)
    exact h3.congr (ae_of_all _ (fun x => (hF x).symm))
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ℝ)) (f := fun x => F x - t) (U := Ioo a b)
    (((hFi.sub (integrableOn_const isCompact_Icc.measure_lt_top.ne)).mono_set Ioo_subset_Icc_self).locallyIntegrableOn)
    (by
      intro w h1 h2 h3
      have hw : T1 a b w := ⟨h1, h2, h3⟩
      rw [← key w hw, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · rfl
      · intro x hx; rw [hw.out (fun h1 => hx (Ioo_subset_Icc_self h1))]; simp)
  refine ⟨t, ?_⟩
  apply Lp.ext
  have h5 : ∀ᵐ x ∂(volume.restrict (Icc a b)), F x = t := by
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with x hx hx2
    linarith [hx hx2]
  rw [← map_comap_subtype_coe measurableSet_Icc] at h5
  have h6 := ae_of_ae_map measurable_subtype_coe.aemeasurable h5
  filter_upwards [h6, tL_coe (m := mI a b) (cst t)] with x hx1 hx2
  rw [hx2, cst_apply, ← hF]; exact hx1

set_option maxHeartbeats 400000 in
lemma duBois {f h : Lp ℝ 2 (mI a b)} (hw : ∀ l, T1 a b l → inner ℝ f (tL (mI a b) (cm (Icc a b) (deriv l))) =
    - inner ℝ h (tL (mI a b) (cm (Icc a b) l))) : tL (mI a b) (EE1 f + EE2 hab h) = f := by
  obtain ⟨t, ht⟩ := duBois0 hab (f := f - tL (mI a b) (PH hab h)) (by
    intro l hl
    rw [inner_sub_left, hw l hl, PH_ibp hab h hl.smooth (hl.out (by simp)) (hl.out (by simp))]; ring)
  have h1 := congrArg avg ht
  rw [avg_cst hab, map_sub] at h1
  simp only [EE1, EE2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, map_add, map_sub]
  rw [← h1, map_sub, map_sub] at ht
  rw [sub_eq_iff_eq_add] at ht
  conv_rhs => rw [ht]
  abel

end OneD
end DN
end

-- part 14
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section WLs
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {k : ℕ}

set_option maxHeartbeats 400000 in
lemma pair_int {O : Set (Fin k → ℝ)} (hO : IsOpen O) {G Φ : (Fin k → ℝ) → H} (hG : ContDiffOn ℝ ∞ G O) (h : TC O Φ) :
    Integrable (fun s => (inner ℝ (G s) (Φ s) : ℝ)) :=
  (pair_smooth hO hG h).1.continuous.integrable_of_hasCompactSupport (pair_smooth hO hG h).2

set_option maxHeartbeats 400000 in
lemma TC.out {O : Set (Fin k → ℝ)} {Φ : (Fin k → ℝ) → H} (h : TC O Φ) {s : Fin k → ℝ} (hs : s ∉ O) : Φ s = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hs' => hs (h.sub hs'))

/- general criterion: smooth on O and vanishing where a test curve vanishes locally -/
set_option maxHeartbeats 400000 in
lemma TC.of {O : Set (Fin k → ℝ)} (hO : IsOpen O) {Φ : (Fin k → ℝ) → H} (h : TC O Φ) {Ψ : (Fin k → ℝ) → H'}
    (hΨ : ContDiffOn ℝ ∞ Ψ O) (h0 : ∀ s, Φ s = 0 → Ψ s = 0) : TC O Ψ := by
  have hs : Function.support Ψ ⊆ Function.support Φ := fun s hs h1 => hs (h0 s h1)
  refine ⟨?_, h.comp.mono hs, (closure_mono hs).trans h.sub⟩
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s ∈ O
  · exact (hΨ s hs).contDiffAt (hO.mem_nhds hs)
  · have h1 : s ∉ tsupport Φ := fun hs' => hs (h.sub hs')
    have h2 : Ψ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h1] with x hx
      exact h0 x hx
    exact contDiffAt_const.congr_of_eventuallyEq h2

set_option maxHeartbeats 400000 in
lemma TC.smul' {O : Set (Fin k → ℝ)} (hO : IsOpen O) {φ : (Fin k → ℝ) → ℝ} (h : TC O φ) {G : (Fin k → ℝ) → H}
    (hG : ContDiffOn ℝ ∞ G O) : TC O (fun s => φ s • G s) :=
  h.of hO (h.smooth.contDiffOn.smul hG) (fun s hs => by rw [hs, zero_smul])

set_option maxHeartbeats 400000 in
lemma TC.app {O : Set (Fin k → ℝ)} (hO : IsOpen O) {Φ : (Fin k → ℝ) → H} (h : TC O Φ) {T : (Fin k → ℝ) → H →L[ℝ] H'}
    (hT : ContDiffOn ℝ ∞ T O) : TC O (fun s => T s (Φ s)) :=
  h.of hO (hT.clm_apply h.smooth.contDiffOn) (fun s hs => by rw [hs, map_zero])

set_option maxHeartbeats 400000 in
lemma exists_bump {O : Set (Fin k → ℝ)} (hO : IsOpen O) {s : Fin k → ℝ} (hs : s ∈ O) :
    ∃ φ : (Fin k → ℝ) → ℝ, TC O φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ φ s = 1 := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hO.mem_nhds hs)
  exact ⟨f, ⟨h3, h2, h1⟩, fun x => (h4 (mem_range_self x)).1, fun x => (h4 (mem_range_self x)).2, h5⟩

set_option maxHeartbeats 400000 in
lemma weak_unique {O : Set (Fin k → ℝ)} (hO : IsOpen O) {G G' : (Fin k → ℝ) → H} (hG : ContDiffOn ℝ ∞ G O)
    (hG' : ContDiffOn ℝ ∞ G' O)
    (h : ∀ Φ, TC O Φ → ∫ s, (inner ℝ (G s) (Φ s) : ℝ) = ∫ s, (inner ℝ (G' s) (Φ s) : ℝ)) : EqOn G G' O := by
  intro s hs
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_bump hO hs
  have hd : ContDiffOn ℝ ∞ (fun s => G s - G' s) O := hG.sub hG'
  have hΦ := TC.smul' hO h1 hd
  have h5 := h _ hΦ
  rw [← sub_eq_zero, ← integral_sub (pair_int hO hG hΦ) (pair_int hO hG' hΦ)] at h5
  have h6 : ∀ x, (inner ℝ (G x) (φ x • (G x - G' x)) : ℝ) - inner ℝ (G' x) (φ x • (G x - G' x)) =
      inner ℝ (G x - G' x) (φ x • (G x - G' x)) := fun x => by rw [inner_sub_left]
  simp_rw [h6] at h5
  have hc := (pair_smooth hO hd hΦ).1.continuous
  have h7 : (0 : (Fin k → ℝ) → ℝ) ≤ fun x => (inner ℝ (G x - G' x) (φ x • (G x - G' x)) : ℝ) := by
    intro x
    simp only [Pi.zero_apply]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_nonneg (h2 x) (sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg h7 (pair_int hO hd hΦ)] at h5
  have h8 := (Continuous.ae_eq_iff_eq _ hc continuous_zero).mp h5
  have h9 := congrFun h8 s
  simp only [Pi.zero_apply] at h9
  rw [h4, one_smul, inner_self_eq_zero, sub_eq_zero] at h9
  exact h9

/- weak convergence of curves with smooth limit -/
structure WL (O : Set (Fin k → ℝ)) (Gn : ℕ → (Fin k → ℝ) → H) (G : (Fin k → ℝ) → H) : Prop where
  sn : ∀ n, ContDiffOn ℝ ∞ (Gn n) O
  s : ContDiffOn ℝ ∞ G O
  lim : ∀ Φ, TC O Φ → Tendsto (fun n => ∫ s, (inner ℝ (Gn n s) (Φ s) : ℝ)) atTop
    (𝓝 (∫ s, (inner ℝ (G s) (Φ s) : ℝ)))

variable {O : Set (Fin k → ℝ)} {Gn Gn' : ℕ → (Fin k → ℝ) → H} {G G' : (Fin k → ℝ) → H}

set_option maxHeartbeats 400000 in
lemma WL.unique (hO : IsOpen O) (h : WL O Gn G) (h' : WL O Gn G') : EqOn G G' O :=
  weak_unique hO h.s h'.s (fun Φ hΦ => tendsto_nhds_unique (h.lim Φ hΦ) (h'.lim Φ hΦ))

set_option maxHeartbeats 400000 in
lemma pair_congr {Φ : (Fin k → ℝ) → H} (h : EqOn G G' O) (hΦ : TC O Φ) :
    ∫ s, (inner ℝ (G s) (Φ s) : ℝ) = ∫ s, (inner ℝ (G' s) (Φ s) : ℝ) := by
  congr 1; ext s
  by_cases hs : s ∈ O
  · rw [h hs]
  · rw [hΦ.out hs]; simp

set_option maxHeartbeats 400000 in
lemma WL.congr (h : WL O Gn G) (h1 : ∀ n, EqOn (Gn' n) (Gn n) O) (h2 : EqOn G' G O) : WL O Gn' G' := by
  refine ⟨fun n => (h.sn n).congr (h1 n), h.s.congr h2, fun Φ hΦ => ?_⟩
  rw [pair_congr h2 hΦ]
  simp_rw [fun n => pair_congr (h1 n) hΦ]
  exact h.lim Φ hΦ

set_option maxHeartbeats 400000 in
lemma WL.const (hG : ContDiffOn ℝ ∞ G O) : WL O (fun _ => G) G := ⟨fun _ => hG, hG, fun Φ _ => tendsto_const_nhds⟩

set_option maxHeartbeats 400000 in
lemma WL.app (hO : IsOpen O) (h : WL O Gn G) {T : (Fin k → ℝ) → H →L[ℝ] H'} {T' : (Fin k → ℝ) → H' →L[ℝ] H}
    (hT : ContDiffOn ℝ ∞ T O) (hT' : ContDiffOn ℝ ∞ T' O)
    (ha : ∀ s ∈ O, ∀ u w, (inner ℝ (T s u) w : ℝ) = inner ℝ u (T' s w)) :
    WL O (fun n s => T s (Gn n s)) (fun s => T s (G s)) := by
  refine ⟨fun n => hT.clm_apply (h.sn n), hT.clm_apply h.s, fun Φ hΦ => ?_⟩
  have key : ∀ F : (Fin k → ℝ) → H, ∫ s, (inner ℝ (T s (F s)) (Φ s) : ℝ) = ∫ s, (inner ℝ (F s) (T' s (Φ s)) : ℝ) := by
    intro F
    congr 1; ext s
    by_cases hs : s ∈ O
    · exact ha s hs _ _
    · rw [hΦ.out hs]; simp
  rw [key]; simp_rw [key]
  exact h.lim _ (hΦ.app hO hT')

set_option maxHeartbeats 400000 in
lemma WL.clm (hO : IsOpen O) (h : WL O Gn G) (T : H →L[ℝ] H') :
    WL O (fun n s => T (Gn n s)) (fun s => T (G s)) :=
  h.app hO (T := fun _ => T) (T' := fun _ => ContinuousLinearMap.adjoint T) contDiffOn_const contDiffOn_const
    (fun s _ u w => (ContinuousLinearMap.adjoint_inner_right T u w).symm)

set_option maxHeartbeats 400000 in
lemma WL.add (hO : IsOpen O) (h : WL O Gn G) (h' : WL O Gn' G') :
    WL O (fun n s => Gn n s + Gn' n s) (fun s => G s + G' s) := by
  refine ⟨fun n => (h.sn n).add (h'.sn n), h.s.add h'.s, fun Φ hΦ => ?_⟩
  simp_rw [inner_add_left]
  rw [integral_add (pair_int hO h.s hΦ) (pair_int hO h'.s hΦ)]
  simp_rw [fun n => integral_add (pair_int hO (h.sn n) hΦ) (pair_int hO (h'.sn n) hΦ)]
  exact (h.lim Φ hΦ).add (h'.lim Φ hΦ)

set_option maxHeartbeats 400000 in
lemma WL.sum (hO : IsOpen O) {ι : Type} (S : Finset ι) {Gn : ι → ℕ → (Fin k → ℝ) → H} {G : ι → (Fin k → ℝ) → H}
    (h : ∀ i ∈ S, WL O (Gn i) (G i)) : WL O (fun n s => ∑ i ∈ S, Gn i n s) (fun s => ∑ i ∈ S, G i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using WL.const (O := O) (G := fun _ => (0:H)) contDiffOn_const
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (by simp)).add hO (ih (fun i hi => h i (by simp [hi])))

set_option maxHeartbeats 400000 in
lemma WL.der (hO : IsOpen O) (h : WL O Gn G) (v : Fin k → ℝ) :
    WL O (fun n s => fderiv ℝ (Gn n) s v) (fun s => fderiv ℝ G s v) := by
  have hs : ∀ F : (Fin k → ℝ) → H, ContDiffOn ℝ ∞ F O → ContDiffOn ℝ ∞ (fun s => fderiv ℝ F s v) O := fun F hF =>
    (hF.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
  refine ⟨fun n => hs _ (h.sn n), hs _ h.s, fun Φ hΦ => ?_⟩
  rw [ibp hO h.s hΦ]
  simp_rw [fun n => ibp hO (h.sn n) hΦ]
  exact (h.lim _ (hΦ.der v)).neg

set_option maxHeartbeats 400000 in
lemma WL.strong (hO : IsOpen O) (h : WL O Gn G) {φ : (Fin k → ℝ) → ℝ} (hφ : TC O φ) (h0 : ∀ x, 0 ≤ φ x)
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∫ s, φ s * ‖Gn n s - Gn m s‖ ^ 2 ≤ ε) :
    Tendsto (fun n => ∫ s, φ s * ‖Gn n s - G s‖ ^ 2) atTop (𝓝 0) := by
  have hpos : ∀ n, 0 ≤ ∫ s, φ s * ‖Gn n s - G s‖ ^ 2 := fun n =>
    integral_nonneg (fun s => mul_nonneg (h0 s) (sq_nonneg _))
  have sq_int : ∀ F : (Fin k → ℝ) → H, ContDiffOn ℝ ∞ F O → Integrable (fun s => φ s * ‖F s‖ ^ 2) := by
    intro F hF
    refine (pair_int hO hF (TC.smul' hO hφ hF)).congr (ae_of_all _ fun s => ?_)
    simp only [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε/2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos n)]
  have hen : ∀ n, ContDiffOn ℝ ∞ (fun s => Gn n s - G s) O := fun n => (h.sn n).sub h.s
  have hΦ : TC O (fun s => φ s • (Gn n s - G s)) := TC.smul' hO hφ (hen n)
  have l1 : Tendsto (fun m => ∫ s, (inner ℝ (Gn m s - G s) (φ s • (Gn n s - G s)) : ℝ)) atTop (𝓝 0) := by
    have := (h.lim _ hΦ).sub_const (∫ s, (inner ℝ (G s) (φ s • (Gn n s - G s)) : ℝ))
    rw [sub_self] at this
    refine this.congr (fun m => ?_)
    rw [← integral_sub (pair_int hO (h.sn m) hΦ) (pair_int hO h.s hΦ)]
    congr 1; ext s; rw [inner_sub_left]
  have l2 : ∀ m ≥ N, ∫ s, φ s * ‖Gn n s - G s‖ ^ 2 ≤
      2 * (∫ s, (inner ℝ (Gn m s - G s) (φ s • (Gn n s - G s)) : ℝ)) + ε / 2 := by
    intro m hm
    have i1 := pair_int hO (hen m) hΦ
    have i2 := sq_int (fun s => Gn n s - Gn m s) ((h.sn n).sub (h.sn m))
    calc _ ≤ ∫ s, (2 * (inner ℝ (Gn m s - G s) (φ s • (Gn n s - G s)) : ℝ) + φ s * ‖Gn n s - Gn m s‖ ^ 2) := by
          apply integral_mono (sq_int _ (hen n)) ((i1.const_mul 2).add i2)
          intro s
          simp only [Pi.add_apply]
          rw [inner_smul_right]
          have e1 : Gn n s - Gn m s = (Gn n s - G s) - (Gn m s - G s) := by abel
          have e2 := norm_sub_sq_real (Gn n s - G s) (Gn m s - G s)
          rw [e1, e2, real_inner_comm]
          have := mul_nonneg (h0 s) (sq_nonneg ‖Gn m s - G s‖)
          nlinarith [this]
      _ = 2 * (∫ s, (inner ℝ (Gn m s - G s) (φ s • (Gn n s - G s)) : ℝ)) + ∫ s, φ s * ‖Gn n s - Gn m s‖ ^ 2 := by
          rw [integral_add (i1.const_mul 2) i2, integral_const_mul]
      _ ≤ _ := by gcongr; exact hN n hn m hm
  have l3 : ∫ s, φ s * ‖Gn n s - G s‖ ^ 2 ≤ 2 * 0 + ε / 2 :=
    ge_of_tendsto ((l1.const_mul 2).add_const (ε/2)) (eventually_atTop.mpr ⟨N, l2⟩)
  linarith

end WLs
end DN
end

-- part 15
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section BBs
variable {k : ℕ} {a b : ℝ} (hab : a < b) {O : Set (Fin k → ℝ)}

set_option maxHeartbeats 400000 in
lemma HX.add {r r' v v' : C(↥(Icc a b), ℝ)} (h : HX hab r v) (h' : HX hab r' v') : HX hab (r + r') (v + v') := by
  rw [HX_iff] at *
  intro x
  exact (h x).add (h' x)

set_option maxHeartbeats 400000 in
lemma HX.mul {r r' v v' : C(↥(Icc a b), ℝ)} (h : HX hab r v) (h' : HX hab r' v') :
    HX hab (r * r') (v * r' + r * v') := by
  rw [HX_iff] at *
  intro x
  have := (h x).mul (h' x)
  rw [ex_mem, ex_mem] at this
  exact this

/- smooth in y, n times differentiable in x -/
set_option maxHeartbeats 400000 in
def BB (O : Set (Fin k → ℝ)) : ℕ → ((Fin k → ℝ) → C(↥(Icc a b), ℝ)) → Prop
  | 0, r => ContDiffOn ℝ ∞ r O
  | n+1, r => ContDiffOn ℝ ∞ r O ∧ ∃ r', BB O n r' ∧ ∀ s ∈ O, HX hab (r s) (r' s)

variable {hab}

set_option maxHeartbeats 400000 in
lemma BB.smooth {n : ℕ} {r : (Fin k → ℝ) → C(↥(Icc a b), ℝ)} (h : BB hab O n r) : ContDiffOn ℝ ∞ r O := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

set_option maxHeartbeats 400000 in
lemma BB.down {n : ℕ} : ∀ {r : (Fin k → ℝ) → C(↥(Icc a b), ℝ)}, BB hab O (n+1) r → BB hab O n r := by
  induction n with
  | zero => intro r h; exact h.1
  | succ n ih =>
    intro r h
    obtain ⟨h1, r', h2, h3⟩ := h
    exact ⟨h1, r', ih h2, h3⟩

set_option maxHeartbeats 400000 in
lemma BB.congr {n : ℕ} {r r1 : (Fin k → ℝ) → C(↥(Icc a b), ℝ)} (h : BB hab O n r) (he : EqOn r1 r O) : BB hab O n r1 := by
  cases n with
  | zero => exact ContDiffOn.congr h he
  | succ n =>
    obtain ⟨h1, r', h2, h3⟩ := h
    exact ⟨h1.congr he, r', h2, fun s hs => by rw [he hs]; exact h3 s hs⟩

set_option maxHeartbeats 400000 in
lemma BB.add {n : ℕ} : ∀ {r r1 : (Fin k → ℝ) → C(↥(Icc a b), ℝ)}, BB hab O n r → BB hab O n r1 →
    BB hab O n (fun s => r s + r1 s) := by
  induction n with
  | zero => intro r r1 h h'; exact ContDiffOn.add h h'
  | succ n ih =>
    intro r r1 h h'
    obtain ⟨h1, r', h2, h3⟩ := h
    obtain ⟨h1', r1', h2', h3'⟩ := h'
    exact ⟨h1.add h1', _, ih h2 h2', fun s hs => HX.add hab (h3 s hs) (h3' s hs)⟩

set_option maxHeartbeats 400000 in
lemma BB.mul {n : ℕ} : ∀ {r r1 : (Fin k → ℝ) → C(↥(Icc a b), ℝ)}, BB hab O n r → BB hab O n r1 →
    BB hab O n (fun s => r s * r1 s) := by
  induction n with
  | zero => intro r r1 h h'; exact ContDiffOn.mul h h'
  | succ n ih =>
    intro r r1 h h'
    have hd := h.down
    have hd' := h'.down
    obtain ⟨h1, r', h2, h3⟩ := h
    obtain ⟨h1', r1', h2', h3'⟩ := h'
    exact ⟨h1.mul h1', _, (ih h2 hd').add (ih hd h2'), fun s hs => HX.mul hab (h3 s hs) (h3' s hs)⟩

set_option maxHeartbeats 400000 in
lemma BB.const (n : ℕ) (t : ℝ) : BB hab O n (fun _ => cst t) := by
  have h0 : ∀ n, BB hab O n (fun _ => cst 0) := by
    intro n
    induction n with
    | zero => exact contDiffOn_const
    | succ n ih =>
      refine ⟨contDiffOn_const, _, ih, fun s _ => ?_⟩
      unfold HX; simp
  cases n with
  | zero => exact contDiffOn_const
  | succ n =>
    refine ⟨contDiffOn_const, _, h0 n, fun s _ => ?_⟩
    unfold HX; rw [cst_apply]; simp

set_option maxHeartbeats 400000 in
lemma BB.neg {n : ℕ} {r : (Fin k → ℝ) → C(↥(Icc a b), ℝ)} (h : BB hab O n r) : BB hab O n (fun s => - r s) := by
  refine ((BB.const (hab := hab) (O := O) n (-1)).mul h).congr (fun s _ => ?_)
  ext x; simp [cst_apply]

set_option maxHeartbeats 400000 in
lemma BB.sum {n : ℕ} {ι : Type} (S : Finset ι) {r : ι → (Fin k → ℝ) → C(↥(Icc a b), ℝ)}
    (h : ∀ i ∈ S, BB hab O n (r i)) : BB hab O n (fun s => ∑ i ∈ S, r i s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine (BB.const (hab := hab) (O := O) n 0).congr (fun s _ => ?_)
    ext x; simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

set_option maxHeartbeats 400000 in
lemma fder_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hO : IsOpen O) {r : (Fin k → ℝ) → F}
    (h : ContDiffOn ℝ ∞ r O) (v : Fin k → ℝ) : ContDiffOn ℝ ∞ (fun s => fderiv ℝ r s v) O :=
  (h.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const

set_option maxHeartbeats 400000 in
lemma cdo_dat {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hO : IsOpen O) {r : (Fin k → ℝ) → F}
    (h : ContDiffOn ℝ ∞ r O) {s : Fin k → ℝ} (hs : s ∈ O) : DifferentiableAt ℝ r s :=
  (h.differentiableOn (by simp) s hs).differentiableAt (hO.mem_nhds hs)

set_option maxHeartbeats 400000 in
lemma HX_der (hO : IsOpen O) {r r' : (Fin k → ℝ) → C(↥(Icc a b), ℝ)} (h : ContDiffOn ℝ ∞ r O) (h' : ContDiffOn ℝ ∞ r' O)
    (hx : ∀ s ∈ O, HX hab (r s) (r' s)) {s : Fin k → ℝ} (hs : s ∈ O) (v : Fin k → ℝ) :
    HX hab (fderiv ℝ r s v) (fderiv ℝ r' s v) := by
  let ev : C(↥(Icc a b), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨a, le_rfl, hab.le⟩
  let T1 : C(↥(Icc a b), ℝ) →L[ℝ] C(↥(Icc a b), ℝ) := cst.comp ev
  let T2 : C(↥(Icc a b), ℝ) →L[ℝ] C(↥(Icc a b), ℝ) := (PH hab).comp (tL (mI a b))
  have d1 := (cdo_dat hO h hs).hasFDerivAt
  have d2 := (cdo_dat hO h' hs).hasFDerivAt
  have d3 : HasFDerivAt (fun s => T1 (r s) + T2 (r' s)) (T1.comp (fderiv ℝ r s) + T2.comp (fderiv ℝ r' s)) s :=
    (T1.hasFDerivAt.comp s d1).add (T2.hasFDerivAt.comp s d2)
  have d4 : HasFDerivAt r (T1.comp (fderiv ℝ r s) + T2.comp (fderiv ℝ r' s)) s := by
    apply d3.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hs] with t ht
    exact hx t ht
  have := congrArg (fun L => L v) (d1.unique d4)
  exact this

set_option maxHeartbeats 400000 in
lemma BB.der (hO : IsOpen O) {n : ℕ} (v : Fin k → ℝ) : ∀ {r : (Fin k → ℝ) → C(↥(Icc a b), ℝ)}, BB hab O n r →
    BB hab O n (fun s => fderiv ℝ r s v) := by
  induction n with
  | zero => intro r h; exact fder_smooth hO h v
  | succ n ih =>
    intro r h
    obtain ⟨h1, r', h2, h3⟩ := h
    exact ⟨fder_smooth hO h1 v, _, ih h2, fun s hs => HX_der hO h1 h2.smooth h3 hs v⟩

/- joint function -/
set_option maxHeartbeats 400000 in
noncomputable def Jt (hab : a < b) (c : Fin k → ℝ) (r : (Fin k → ℝ) → C(↥(Icc a b), ℝ)) (z : XX k) : ℝ := ex hab (r (z.2 - c)) z.1

/- domain of the joint function -/
set_option maxHeartbeats 400000 in
def Dm (a b : ℝ) (O : Set (Fin k → ℝ)) (c : Fin k → ℝ) : Set (XX k) := Icc a b ×ˢ ((fun y => y - c) ⁻¹' O)

set_option maxHeartbeats 400000 in
lemma Dm_uniq (hab : a < b) (hO : IsOpen O) (c : Fin k → ℝ) : UniqueDiffOn ℝ (Dm a b O c) :=
  (uniqueDiffOn_Icc hab).prod (hO.preimage (by fun_prop)).uniqueDiffOn

/- derivative of the joint function -/
set_option maxHeartbeats 400000 in
noncomputable def dJt (hab : a < b) (c : Fin k → ℝ) (r r' : (Fin k → ℝ) → C(↥(Icc a b), ℝ)) (z : XX k) : XX k →L[ℝ] ℝ :=
  Jt hab c r' z • co 0 + ∑ j : Fin k, Jt hab c (fun s => fderiv ℝ r s (Pi.single j 1)) z • co j.succ

set_option maxHeartbeats 400000 in
lemma ex_le (r : C(↥(Icc a b), ℝ)) (x : ℝ) : |ex hab r x| ≤ ‖r‖ := r.norm_coe_le_norm _

set_option maxHeartbeats 400000 in
lemma Jt_deriv (hO : IsOpen O) {c : Fin k → ℝ} {r r' : (Fin k → ℝ) → C(↥(Icc a b), ℝ)} (h : ContDiffOn ℝ ∞ r O)
    {z : XX k} (hz : z ∈ Dm a b O c) (hx : HX hab (r (z.2 - c)) (r' (z.2 - c))) :
    HasFDerivWithinAt (Jt hab c r) (dJt hab c r r' z) (Dm a b O c) z := by
  obtain ⟨hz1, hz2⟩ := hz
  change z.2 - c ∈ O at hz2
  set s := z.2 - c with hs
  have d1 := (cdo_dat hO h hz2).hasFDerivAt
  set D := fderiv ℝ r s with hD
  -- three parts
  have e1 : HasFDerivWithinAt (fun w : XX k => ex hab (r s) w.1) (ex hab (r' s) z.1 • co 0) (Dm a b O c) z := by
    have h1 := (HX_iff hab _ _).mp hx ⟨z.1, hz1⟩
    rw [← ex_of hab (r' s) hz1] at h1
    have h2 := h1.hasFDerivWithinAt.comp z (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := Dm a b O c) (p := z)) (fun w hw => hw.1)
    refine h2.congr_fderiv ?_
    ext w <;> simp [mul_comm]
  have e2 : HasFDerivWithinAt (fun w : XX k => ex hab (D (w.2 - z.2)) w.1) (∑ j : Fin k, ex hab (D (Pi.single j 1)) z.1 • co j.succ) (Dm a b O c) z := by
    have h1 : ∀ (y : Fin k → ℝ) (x : ℝ), ex hab (D y) x = ∑ j, y j * ex hab (D (Pi.single j 1)) x := by
      intro y x
      have h2 : D y = ∑ j, y j • D (Pi.single j 1) := by
        conv_lhs => rw [← Finset.univ_sum_single y]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← map_smul]; congr 1
        ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      rw [h2]; simp only [ex]; rw [ContinuousMap.sum_apply]; rfl
    rw [show (fun w : XX k => ex hab (D (w.2 - z.2)) w.1) = fun w : XX k => ∑ j, (w.2 - z.2) j * ex hab (D (Pi.single j 1)) w.1 from funext fun w => h1 _ _]
    apply HasFDerivWithinAt.fun_sum
    intro j _
    rw [hasFDerivWithinAt_iff_isLittleO]
    have h3 : Tendsto (fun w : XX k => ex hab (D (Pi.single j 1)) w.1 - ex hab (D (Pi.single j 1)) z.1) (𝓝[Dm a b O c] z) (𝓝 0) := by
      have h4 : Continuous (fun w : XX k => ex hab (D (Pi.single j 1)) w.1 - ex hab (D (Pi.single j 1)) z.1) :=
        ((ex_cont hab _).comp continuous_fst).sub continuous_const
      have := (h4.tendsto z).mono_left (nhdsWithin_le_nhds (s := Dm a b O c))
      simpa using this
    have h5 : (fun w : XX k => co j.succ (w - z)) =O[𝓝[Dm a b O c] z] fun w => w - z :=
      (co j.succ : XX k →L[ℝ] ℝ).isBigO_sub _ _
    have h6 := h5.norm_right.mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).mpr h3)
    refine (h6.congr (fun w => ?_) (fun w => ?_)).of_norm_right
    · simp only [co_succ, Prod.snd_sub, Pi.sub_apply, sub_self, zero_mul, sub_zero, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    · rw [mul_one]
  have e3 : HasFDerivWithinAt (fun w : XX k => ex hab (r (w.2 - c) - r s - D (w.2 - z.2)) w.1) (0 : XX k →L[ℝ] ℝ) (Dm a b O c) z := by
    rw [hasFDerivWithinAt_iff_isLittleO]
    have h1 := d1.isLittleO
    have h2 : Tendsto (fun w : XX k => w.2 - c) (𝓝[Dm a b O c] z) (𝓝 s) := by
      have h4 : Continuous (fun w : XX k => w.2 - c) := by fun_prop
      exact (h4.tendsto z).mono_left nhdsWithin_le_nhds
    have h3 := h1.comp_tendsto h2
    have h4 : (fun w : XX k => w.2 - z.2) =O[𝓝[Dm a b O c] z] fun w => w - z :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun w => by rw [one_mul]; exact norm_snd_le (w - z))
    have e0 : ∀ w : XX k, w.2 - c - s = w.2 - z.2 := fun w => by rw [hs]; abel
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (h3.trans_isBigO (h4.congr_left fun w => (e0 w).symm))
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)
    have h5 : ex hab (r (z.2 - c) - r s - D (z.2 - z.2)) z.1 = 0 := by simp [ex, hs]
    rw [h5, ContinuousLinearMap.zero_apply, sub_zero, sub_zero, one_mul, Real.norm_eq_abs]
    refine (ex_le _ _).trans (le_of_eq ?_)
    simp only [Function.comp]; rw [e0]
  have e4 := (e1.add e2).add e3
  refine (e4.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_) ?_
  · rw [add_zero]; rfl
  · simp [Jt, ex]
  · simp [Jt, ex]

set_option maxHeartbeats 400000 in
lemma BB.joint (hO : IsOpen O) (c : Fin k → ℝ) {n : ℕ} : ∀ {r : (Fin k → ℝ) → C(↥(Icc a b), ℝ)}, BB hab O n r →
    ContDiffOn ℝ n (Jt hab c r) (Dm a b O c) := by
  induction n with
  | zero =>
    intro r h
    have h : ContDiffOn ℝ ∞ r O := h
    rw [Nat.cast_zero, contDiffOn_zero]
    have h1 : ContinuousOn (fun z : XX k => r (z.2 - c)) (Dm a b O c) :=
      h.continuousOn.comp (by fun_prop) (fun z hz => hz.2)
    have h2 : Continuous (fun p : C(↥(Icc a b), ℝ) × ↥(Icc a b) => p.1 p.2) := by fun_prop
    exact h2.comp_continuousOn (h1.prodMk ((continuous_projIcc (h := hab.le)).comp continuous_fst).continuousOn)
  | succ n ih =>
    intro r h
    have hd := h.down
    obtain ⟨h1, r', h2, h3⟩ := h
    have hder : ∀ z ∈ Dm a b O c, HasFDerivWithinAt (Jt hab c r) (dJt hab c r r' z) (Dm a b O c) z :=
      fun z hz => Jt_deriv hO h1 hz (h3 _ hz.2)
    rw [Nat.cast_add, Nat.cast_one]
    apply contDiffOn_succ_of_fderivWithin (fun z hz => (hder z hz).differentiableWithinAt)
    · intro h; exact absurd h (by simp)
    · have h4 : ContDiffOn ℝ n (dJt hab c r r') (Dm a b O c) := by
        unfold dJt
        refine (((ih h2).smul contDiffOn_const).add (ContDiffOn.sum fun j _ => ?_))
        exact (ih (hd.der hO _)).smul contDiffOn_const
      exact h4.congr (fun z hz => (hder z hz).fderivWithin (Dm_uniq hab hO c z hz))

set_option maxHeartbeats 400000 in
lemma joint_top (hO : IsOpen O) (c : Fin k → ℝ) {r : (Fin k → ℝ) → C(↥(Icc a b), ℝ)} (h : ∀ n, BB hab O n r) :
    ContDiffOn ℝ ∞ (Jt hab c r) (Dm a b O c) := by
  rw [contDiffOn_infty]
  exact fun n => (h n).joint hO c

end BBs

section Slices
variable {k : ℕ} {za : XX k} {R : ℝ}

/- slice -/
set_option maxHeartbeats 400000 in
noncomputable def scm (za : XX k) (R : ℝ) (F : XX k → ℝ) (y : Fin k → ℝ) : C(↥(Icc (la za R) (lb za R)), ℝ) :=
  cm (Icc (la za R) (lb za R)) (fun x => F (x, za.2 + y))

set_option maxHeartbeats 400000 in
lemma scm_apply (hR : 0 < R) {F : XX k → ℝ} (hF : ContinuousOn F (Kb za R)) {y : Fin k → ℝ} (hy : ‖y‖ ≤ R)
    (x : ↥(Icc (la za R) (lb za R))) : scm za R F y x = F (x, za.2 + y) := by
  unfold scm
  rw [cm_apply]
  exact hF.comp (by fun_prop) (fun x hx => mem_near' hR hx hy)

set_option maxHeartbeats 400000 in
lemma scm_HX (hz : 0 ≤ za.1) (hR : 0 < R) {F : XX k → ℝ} (hF : ContDiffOn ℝ ∞ F (Kb za R)) {y : Fin k → ℝ} (hy : ‖y‖ ≤ R) :
    HX (la_lt hz hR) (scm za R F y) (scm za R (pd (Kb za R) (some 0) F) y) := by
  rw [HX_iff]
  intro x
  have hK := Kb_uniq hz hR
  rw [scm_apply hR (pd_smooth hK _ hF).continuousOn hy]
  have hm := mem_near' (za := za) hR x.2 hy
  have h1 := (hF.differentiableOn (by simp) _ hm).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun x : ℝ => ((x, za.2 + y) : XX k)) (1, 0) (Icc (la za R) (lb za R)) x :=
    (hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)
  have h3 := h1.comp_hasDerivWithinAt (x : ℝ) h2 (fun x hx => mem_near' hR hx hy)
  exact h3.congr (fun x hx => by rw [ex_of _ _ hx, scm_apply hR hF.continuousOn hy]; rfl)
    (by rw [ex_of _ _ x.2, scm_apply hR hF.continuousOn hy]; rfl)

set_option maxHeartbeats 400000 in
lemma scm_BB (hz : 0 ≤ za.1) (hR : 0 < R) {O : Set (Fin k → ℝ)} (hO : O ⊆ Metric.ball 0 R) (n : ℕ) :
    ∀ {F : XX k → ℝ}, ContDiffOn ℝ ∞ F (Kb za R) → BB (la_lt hz hR) O n (scm za R F) := by
  induction n with
  | zero => intro F hF; exact (slc_gen_smooth hz hR hF).mono hO
  | succ n ih =>
    intro F hF
    exact ⟨(slc_gen_smooth hz hR hF).mono hO, _, ih (pd_smooth (Kb_uniq hz hR) _ hF),
      fun s hs => scm_HX hz hR hF (mem_ball_zero_iff.mp (hO hs)).le⟩

set_option maxHeartbeats 400000 in
lemma scm_der (hz : 0 ≤ za.1) (hR : 0 < R) {F : XX k → ℝ} (hF : ContDiffOn ℝ ∞ F (Kb za R)) {y : Fin k → ℝ}
    (hy : y ∈ Metric.ball (0 : Fin k → ℝ) R) (j : Fin k) :
    fderiv ℝ (scm za R F) y (Pi.single j 1) = scm za R (pd (Kb za R) (some j.succ) F) y := by
  ext x
  have hy' := (mem_ball_zero_iff.mp hy).le
  rw [scm_apply hR (pd_smooth (Kb_uniq hz hR) _ hF).continuousOn hy']
  have d1 := (cdo_dat Metric.isOpen_ball (slc_gen_smooth hz hR hF) hy).hasFDerivAt
  have d2 := (ContinuousMap.evalCLM ℝ x : C(↥(Icc (la za R) (lb za R)), ℝ) →L[ℝ] ℝ).hasFDerivAt.comp y d1
  have hm := mem_near' (za := za) hR x.2 hy'
  have h1 := (hF.differentiableOn (by simp) _ hm).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : Fin k → ℝ => (((x : ℝ), za.2 + y) : XX k))
      (ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ)) (Metric.ball 0 R) y := by
    have h3 : HasFDerivAt (fun y : Fin k → ℝ => (((x : ℝ), za.2 + y) : XX k)) ((0 : (Fin k → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) y :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id y).const_add _)
    exact h3.hasFDerivWithinAt
  have h4 := (h1.comp y h2 (fun y hy => mem_near' hR x.2 (mem_ball_zero_iff.mp hy).le)).hasFDerivAt (Metric.isOpen_ball.mem_nhds hy)
  have h5 : HasFDerivAt (fun y => scm za R F y x) ((fderivWithin ℝ F (Kb za R) (x, za.2 + y)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ))) y := by
    apply h4.congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with t ht
    rw [scm_apply hR hF.continuousOn (mem_ball_zero_iff.mp ht).le]; rfl
  exact congrArg (fun L => L (Pi.single j 1)) (d2.unique h5)

end Slices
end DN
end

-- part 16
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section MulAlg
variable {D : Type} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] {m : Measure D} [IsFiniteMeasure m]

set_option maxHeartbeats 400000 in
lemma Mul_mul (c d : C(D, ℝ)) (f : Lp ℝ 2 m) : Mul m c (Mul m d f) = Mul m (c * d) f := by
  apply Lp.ext
  filter_upwards [Mul_coe c (Mul m d f), Mul_coe d f, Mul_coe (c * d) f] with x h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.mul_apply]; ring

set_option maxHeartbeats 400000 in
lemma Mul_one (f : Lp ℝ 2 m) : Mul m 1 f = f := by
  apply Lp.ext
  filter_upwards [Mul_coe 1 f] with x h1
  rw [h1]; simp

set_option maxHeartbeats 400000 in
lemma Mul_symm (c : C(D, ℝ)) (f g : Lp ℝ 2 m) : (inner ℝ (Mul m c f) g : ℝ) = inner ℝ f (Mul m c g) := by
  rw [inner_L2, inner_L2]
  apply integral_congr_ae
  filter_upwards [Mul_coe c f, Mul_coe c g] with x h1 h2
  rw [h1, h2]; ring
end MulAlg

section Loc
variable {k : ℕ} {za : XX k} {R : ℝ}

set_option maxHeartbeats 400000 in
lemma fubS {a b ρ : ℝ} (c : Fin k → ℝ) {G : XX k → ℝ} (hG : ContinuousOn G (Icc a b ×ˢ Metric.closedBall c ρ)) :
    ∫ z in Icc a b ×ˢ Metric.closedBall c ρ, G z = ∫ s in Metric.closedBall 0 ρ, ∫ x in Icc a b, G (x, c + s) := by
  have hint : IntegrableOn G (Icc a b ×ˢ Metric.closedBall c ρ) (volume.prod volume) :=
    hG.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall c ρ))
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint]
  have h1 := (measurePreserving_add_left (volume : Measure (Fin k → ℝ)) c).setIntegral_preimage_emb
    (measurableEmbedding_addLeft c) (fun y => ∫ x in Icc a b, G (x, y)) (Metric.closedBall c ρ)
  rw [← h1]
  simp [preimage_add_closedBall]

set_option maxHeartbeats 400000 in
lemma box_sub (hR : 0 < R) {ρ : ℝ} (h : ρ ≤ R) : Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 ρ ⊆ Kb za R := by
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  have := mem_near' (za := za) (y := y - za.2) hR h1 ((mem_closedBall_iff_norm.mp h2).trans h)
  simpa using this

set_option maxHeartbeats 400000 in
lemma fubT (hz : 0 ≤ za.1) (hR : 0 < R) {F : XX k → ℝ} (hF : ContinuousOn F (Kb za R)) {l : ℝ → ℝ} (hl : Continuous l)
    (hl0 : ∀ x, x ∉ Ioo (la za R) (lb za R) → l x = 0) {φ : (Fin k → ℝ) → ℝ} (hφ : Continuous φ)
    (hφ0 : ∀ s, s ∉ Metric.ball (0 : Fin k → ℝ) (R/4) → φ s = 0) :
    ∫ z in Kb za R, F z * (l z.1 * φ (z.2 - za.2)) =
      ∫ s, (inner ℝ (tL (mI (la za R) (lb za R)) (scm za R F s)) (tL (mI (la za R) (lb za R)) (cm (Icc (la za R) (lb za R)) l)) : ℝ) * φ s := by
  have hsub : Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (R/4) ⊆ Kb za R := box_sub hR (by linarith)
  have hc : ContinuousOn (fun z : XX k => F z * (l z.1 * φ (z.2 - za.2))) (Kb za R) :=
    hF.mul (by fun_prop : Continuous fun z : XX k => l z.1 * φ (z.2 - za.2)).continuousOn
  have h3 : ∫ s in Metric.closedBall (0 : Fin k → ℝ) (R/4), (inner ℝ (tL (mI (la za R) (lb za R)) (scm za R F s)) (tL (mI (la za R) (lb za R)) (cm (Icc (la za R) (lb za R)) l)) : ℝ) * φ s = 
      ∫ s, (inner ℝ (tL (mI (la za R) (lb za R)) (scm za R F s)) (tL (mI (la za R) (lb za R)) (cm (Icc (la za R) (lb za R)) l)) : ℝ) * φ s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by rw [hφ0 s (fun h => hs (Metric.ball_subset_closedBall h)), mul_zero])
  rw [← h3, setIntegral_eq_of_subset_of_forall_diff_eq_zero (Kb_compact za R).measurableSet hsub, fubS za.2 (hc.mono hsub)]
  · apply setIntegral_congr_fun measurableSet_closedBall
    intro s hs
    have hs' : ‖s‖ ≤ R := (mem_closedBall_zero_iff.mp hs).trans (by linarith)
    simp only
    rw [inner_tL, ← int_mI, ← integral_mul_const]
    congr 1; ext x
    rw [scm_apply hR hF hs', cm_apply hl.continuousOn, add_sub_cancel_left]; ring
  · rintro z ⟨hz1, hz2⟩
    rw [mem_prod, not_and_or] at hz2
    rcases hz2 with h | h
    · rw [hl0 _ (fun h' => h (Ioo_subset_Icc_self h'))]; ring
    · rw [hφ0 _ (fun h' => h ?_)]; · ring
      rw [mem_ball_zero_iff] at h'
      exact mem_closedBall_iff_norm.mpr h'.le

/- fluxes -/
set_option maxHeartbeats 400000 in
noncomputable def QQ (za : XX k) (R : ℝ) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ)
    (u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))) (i : Fin (k+1)) (s : Fin k → ℝ) :
    Lp ℝ 2 (mI (la za R) (lb za R)) := ∑ j, Mul _ (scm za R (A i j) s) (u (some j) s)

set_option maxHeartbeats 400000 in
lemma flux_id (hz : 0 ≤ za.1) (hR : 0 < R) {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (Kb za R))
    {W : XX k → ℝ} (hW : ContDiffOn ℝ ∞ W (Kb za R)) (i : Fin (k+1)) {s : Fin k → ℝ} (hs : ‖s‖ ≤ R) :
    tL (mI (la za R) (lb za R)) (scm za R (fun z => ∑ j, A i j z * pd (Kb za R) (some j) W z) s) = QQ za R A (fun q => sl za R q W) i s := by
  unfold QQ sl
  simp_rw [Mul_tL]
  rw [← map_sum]; congr 1
  ext x
  have hc : ∀ j, ContinuousOn (pd (Kb za R) (some j) W) (Kb za R) := fun j => (pd_smooth (Kb_uniq hz hR) _ hW).continuousOn
  have hF : ContinuousOn (fun z => ∑ j, A i j z * pd (Kb za R) (some j) W z) (Kb za R) :=
    continuousOn_finset_sum _ fun j _ => (hA i j).continuousOn.mul (hc j)
  rw [scm_apply hR hF hs, ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ContinuousMap.mul_apply, scm_apply hR (hA i j).continuousOn hs, slc_apply hz hR _ hW hs]

/- test function -/
set_option maxHeartbeats 400000 in
def tw (za : XX k) (l : ℝ → ℝ) (φ : (Fin k → ℝ) → ℝ) (z : XX k) : ℝ := l z.1 * φ (z.2 - za.2)

set_option maxHeartbeats 400000 in
lemma tw_smooth {l : ℝ → ℝ} {φ : (Fin k → ℝ) → ℝ} (hl : ContDiff ℝ ∞ l) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (tw za l φ) := by
  unfold tw
  exact (hl.comp contDiff_fst).mul (hφ.comp (contDiff_snd.sub contDiff_const))

set_option maxHeartbeats 400000 in
lemma tw_der {l : ℝ → ℝ} {φ : (Fin k → ℝ) → ℝ} (hl : ContDiff ℝ ∞ l) (hφ : ContDiff ℝ ∞ φ) (z v : XX k) :
    fderiv ℝ (tw za l φ) z v = deriv l z.1 * v.1 * φ (z.2 - za.2) + l z.1 * fderiv ℝ φ (z.2 - za.2) v.2 := by
  have h1 : HasFDerivAt (fun z : XX k => l z.1) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv l z.1)).comp (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ))) z :=
    ((hl.differentiable (by simp) z.1).hasDerivAt.hasFDerivAt).comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : XX k => φ (z.2 - za.2)) ((fderiv ℝ φ (z.2 - za.2)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))) z :=
    HasFDerivAt.comp z ((hφ.differentiable (by simp) (z.2 - za.2)).hasFDerivAt) (hasFDerivAt_snd.sub_const za.2)
  have h3 : fderiv ℝ (fun z : XX k => l z.1 * φ (z.2 - za.2)) z = _ := (h1.mul h2).fderiv
  change (fderiv ℝ (fun z : XX k => l z.1 * φ (z.2 - za.2)) z) v = _
  rw [h3]
  simp; ring

set_option maxHeartbeats 400000 in
lemma bf_int (hz : 0 ≤ za.1) (hR : 0 < R) {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (Kb za R))
    {W : XX k → ℝ} (hW : ContDiffOn ℝ ∞ W (Kb za R)) {l : ℝ → ℝ} (hl : T1 (la za R) (lb za R) l) {φ : (Fin k → ℝ) → ℝ}
    (hφ : TC (Metric.ball 0 (R/4)) φ) :
    ∫ z in Kb za R, bf (Kb za R) A W (tw za l φ) z =
      (∫ s, (inner ℝ (QQ za R A (fun q => sl za R q W) 0 s) (tL _ (cm (Icc (la za R) (lb za R)) (deriv l))) : ℝ) * φ s) +
      ∑ i : Fin k, ∫ s, (inner ℝ (QQ za R A (fun q => sl za R q W) i.succ s) (tL _ (cm (Icc (la za R) (lb za R)) l)) : ℝ) *
        fderiv ℝ φ s (Pi.single i 1) := by
  have hK := Kb_uniq hz hR
  set F : Fin (k+1) → XX k → ℝ := fun i z => ∑ j, A i j z * pd (Kb za R) (some j) W z with hF
  have hFc : ∀ i, ContinuousOn (F i) (Kb za R) := fun i =>
    continuousOn_finset_sum _ fun j _ => (hA i j).continuousOn.mul (pd_smooth hK _ hW).continuousOn
  have e0 : ∀ z ∈ Kb za R, bf (Kb za R) A W (tw za l φ) z = F 0 z * (deriv l z.1 * φ (z.2 - za.2)) +
      ∑ i : Fin k, F i.succ z * (l z.1 * fderiv ℝ φ (z.2 - za.2) (Pi.single i 1)) := by
    intro z hz1
    unfold bf
    have h1 : fderivWithin ℝ (tw za l φ) (Kb za R) z = fderiv ℝ (tw za l φ) z :=
      ((tw_smooth hl.smooth hφ.smooth).differentiable (by simp) z).fderivWithin (hK z hz1)
    simp_rw [h1, tw_der hl.smooth hφ.smooth]
    rw [Fin.sum_univ_succ]
    simp only [hF, pd_some, Finset.sum_mul, ee_zero, ee_succ]
    simp
  have hl' : Continuous (deriv l) := hl.smooth.continuous_deriv (by simp)
  have hl0 : ∀ x, x ∉ Ioo (la za R) (lb za R) → deriv l x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hl.sub (tsupport_deriv_subset h)))
  have c0 : ContinuousOn (fun z : XX k => F 0 z * (deriv l z.1 * φ (z.2 - za.2))) (Kb za R) :=
    (hFc 0).mul (((hl'.comp continuous_fst).mul (hφ.smooth.continuous.comp (continuous_snd.sub continuous_const)))).continuousOn
  have c1 : ∀ i : Fin k, ContinuousOn (fun z : XX k => F i.succ z * (l z.1 * fderiv ℝ φ (z.2 - za.2) (Pi.single i 1))) (Kb za R) := fun i =>
    (hFc i.succ).mul (((hl.smooth.continuous.comp continuous_fst).mul ((hφ.der (Pi.single i 1)).smooth.continuous.comp
      (continuous_snd.sub continuous_const)))).continuousOn
  rw [setIntegral_congr_fun (Kb_compact za R).measurableSet e0, integral_add (pdbd (Kb_compact za R) c0)
    (integrable_finset_sum _ fun i _ => pdbd (Kb_compact za R) (c1 i)), integral_finset_sum _ fun i _ => pdbd (Kb_compact za R) (c1 i)]
  have hb : ∀ s ∈ Metric.ball (0 : Fin k → ℝ) (R/4), ‖s‖ ≤ R := fun s hs => by
    have := mem_ball_zero_iff.mp hs; linarith
  congr 1
  · rw [fubT hz hR (hFc 0) hl' hl0 hφ.smooth.continuous (fun s hs => hφ.out hs)]
    congr 1; ext s
    by_cases hs : s ∈ Metric.ball (0 : Fin k → ℝ) (R/4)
    · rw [hF, flux_id hz hR hA hW 0 (hb s hs)]
    · rw [hφ.out hs, mul_zero, mul_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hd := hφ.der (Pi.single i 1)
    rw [fubT hz hR (hFc i.succ) hl.smooth.continuous (fun x hx => hl.out hx) hd.smooth.continuous (fun s hs => hd.out hs)]
    congr 1; ext s
    by_cases hs : s ∈ Metric.ball (0 : Fin k → ℝ) (R/4)
    · rw [hF, flux_id hz hR hA hW i.succ (hb s hs)]
    · rw [hd.out hs, mul_zero, mul_zero]

end Loc
end DN
end

-- part 17
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section LDs
variable {k : ℕ}

set_option maxHeartbeats 400000 in
lemma fd_clm {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {O : Set (Fin k → ℝ)} (hO : IsOpen O) (T : F →L[ℝ] G) {r : (Fin k → ℝ) → F}
    (h : ContDiffOn ℝ ∞ r O) {s : Fin k → ℝ} (hs : s ∈ O) (v : Fin k → ℝ) :
    fderiv ℝ (fun s => T (r s)) s v = T (fderiv ℝ r s v) := by
  have h1 : fderiv ℝ (fun s => T (r s)) s = _ := (T.hasFDerivAt.comp s (cdo_dat hO h hs).hasFDerivAt).fderiv
  rw [h1]; rfl

/- local data -/
structure LD (za : XX k) (R δ c : ℝ) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ) (W : ℕ → XX k → ℝ)
    (u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))) : Prop where
  hz : 0 ≤ za.1
  hR : 0 < R
  hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (Kb za R)
  hc : 0 < c
  hel : ∀ z ∈ Kb za R, ∀ ξ : Fin (k+1) → ℝ, c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j z * ξ j * ξ i
  hW : ∀ n, ContDiffOn ℝ ∞ (W n) (Kb za R)
  hWb : ∀ n, ∀ z ∈ Kb za R, z.1 = 0 → W n z = W 0 z
  hWc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ‖JJ za R (W n) - JJ za R (W m)‖ ^ 2 ≤ ε
  hWe : ∀ w, Vloc za R w → Tendsto (fun n => ∫ z in Kb za R, bf (Kb za R) A (W n) w z) atTop (𝓝 0)
  hd : 0 < δ
  hdR : δ ≤ R/4
  wl : ∀ q, WL (Metric.ball 0 δ) (fun n => sl za R q (W n)) (u q)

variable {za : XX k} {R δ c : ℝ} {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} {W : ℕ → XX k → ℝ}
    {u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))}

set_option maxHeartbeats 400000 in
lemma LD.nR (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) : ‖s‖ ≤ R := by
  have h1 := mem_ball_zero_iff.mp hs
  have := h.hdR; have := h.hR
  linarith

set_option maxHeartbeats 400000 in
lemma LD.bR (h : LD za R δ c A W u) : Metric.ball (0 : Fin k → ℝ) δ ⊆ Metric.ball 0 R := by
  apply Metric.ball_subset_ball
  have := h.hdR; have := h.hR
  linarith

set_option maxHeartbeats 400000 in
lemma LD.tang (h : LD za R δ c A W u) (j : Fin k) :
    EqOn (u (some j.succ)) (fun s => fderiv ℝ (u none) s (Pi.single j 1)) (Metric.ball 0 δ) := by
  have hO := Metric.isOpen_ball (x := (0 : Fin k → ℝ)) (ε := δ)
  refine (h.wl (some j.succ)).unique hO (((h.wl none).der hO (Pi.single j 1)).congr (fun n s hs => ?_) (fun s _ => rfl))
  have h1 := fd_clm hO (tL (mI (la za R) (lb za R))) ((slc_gen_smooth h.hz h.hR (h.hW n)).mono h.bR) hs (Pi.single j 1)
  have h2 := scm_der h.hz h.hR (h.hW n) (h.bR hs) j
  change _ = fderiv ℝ (fun s => tL (mI (la za R) (lb za R)) (scm za R (W n) s)) s (Pi.single j 1)
  refine Eq.trans ?_ h1.symm
  exact congrArg (tL (mI (la za R) (lb za R))) h2.symm

/- continuous representative -/
set_option maxHeartbeats 400000 in
noncomputable def rr (hab : la za R < lb za R) (u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R)))
    (s : Fin k → ℝ) : C(↥(Icc (la za R) (lb za R)), ℝ) := EE1 (u none s) + EE2 hab (u (some 0) s)

set_option maxHeartbeats 400000 in
lemma LD.hab (h : LD za R δ c A W u) : la za R < lb za R := la_lt h.hz h.hR

set_option maxHeartbeats 400000 in
lemma LD.rr_smooth (h : LD za R δ c A W u) : ContDiffOn ℝ ∞ (rr h.hab u) (Metric.ball 0 δ) :=
  (EE1.contDiff.comp_contDiffOn (h.wl none).s).add ((EE2 h.hab).contDiff.comp_contDiffOn (h.wl (some 0)).s)

set_option maxHeartbeats 400000 in
lemma LD.wlT (h : LD za R δ c A W u) {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    (T : C(↥(Icc (la za R) (lb za R)), ℝ) →L[ℝ] H') :
    WL (Metric.ball 0 δ) (fun n s => T (scm za R (W n) s)) (fun s => T (rr h.hab u s)) := by
  have hO := Metric.isOpen_ball (x := (0 : Fin k → ℝ)) (ε := δ)
  refine (((h.wl none).clm hO (T.comp EE1)).add hO ((h.wl (some 0)).clm hO (T.comp (EE2 h.hab)))).congr (fun n s hs => ?_) (fun s _ => ?_)
  · have := EE_exact h.hab (scm_HX h.hz h.hR (h.hW n) (h.nR hs))
    conv_lhs => rw [← this]
    rw [map_add]; rfl
  · simp only [rr, map_add]; rfl

set_option maxHeartbeats 400000 in
lemma LD.rr_tL (h : LD za R δ c A W u) : EqOn (fun s => tL (mI (la za R) (lb za R)) (rr h.hab u s)) (u none) (Metric.ball 0 δ) :=
  (h.wlT (tL (mI (la za R) (lb za R)))).unique Metric.isOpen_ball (h.wl none)

set_option maxHeartbeats 400000 in
lemma LD.rr_bd (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) (x : ↥(Icc (la za R) (lb za R)))
    (hx : (x : ℝ) = 0) : rr h.hab u s x = W 0 (0, za.2 + s) := by
  have h1 := h.wlT (ContinuousMap.evalCLM ℝ x)
  have h2 : ∀ n, ∀ s ∈ Metric.ball (0 : Fin k → ℝ) δ, scm za R (W n) s x = scm za R (W 0) s x := by
    intro n s hs
    rw [scm_apply h.hR (h.hW n).continuousOn (h.nR hs), scm_apply h.hR (h.hW 0).continuousOn (h.nR hs)]
    exact h.hWb n _ (mem_near' h.hR x.2 (h.nR hs)) hx
  have h3 := h1.unique Metric.isOpen_ball ((WL.const (h1.sn 0)).congr (fun n s hs => h2 n s hs) (fun _ _ => rfl))
  have h4 := h3 hs
  change rr h.hab u s x = scm za R (W 0) s x at h4
  rw [h4, scm_apply h.hR (h.hW 0).continuousOn (h.nR hs), hx]

set_option maxHeartbeats 400000 in
lemma LD.scmA (h : LD za R δ c A W u) (i j) : ContDiffOn ℝ ∞ (scm za R (A i j)) (Metric.ball 0 δ) :=
  (slc_gen_smooth h.hz h.hR (h.hA i j)).mono h.bR

set_option maxHeartbeats 400000 in
lemma LD.wlQ (h : LD za R δ c A W u) (i : Fin (k+1)) :
    WL (Metric.ball 0 δ) (fun n => QQ za R A (fun q => sl za R q (W n)) i) (QQ za R A u i) := by
  have hO := Metric.isOpen_ball (x := (0 : Fin k → ℝ)) (ε := δ)
  unfold QQ
  apply WL.sum hO
  intro j _
  have hs : ContDiffOn ℝ ∞ (fun s => Mul (mI (la za R) (lb za R)) (scm za R (A i j) s)) (Metric.ball 0 δ) :=
    (Mul (mI (la za R) (lb za R))).contDiff.comp_contDiffOn (h.scmA i j)
  exact (h.wl (some j)).app hO hs hs (fun s _ u w => Mul_symm _ u w)

set_option maxHeartbeats 400000 in
lemma LD.weak0 (h : LD za R δ c A W u) {l : ℝ → ℝ} (hl : T1 (la za R) (lb za R) l) {φ : (Fin k → ℝ) → ℝ}
    (hφ : TC (Metric.ball 0 δ) φ) :
    (∫ s, (inner ℝ (QQ za R A u 0 s) (tL _ (cm (Icc (la za R) (lb za R)) (deriv l))) : ℝ) * φ s) +
      ∑ i : Fin k, ∫ s, (inner ℝ (QQ za R A u i.succ s) (tL _ (cm (Icc (la za R) (lb za R)) l)) : ℝ) *
        fderiv ℝ φ s (Pi.single i 1) = 0 := by
  have hO := Metric.isOpen_ball (x := (0 : Fin k → ℝ)) (ε := δ)
  have hφ' : TC (Metric.ball 0 (R/4)) φ := ⟨hφ.smooth, hφ.comp, hφ.sub.trans (Metric.ball_subset_ball h.hdR)⟩
  have key : ∀ (i : Fin (k+1)) (e : Lp ℝ 2 (mI (la za R) (lb za R))) (ψ : (Fin k → ℝ) → ℝ), TC (Metric.ball 0 δ) ψ →
      Tendsto (fun n => ∫ s, (inner ℝ (QQ za R A (fun q => sl za R q (W n)) i s) e : ℝ) * ψ s) atTop
        (𝓝 (∫ s, (inner ℝ (QQ za R A u i s) e : ℝ) * ψ s)) := by
    intro i e ψ hψ
    have h1 := (h.wlQ i).lim (fun s => ψ s • e) (TC.smul' hO hψ contDiffOn_const)
    simp_rw [inner_smul_right] at h1
    simp_rw [mul_comm _ (ψ _)]
    exact h1
  have hV : Vloc za R (tw za l φ) := by
    refine ⟨(tw_smooth hl.smooth hφ.smooth).contDiffOn, fun z hz hz' => ?_, fun z hz hz0 => ?_⟩
    · unfold tw
      by_contra hne
      rw [mul_eq_zero, not_or] at hne
      obtain ⟨h1, h2⟩ := hne
      have h3 : z.1 ∈ Ioo (la za R) (lb za R) := by by_contra h'; exact h1 (hl.out h')
      have h4 : z.2 - za.2 ∈ Metric.ball (0 : Fin k → ℝ) (R/4) := by by_contra h'; exact h2 (hφ'.out h')
      have h5 := mem_near' (za := za) (y := z.2 - za.2) h.hR (Ioo_subset_Icc_self h3)
        ((mem_ball_zero_iff.mp h4).le.trans (by linarith [h.hR]))
      apply hz'
      have := mem_near (za := za) (r := 3*R/4) h.hR (by linarith [h.hR]) (Ioo_subset_Icc_self h3)
        ((mem_ball_zero_iff.mp h4).le.trans (by linarith [h.hR]))
      simpa using this.1
    · unfold tw
      rw [hl.out, zero_mul]
      intro h1
      have := h1.1
      rw [hz0] at this
      exact absurd this (not_lt.mpr (le_max_left _ _))
  have l1 := h.hWe _ hV
  simp_rw [fun n => bf_int h.hz h.hR h.hA (h.hW n) hl hφ'] at l1
  exact tendsto_nhds_unique ((key 0 _ φ hφ).add (tendsto_finset_sum _ fun i _ => key i.succ _ _ (hφ.der _))) l1

/- minus divergence of tangential fluxes -/
set_option maxHeartbeats 400000 in
noncomputable def hh (za : XX k) (R : ℝ) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ)
    (u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))) (s : Fin k → ℝ) :
    Lp ℝ 2 (mI (la za R) (lb za R)) := - ∑ i : Fin k, fderiv ℝ (QQ za R A u i.succ) s (Pi.single i 1)

set_option maxHeartbeats 400000 in
lemma LD.hh_smooth (h : LD za R δ c A W u) : ContDiffOn ℝ ∞ (hh za R A u) (Metric.ball 0 δ) := by
  unfold hh
  exact (ContDiffOn.sum fun i _ => fder_smooth Metric.isOpen_ball (h.wlQ i.succ).s _).neg

set_option maxHeartbeats 400000 in
lemma LD.weak (h : LD za R δ c A W u) {l : ℝ → ℝ} (hl : T1 (la za R) (lb za R) l) {s : Fin k → ℝ}
    (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) :
    (inner ℝ (QQ za R A u 0 s) (tL _ (cm (Icc (la za R) (lb za R)) (deriv l))) : ℝ) =
      - inner ℝ (hh za R A u s) (tL _ (cm (Icc (la za R) (lb za R)) l)) := by
  have hO := Metric.isOpen_ball (x := (0 : Fin k → ℝ)) (ε := δ)
  set e := tL (mI (la za R) (lb za R)) (cm (Icc (la za R) (lb za R)) l)
  set e' := tL (mI (la za R) (lb za R)) (cm (Icc (la za R) (lb za R)) (deriv l)) with he'
  refine weak_unique (G := fun s => (inner ℝ (QQ za R A u 0 s) e' : ℝ)) (G' := fun s => - (inner ℝ (hh za R A u s) e : ℝ))
    hO ((h.wlQ 0).s.inner ℝ contDiffOn_const) (h.hh_smooth.inner ℝ contDiffOn_const).neg (fun φ hφ => ?_) hs
  have h1 : (∫ s, (inner ℝ (QQ za R A u 0 s) e' : ℝ) * φ s) +
      ∑ i : Fin k, ∫ s, (inner ℝ (QQ za R A u i.succ s) e : ℝ) * fderiv ℝ φ s (Pi.single i 1) = 0 := h.weak0 hl hφ
  have h2 : ∀ i : Fin k, ∫ s, (inner ℝ (QQ za R A u i.succ s) e : ℝ) * fderiv ℝ φ s (Pi.single i 1) =
      - ∫ s, (inner ℝ (fderiv ℝ (QQ za R A u i.succ) s (Pi.single i 1)) e : ℝ) * φ s := by
    intro i
    have h3 := ibp hO (G := fun s => (inner ℝ (QQ za R A u i.succ s) e : ℝ)) ((h.wlQ i.succ).s.inner ℝ contDiffOn_const) hφ (Pi.single i 1)
    rw [← neg_eq_iff_eq_neg] at h3
    simp only [RCLike.inner_apply, conj_trivial] at h3
    simp_rw [mul_comm _ (fderiv ℝ φ _ _)]
    rw [← h3]; congr 1
    congr 1; ext s
    by_cases hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ
    · have h4 := fd_clm hO (innerSL ℝ e) (h.wlQ i.succ).s hs (Pi.single i 1)
      simp only [innerSL_apply_apply] at h4
      simp_rw [real_inner_comm] at h4 ⊢
      rw [h4, mul_comm]
    · rw [hφ.out hs]; simp
  have h5 : ∀ i : Fin k, Integrable (fun s => (inner ℝ (fderiv ℝ (QQ za R A u i.succ) s (Pi.single i 1)) e : ℝ) * φ s) := by
    intro i
    have h6 := pair_int hO (G := fun s => (inner ℝ (fderiv ℝ (QQ za R A u i.succ) s (Pi.single i 1)) e : ℝ)) 
      ((fder_smooth hO (h.wlQ i.succ).s _).inner ℝ contDiffOn_const) hφ
    refine h6.congr (ae_of_all _ fun s => ?_)
    simp [mul_comm]
  simp_rw [h2] at h1
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero, ← integral_finset_sum _ fun i _ => h5 i] at h1
  simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [mul_comm (φ _)]
  rw [h1]; congr 1; ext s
  rw [hh, inner_neg_left, sum_inner, neg_neg, Finset.sum_mul]

end LDs
end DN
end

-- part 18
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section LDb
variable {k : ℕ} {za : XX k} {R δ c : ℝ} {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} {W : ℕ → XX k → ℝ}
    {u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))}

/- normal flux -/
set_option maxHeartbeats 400000 in
noncomputable def pp (hab : la za R < lb za R) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ)
    (u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))) (s : Fin k → ℝ) :
    C(↥(Icc (la za R) (lb za R)), ℝ) := EE1 (QQ za R A u 0 s) + EE2 hab (hh za R A u s)

set_option maxHeartbeats 400000 in
lemma LD.pp_smooth (h : LD za R δ c A W u) : ContDiffOn ℝ ∞ (pp h.hab A u) (Metric.ball 0 δ) :=
  (EE1.contDiff.comp_contDiffOn (h.wlQ 0).s).add ((EE2 h.hab).contDiff.comp_contDiffOn h.hh_smooth)

set_option maxHeartbeats 400000 in
lemma LD.pp_tL (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) :
    tL (mI (la za R) (lb za R)) (pp h.hab A u s) = QQ za R A u 0 s :=
  duBois h.hab (fun l hl => h.weak hl hs)

/- normal derivative -/
set_option maxHeartbeats 400000 in
noncomputable def vv (hab : la za R < lb za R) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ)
    (u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))) (s : Fin k → ℝ) :
    C(↥(Icc (la za R) (lb za R)), ℝ) :=
  scm za R (fun z => (A 0 0 z)⁻¹) s * (pp hab A u s + - ∑ j : Fin k, scm za R (A 0 j.succ) s * fderiv ℝ (rr hab u) s (Pi.single j 1))

/- tangential fluxes -/
set_option maxHeartbeats 400000 in
noncomputable def qq (hab : la za R < lb za R) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ)
    (u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))) (i : Fin k) (s : Fin k → ℝ) :
    C(↥(Icc (la za R) (lb za R)), ℝ) :=
  scm za R (A i.succ 0) s * vv hab A u s + ∑ j : Fin k, scm za R (A i.succ j.succ) s * fderiv ℝ (rr hab u) s (Pi.single j 1)

/- minus divergence -/
set_option maxHeartbeats 400000 in
noncomputable def gg (hab : la za R < lb za R) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ)
    (u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))) (s : Fin k → ℝ) :
    C(↥(Icc (la za R) (lb za R)), ℝ) := - ∑ i : Fin k, fderiv ℝ (qq hab A u i) s (Pi.single i 1)

set_option maxHeartbeats 400000 in
lemma LD.A00 (h : LD za R δ c A W u) {z : XX k} (hz : z ∈ Kb za R) : A 0 0 z ≠ 0 := by
  have h1 := h.hel z hz (Pi.single 0 1)
  have h2 : ∑ i : Fin (k+1), (Pi.single 0 1 : Fin (k+1) → ℝ) i ^ 2 = 1 := by
    rw [Finset.sum_eq_single 0] <;> simp +contextual [Pi.single_apply]
  have h3 : ∑ i, ∑ j, A i j z * (Pi.single 0 1 : Fin (k+1) → ℝ) j * (Pi.single 0 1 : Fin (k+1) → ℝ) i = A 0 0 z := by
    simp [Pi.single_apply]
  rw [h2, h3, mul_one] at h1
  exact (h.hc.trans_le h1).ne'

set_option maxHeartbeats 400000 in
lemma LD.Ainv (h : LD za R δ c A W u) : ContDiffOn ℝ ∞ (fun z => (A 0 0 z)⁻¹) (Kb za R) :=
  (h.hA 0 0).inv (fun z hz => h.A00 hz)

set_option maxHeartbeats 400000 in
lemma LD.BA (h : LD za R δ c A W u) (n : ℕ) {F : XX k → ℝ} (hF : ContDiffOn ℝ ∞ F (Kb za R)) :
    BB h.hab (Metric.ball 0 δ) n (scm za R F) := scm_BB h.hz h.hR h.bR n hF

set_option maxHeartbeats 400000 in
lemma LD.vvB (h : LD za R δ c A W u) {n : ℕ} (h1 : BB h.hab (Metric.ball 0 δ) n (rr h.hab u))
    (h2 : BB h.hab (Metric.ball 0 δ) n (pp h.hab A u)) : BB h.hab (Metric.ball 0 δ) n (vv h.hab A u) :=
  (h.BA n h.Ainv).mul (h2.add (BB.neg (BB.sum _ fun j _ => (h.BA n (h.hA _ _)).mul (h1.der Metric.isOpen_ball _))))

set_option maxHeartbeats 400000 in
lemma LD.qqB (h : LD za R δ c A W u) {n : ℕ} (h1 : BB h.hab (Metric.ball 0 δ) n (rr h.hab u))
    (h2 : BB h.hab (Metric.ball 0 δ) n (pp h.hab A u)) (i : Fin k) : BB h.hab (Metric.ball 0 δ) n (qq h.hab A u i) :=
  ((h.BA n (h.hA _ _)).mul (h.vvB h1 h2)).add (BB.sum _ fun j _ => (h.BA n (h.hA _ _)).mul (h1.der Metric.isOpen_ball _))

set_option maxHeartbeats 400000 in
lemma LD.ggB (h : LD za R δ c A W u) {n : ℕ} (h1 : BB h.hab (Metric.ball 0 δ) n (rr h.hab u))
    (h2 : BB h.hab (Metric.ball 0 δ) n (pp h.hab A u)) : BB h.hab (Metric.ball 0 δ) n (gg h.hab A u) :=
  BB.neg (BB.sum _ fun i _ => (h.qqB h1 h2 i).der Metric.isOpen_ball _)

set_option maxHeartbeats 400000 in
lemma LD.rr0 (h : LD za R δ c A W u) : BB h.hab (Metric.ball 0 δ) 0 (rr h.hab u) := h.rr_smooth
set_option maxHeartbeats 400000 in
lemma LD.pp0 (h : LD za R δ c A W u) : BB h.hab (Metric.ball 0 δ) 0 (pp h.hab A u) := h.pp_smooth

set_option maxHeartbeats 400000 in
lemma LD.drr_tL (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) (j : Fin k) :
    tL (mI (la za R) (lb za R)) (fderiv ℝ (rr h.hab u) s (Pi.single j 1)) = u (some j.succ) s := by
  rw [h.tang j hs, ← fd_clm Metric.isOpen_ball (tL (mI (la za R) (lb za R))) h.rr_smooth hs]
  have h1 : (fun s => tL (mI (la za R) (lb za R)) (rr h.hab u s)) =ᶠ[𝓝 s] u none := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
    exact h.rr_tL ht
  rw [h1.fderiv_eq]

set_option maxHeartbeats 400000 in
lemma LD.vv_tL (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) :
    tL (mI (la za R) (lb za R)) (vv h.hab A u s) = u (some 0) s := by
  unfold vv
  rw [← Mul_tL, map_add, map_neg, map_sum, h.pp_tL hs]
  simp_rw [← Mul_tL, h.drr_tL hs]
  unfold QQ
  rw [Fin.sum_univ_succ, add_neg_cancel_right, Mul_mul]
  have h1 : scm za R (fun z => (A 0 0 z)⁻¹) s * scm za R (A 0 0) s = 1 := by
    ext x
    rw [ContinuousMap.mul_apply, scm_apply h.hR h.Ainv.continuousOn (h.nR hs), scm_apply h.hR (h.hA 0 0).continuousOn (h.nR hs)]
    exact inv_mul_cancel₀ (h.A00 (mem_near' h.hR x.2 (h.nR hs)))
  rw [h1, Mul_one]

set_option maxHeartbeats 400000 in
lemma LD.qq_tL (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) (i : Fin k) :
    tL (mI (la za R) (lb za R)) (qq h.hab A u i s) = QQ za R A u i.succ s := by
  unfold qq
  rw [map_add, map_sum, ← Mul_tL, h.vv_tL hs]
  simp_rw [← Mul_tL, h.drr_tL hs]
  unfold QQ
  rw [Fin.sum_univ_succ]

set_option maxHeartbeats 400000 in
lemma LD.gg_tL (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) :
    tL (mI (la za R) (lb za R)) (gg h.hab A u s) = hh za R A u s := by
  unfold gg hh
  rw [map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← fd_clm Metric.isOpen_ball (tL (mI (la za R) (lb za R))) (h.qqB h.rr0 h.pp0 i).smooth hs]
  have h1 : (fun s => tL (mI (la za R) (lb za R)) (qq h.hab A u i s)) =ᶠ[𝓝 s] QQ za R A u i.succ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
    exact h.qq_tL ht i
  rw [h1.fderiv_eq]

set_option maxHeartbeats 400000 in
lemma LD.HXr (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) :
    HX h.hab (rr h.hab u s) (vv h.hab A u s) := by
  have := EE_HX h.hab (u none s) (vv h.hab A u s)
  rwa [h.vv_tL hs] at this

set_option maxHeartbeats 400000 in
lemma LD.HXp (h : LD za R δ c A W u) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) :
    HX h.hab (pp h.hab A u s) (gg h.hab A u s) := by
  have := EE_HX h.hab (QQ za R A u 0 s) (gg h.hab A u s)
  rwa [h.gg_tL hs] at this

set_option maxHeartbeats 400000 in
lemma LD.allB (h : LD za R δ c A W u) (n : ℕ) : BB h.hab (Metric.ball 0 δ) n (rr h.hab u) ∧ BB h.hab (Metric.ball 0 δ) n (pp h.hab A u) := by
  induction n with
  | zero => exact ⟨h.rr0, h.pp0⟩
  | succ n ih =>
    exact ⟨⟨h.rr_smooth, _, h.vvB ih.1 ih.2, fun s hs => h.HXr hs⟩, ⟨h.pp_smooth, _, h.ggB ih.1 ih.2, fun s hs => h.HXp hs⟩⟩

/- the smooth local solution -/
set_option maxHeartbeats 400000 in
noncomputable def LD.U (h : LD za R δ c A W u) : XX k → ℝ := Jt h.hab za.2 (rr h.hab u)

/- curves of derivatives -/
set_option maxHeartbeats 400000 in
noncomputable def LD.dc (h : LD za R δ c A W u) : Option (Fin (k+1)) → (Fin k → ℝ) → C(↥(Icc (la za R) (lb za R)), ℝ)
  | none => rr h.hab u
  | some i => Fin.cases (vv h.hab A u) (fun j s => fderiv ℝ (rr h.hab u) s (Pi.single j 1)) i

set_option maxHeartbeats 400000 in
lemma LD.dc_tL (h : LD za R δ c A W u) (q) {s : Fin k → ℝ} (hs : s ∈ Metric.ball (0 : Fin k → ℝ) δ) :
    tL (mI (la za R) (lb za R)) (h.dc q s) = u q s := by
  match q with
  | none => exact h.rr_tL hs
  | some i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.vv_tL hs
    · exact h.drr_tL hs j

set_option maxHeartbeats 400000 in
lemma LD.sub (h : LD za R δ c A W u) {ρ : ℝ} (h1 : ρ < δ) : Kb za ρ ⊆ Dm (la za R) (lb za R) (Metric.ball 0 δ) za.2 := by
  rintro z ⟨h2, h3⟩
  rw [mem_closedBall_iff_norm, Prod.norm_def, max_le_iff] at h2
  obtain ⟨h4, h5⟩ := h2
  have := h.hdR
  have h3 : 0 ≤ z.1 := h3
  rw [Prod.fst_sub, Real.norm_eq_abs, abs_le] at h4
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold la; rw [max_le_iff]; exact ⟨h3, by linarith⟩
  · unfold lb; linarith
  · change z.2 - za.2 ∈ Metric.ball 0 δ
    rw [mem_ball_zero_iff]; exact lt_of_le_of_lt h5 h1

set_option maxHeartbeats 400000 in
lemma LD.U_smooth (h : LD za R δ c A W u) {ρ : ℝ} (h1 : ρ < δ) : ContDiffOn ℝ ∞ h.U (Kb za ρ) :=
  (joint_top Metric.isOpen_ball za.2 (fun n => (h.allB n).1)).mono (h.sub h1)

set_option maxHeartbeats 400000 in
lemma LD.U_pd (h : LD za R δ c A W u) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < δ) (q) {z : XX k} (hz : z ∈ Kb za ρ) :
    pd (Kb za ρ) q h.U z = ex h.hab (h.dc q (z.2 - za.2)) z.1 := by
  have hz' := h.sub h1 hz
  match q with
  | none => rfl
  | some i =>
    rw [pd_some]
    have h2 := (Jt_deriv Metric.isOpen_ball h.rr_smooth hz' (h.HXr hz'.2)).mono (h.sub h1)
    have h3 : fderivWithin ℝ h.U (Kb za ρ) z = _ := h2.fderivWithin (Kb_uniq h.hz h0 z hz)
    rw [h3]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [dJt, LD.dc, Jt]
    · simp [dJt, LD.dc, Jt, Pi.single_apply]

set_option maxHeartbeats 400000 in
lemma LD.U_bd (h : LD za R δ c A W u) {ρ : ℝ} (h1 : ρ < δ) {z : XX k} (hz : z ∈ Kb za ρ) (h0 : z.1 = 0) : h.U z = W 0 z := by
  have hz' := h.sub h1 hz
  have h2 := h.rr_bd hz'.2 ⟨z.1, hz'.1⟩ h0
  change ex h.hab (rr h.hab u (z.2 - za.2)) z.1 = _
  rw [ex_of h.hab _ hz'.1, h2]
  congr 1
  ext <;> simp [h0]

end LDb
end DN
end

-- part 19
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section LDc
variable {k : ℕ} {za : XX k} {R δ c : ℝ} {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} {W : ℕ → XX k → ℝ}
    {u : Option (Fin (k+1)) → (Fin k → ℝ) → Lp ℝ 2 (mI (la za R) (lb za R))}

set_option maxHeartbeats 400000 in
lemma tL_norm {a b : ℝ} (f : C(↥(Icc a b), ℝ)) : ‖tL (mI a b) f‖ ^ 2 = ∫ x, f x ^ 2 ∂(mI a b) := by
  rw [← real_inner_self_eq_norm_sq, inner_tL]
  congr 1; ext x; ring

set_option maxHeartbeats 400000 in
lemma pd_sub {K : Set (XX k)} (hK : UniqueDiffOn ℝ K) (q : Option (Fin (k+1))) {w w' : XX k → ℝ}
    (hw : ContDiffOn ℝ ∞ w K) (hw' : ContDiffOn ℝ ∞ w' K) {z : XX k} (hz : z ∈ K) :
    pd K q (w - w') z = pd K q w z - pd K q w' z := by
  have h1 : w - w' = w + (-1 : ℝ) • w' := by simp [sub_eq_add_neg]
  rw [h1, pd_add hK q hw (cdo_smul _ hw') hz, pd_smul hK q _ hw' hz]; ring

set_option maxHeartbeats 400000 in
lemma pd_mono {K K' : Set (XX k)} (h : K ⊆ K') (hK : UniqueDiffOn ℝ K) (q : Option (Fin (k+1))) {w : XX k → ℝ}
    (hw : ContDiffOn ℝ ∞ w K') {z : XX k} (hz : z ∈ K) : pd K q w z = pd K' q w z := by
  cases q with
  | none => rfl
  | some i =>
    simp only [pd_some]
    rw [fderivWithin_subset h (hK z hz) (hw.differentiableOn (by simp) z (h hz))]

/- slices of the difference of a function and a curve -/
set_option maxHeartbeats 400000 in
lemma sl_sub_norm (hz : 0 ≤ za.1) (hR : 0 < R) (q : Option (Fin (k+1))) {w : XX k → ℝ} (hw : ContDiffOn ℝ ∞ w (Kb za R))
    {s : Fin k → ℝ} (hs : ‖s‖ ≤ R) (r : C(↥(Icc (la za R) (lb za R)), ℝ)) :
    ‖sl za R q w s - tL (mI (la za R) (lb za R)) r‖ ^ 2 =
      ∫ x in Icc (la za R) (lb za R), (pd (Kb za R) q w (x, za.2 + s) - ex (la_lt hz hR) r x) ^ 2 := by
  unfold sl
  rw [← map_sub, tL_norm, ← int_mI]
  congr 1; ext x
  rw [ContinuousMap.sub_apply, slc_apply hz hR q hw hs, ex_mem]

set_option maxHeartbeats 400000 in
lemma sl_norm_le (hz : 0 ≤ za.1) (hR : 0 < R) (q : Option (Fin (k+1))) {w : XX k → ℝ} (hw : ContDiffOn ℝ ∞ w (Kb za R)) :
    ∫ s in Metric.closedBall (0 : Fin k → ℝ) (R/4), ‖sl za R q w s‖ ^ 2 ≤ ‖JJ za R w‖ ^ 2 := by
  have hp := (pd_smooth (Kb_uniq hz hR) q hw).continuousOn
  have hsub : Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (R/4) ⊆ Kb za R := box_sub hR (by linarith)
  have h1 : ∫ s in Metric.closedBall (0 : Fin k → ℝ) (R/4), ‖sl za R q w s‖ ^ 2 =
      ∫ z in Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (R/4), pd (Kb za R) q w z ^ 2 := by
    rw [fubS za.2 (G := fun z => pd (Kb za R) q w z ^ 2) ((hp.mono hsub).pow 2)]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro s hs
    have hs' : ‖s‖ ≤ R := (mem_closedBall_zero_iff.mp hs).trans (by linarith)
    have h2 := sl_sub_norm hz hR q hw hs' 0
    simp only [map_zero, sub_zero] at h2
    simp only
    rw [h2]; congr 1; ext x; simp [ex]
  rw [h1, JJ_norm hz hR hw]
  calc _ ≤ ∫ z in Kb za R, pd (Kb za R) q w z ^ 2 :=
        setIntegral_mono_set (pdbd (Kb_compact za R) (hp.pow 2)) (ae_of_all _ fun z => sq_nonneg _) hsub.eventuallyLE
    _ ≤ _ := Finset.single_le_sum (f := fun q => ∫ z in Kb za R, pd (Kb za R) q w z ^ 2)
        (fun q _ => integral_nonneg fun z => sq_nonneg _) (Finset.mem_univ q)

set_option maxHeartbeats 400000 in
lemma LD.dcB (h : LD za R δ c A W u) (n : ℕ) (q) : BB h.hab (Metric.ball 0 δ) n (h.dc q) := by
  obtain ⟨h1, h2⟩ := h.allB n
  match q with
  | none => exact h1
  | some i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.vvB h1 h2
    · exact h1.der Metric.isOpen_ball _

set_option maxHeartbeats 400000 in
lemma LD.conv (h : LD za R δ c A W u) (q) : Tendsto (fun n => ∫ z in Kb za (δ/2),
    (pd (Kb za (δ/2)) q (W n) z - pd (Kb za (δ/2)) q h.U z) ^ 2) atTop (𝓝 0) := by
  have hd := h.hd
  have hdR := h.hdR
  have hR := h.hR
  have hO := Metric.isOpen_ball (x := (0 : Fin k → ℝ)) (ε := δ)
  let β : ContDiffBump (0 : Fin k → ℝ) := ⟨δ/2, 3*δ/4, by linarith, by linarith⟩
  have hβ : TC (Metric.ball 0 δ) (β : (Fin k → ℝ) → ℝ) :=
    ⟨β.contDiff, β.hasCompactSupport, by
      rw [β.tsupport_eq]; exact Metric.closedBall_subset_ball (by change 3*δ/4 < δ; linarith)⟩
  have hsm : ∀ n, ContDiffOn ℝ ∞ (fun s => sl za R q (W n) s) (Metric.ball 0 R) := fun n => sl_smooth h.hz hR q (h.hW n)
  have hBR : Metric.closedBall (0 : Fin k → ℝ) (R/4) ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball (by linarith)
  have hst := (h.wl q).strong hO hβ (fun x => β.nonneg) (by
    intro ε hε
    obtain ⟨N, hN⟩ := h.hWc ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    refine le_trans ?_ (hN n hn m hm)
    have hw := cdo_sub (h.hW n) (h.hW m)
    rw [← JJ_sub h.hz hR (h.hW n) (h.hW m)]
    refine le_trans ?_ (sl_norm_le h.hz hR q hw)
    have h0 : ∀ s ∉ Metric.closedBall (0 : Fin k → ℝ) (R/4), β s * ‖sl za R q (W n) s - sl za R q (W m) s‖ ^ 2 = 0 := by
      intro s hs
      rw [hβ.out (fun h' => hs ((Metric.ball_subset_closedBall h').trans hdR)), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    have hcK := isCompact_closedBall (0 : Fin k → ℝ) (R/4)
    apply setIntegral_mono_on
    · exact ((β.continuous.continuousOn).mul ((((hsm n).continuousOn.sub (hsm m).continuousOn).mono hBR).norm.pow 2)).integrableOn_compact hcK
    · exact (((sl_smooth h.hz hR q hw).continuousOn.mono hBR).norm.pow 2).integrableOn_compact hcK
    · exact measurableSet_closedBall
    · intro s hs
      have hs' : ‖s‖ ≤ R := (mem_closedBall_zero_iff.mp hs).trans (by linarith)
      have h2 : sl za R q (W n - W m) s = sl za R q (W n) s - sl za R q (W m) s := by
        unfold sl; rw [← map_sub]; congr 1; ext x
        rw [ContinuousMap.sub_apply, slc_apply h.hz hR q hw hs', slc_apply h.hz hR q (h.hW n) hs', slc_apply h.hz hR q (h.hW m) hs',
          pd_sub (Kb_uniq h.hz hR) q (h.hW n) (h.hW m) (mem_near' hR x.2 hs')]
      rw [h2]
      exact mul_le_of_le_one_left (sq_nonneg _) β.le_one)
  refine squeeze_zero (fun n => integral_nonneg fun z => sq_nonneg _) (fun n => ?_) hst
  have hK2 := Kb_uniq h.hz (half_pos hd)
  have hsub1 : Kb za (δ/2) ⊆ Kb za R := fun z hz => ⟨Metric.closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have hsub2 : Kb za (δ/2) ⊆ Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (δ/2) := by
    intro z hz
    refine ⟨(h.sub (by linarith : δ/2 < δ) hz).1, ?_⟩
    have h2 := hz.1
    rw [mem_closedBall_iff_norm, Prod.norm_def, max_le_iff] at h2
    exact mem_closedBall_iff_norm.mpr h2.2
  have hsub3 : Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (δ/2) ⊆ Dm (la za R) (lb za R) (Metric.ball 0 δ) za.2 := by
    rintro z ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    change z.2 - za.2 ∈ Metric.ball 0 δ
    rw [mem_ball_zero_iff]; exact (mem_closedBall_iff_norm.mp h2).trans_lt (by linarith)
  have hsub4 : Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (δ/2) ⊆ Kb za R := box_sub hR (by linarith)
  have hG : ContinuousOn (fun z => pd (Kb za R) q (W n) z - Jt h.hab za.2 (h.dc q) z) (Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (δ/2)) :=
    ((pd_smooth (Kb_uniq h.hz hR) q (h.hW n)).continuousOn.mono hsub4).sub
      (((h.dcB 0 q).joint hO za.2).continuousOn.mono hsub3)
  have hcomp : IsCompact (Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (δ/2)) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have e1 : ∫ z in Kb za (δ/2), (pd (Kb za (δ/2)) q (W n) z - pd (Kb za (δ/2)) q h.U z) ^ 2 =
      ∫ z in Kb za (δ/2), (pd (Kb za R) q (W n) z - Jt h.hab za.2 (h.dc q) z) ^ 2 := by
    apply setIntegral_congr_fun (Kb_compact _ _).measurableSet
    intro z hz
    simp only
    rw [pd_mono hsub1 hK2 q (h.hW n) hz, h.U_pd (half_pos hd) (by linarith) q hz]; rfl
  have e2 : ∫ z in Kb za (δ/2), (pd (Kb za R) q (W n) z - Jt h.hab za.2 (h.dc q) z) ^ 2 ≤
      ∫ z in Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (δ/2), (pd (Kb za R) q (W n) z - Jt h.hab za.2 (h.dc q) z) ^ 2 :=
    setIntegral_mono_set ((hG.pow 2).integrableOn_compact hcomp) (ae_of_all _ fun z => sq_nonneg _) hsub2.eventuallyLE
  have e3 : ∫ z in Icc (la za R) (lb za R) ×ˢ Metric.closedBall za.2 (δ/2), (pd (Kb za R) q (W n) z - Jt h.hab za.2 (h.dc q) z) ^ 2 =
      ∫ s in Metric.closedBall (0 : Fin k → ℝ) (δ/2), β s * ‖sl za R q (W n) s - u q s‖ ^ 2 := by
    rw [fubS za.2 (G := fun z => (pd (Kb za R) q (W n) z - Jt h.hab za.2 (h.dc q) z) ^ 2) (hG.pow 2)]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro s hs
    have hs1 : s ∈ Metric.ball (0 : Fin k → ℝ) δ := Metric.closedBall_subset_ball (by linarith) hs
    have hb1 : β s = 1 := β.one_of_mem_closedBall hs
    simp only
    rw [hb1, one_mul, ← h.dc_tL q hs1, sl_sub_norm h.hz hR q (h.hW n) (h.nR hs1)]
    congr 1; ext x
    simp [Jt]
  rw [e1]
  refine e2.trans ?_
  rw [e3]
  refine setIntegral_le_integral ?_ (ae_of_all _ fun s => mul_nonneg β.nonneg (sq_nonneg _))
  have hs : ContDiffOn ℝ ∞ (fun s => sl za R q (W n) s - u q s) (Metric.ball 0 δ) := ((h.wl q).sn n).sub (h.wl q).s
  refine (pair_int hO hs (TC.smul' hO hβ hs)).congr (ae_of_all _ fun s => ?_)
  simp only [inner_smul_right, real_inner_self_eq_norm_sq]

/- LOCAL regularity up to the boundary -/
set_option maxHeartbeats 400000 in
theorem LOCAL (hk : 0 < k) (hz : 0 ≤ za.1) (hR : 0 < R)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (Kb za R)) (hc : 0 < c)
    (hel : ∀ z ∈ Kb za R, ∀ ξ : Fin (k+1) → ℝ, c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j z * ξ j * ξ i)
    (hW : ∀ n, ContDiffOn ℝ ∞ (W n) (Kb za R))
    (hWb : ∀ n, ∀ z ∈ Kb za R, z.1 = 0 → W n z = W 0 z)
    (hWc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ‖JJ za R (W n) - JJ za R (W m)‖ ^ 2 ≤ ε)
    (hWe : ∀ w, Vloc za R w → Tendsto (fun n => ∫ z in Kb za R, bf (Kb za R) A (W n) w z) atTop (𝓝 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ U : XX k → ℝ, ContDiffOn ℝ ∞ U (Kb za ρ) ∧ (∀ z ∈ Kb za ρ, z.1 = 0 → U z = W 0 z) ∧
      ∀ q, Tendsto (fun n => ∫ z in Kb za ρ, (pd (Kb za ρ) q (W n) z - pd (Kb za ρ) q U z) ^ 2) atTop (𝓝 0) := by
  have hcau : CauchySeq (fun n => JJ za R (W n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hWc ((ε/2)^2) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have := abs_le_of_sq_le_sq (hN n hn m hm) (by positivity)
    rw [abs_of_nonneg (norm_nonneg _)] at this
    linarith
  obtain ⟨U0, hU0⟩ := cauchySeq_tendsto_of_complete hcau
  obtain ⟨δ, h1, h2, u, h3, h4⟩ := Rep hk hz hR hA hc hel hW hWb hU0 hWe
  have h : LD za R δ c A W u := ⟨hz, hR, hA, hc, hel, hW, hWb, hWc, hWe, h1, h2, fun q =>
    ⟨fun n => (sl_smooth hz hR q (hW n)).mono (Metric.ball_subset_ball (by linarith)), h3 q, h4 q⟩⟩
  exact ⟨δ/2, half_pos h1, by linarith, h.U, h.U_smooth (by linarith), fun z hz h0 => h.U_bd (by linarith) hz h0, h.conv⟩

end LDc
end DN
end

-- part 20
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric)

section Io
variable (k : ℕ)

/- coordinates as a linear equivalence -/
set_option maxHeartbeats 400000 in
noncomputable def io : XX k ≃L[ℝ] E k :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun z => WithLp.toLp 2 (Fin.cons z.1 z.2 : Fin (k+1) → ℝ)
    invFun := fun x => (x 0, fun j => x j.succ)
    map_add' := by
      intro x y; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    map_smul' := by
      intro c x; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    left_inv := by intro z; ext <;> simp
    right_inv := by
      intro x; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

variable {k}
set_option maxHeartbeats 400000 in
@[simp] lemma io_zero (z : XX k) : io k z 0 = z.1 := rfl
@[simp] lemma io_succ (z : XX k) (j : Fin k) : io k z j.succ = z.2 j := rfl
lemma io_symm_fst (x : E k) : ((io k).symm x).1 = x 0 := rfl

set_option maxHeartbeats 400000 in
lemma io_ee (i : Fin (k+1)) : io k (ee i) = EuclideanSpace.single i 1 := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [Pi.single_apply]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Pi.single_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    · simp [Pi.single_apply]

set_option maxHeartbeats 400000 in
lemma io_mp : MeasurePreserving (io k) volume volume := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k+1))).symm
  have h3 := h2.comp h1
  have e : ⇑(io k) = ⇑(MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.symm ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun x : Fin (k+1) => ℝ) 0).symm := by
    funext z; ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [e]; exact h3

end Io

section Geo
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
lemma chartMetric_smooth (g : MetricTensor (k := k) (M := M)) (p : M) (i j : Fin (k+1)) :
    ContDiffOn ℝ ∞ (fun z => chartMetric g p z i j) (extChartAt (𝓡∂ (k+1)) p).target := by
  have hs := contMDiffOn_extChartAt_symm (I := 𝓡∂ (k+1)) (n := ∞) p
  have hu : UniqueMDiffOn (𝓡 (k+1)) (extChartAt (𝓡∂ (k+1)) p).target := (uniqueDiffOn_extChartAt_target p).uniqueMDiffOn
  have ht := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  have hv : ∀ v : E k, ContMDiffOn (𝓡 (k+1)) ((𝓡∂ (k+1)).prod (𝓡 (k+1))) ∞
      (fun z => TotalSpace.mk' (E k) (E := fun x => TangentSpace (𝓡∂ (k+1)) x) ((extChartAt (𝓡∂ (k+1)) p).symm z)
        (mfderivWithin (𝓡 (k+1)) (𝓡∂ (k+1)) (extChartAt (𝓡∂ (k+1)) p).symm (extChartAt (𝓡∂ (k+1)) p).target z v))
      (extChartAt (𝓡∂ (k+1)) p).target := by
    intro v
    have h1 : ContMDiffOn (𝓡 (k+1)) (𝓡 (k+1)).tangent ∞ (fun z : E k => (⟨z, v⟩ : TangentBundle (𝓡 (k+1)) (E k))) (extChartAt (𝓡∂ (k+1)) p).target :=
      contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const
    exact ht.comp h1 (fun z hz => hz)
  have hg := g.contMDiff.comp_contMDiffOn hs
  have h2 := hg.clm_bundle_apply₂ (F₁ := E k) (F₂ := E k) (F₃ := ℝ) (E₃ := fun _ => ℝ) (hv (EuclideanSpace.single i 1)) (hv (EuclideanSpace.single j 1))
  intro z hz
  have h3 := (contMDiffWithinAt_totalSpace.mp (h2 z hz)).2
  exact h3.contDiffWithinAt

end Geo
end DN
end

-- part 21
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric)

section Geo2
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
lemma clm_sumE {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (D : E k →L[ℝ] F) (x : Fin (k+1) → ℝ) :
    D (∑ i, x i • (EuclideanSpace.single i 1 : E k)) = ∑ i, x i • D (EuclideanSpace.single i 1) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul D _ _

set_option maxHeartbeats 400000 in
lemma chartMetric_posDef (g : MetricTensor (k := k) (M := M)) (p : M) {y : E k} (hy : y ∈ (extChartAt (𝓡∂ (k+1)) p).target) :
    (chartMetric g p y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact g.symm _ _ _
  · intro x hx
    set D := mfderivWithin (𝓡 (k+1)) (𝓡∂ (k+1)) (extChartAt (𝓡∂ (k+1)) p).symm (extChartAt (𝓡∂ (k+1)) p).target y with hD
    have hinv : D.IsInvertible := by
      have h1 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡∂ (k+1)) hy
      have h2 : D = mfderivWithin (𝓡 (k+1)) (𝓡∂ (k+1)) (extChartAt (𝓡∂ (k+1)) p).symm (range (𝓡∂ (k+1))) y := by
        rw [hD]
        apply mfderivWithin_congr_set
        have h3 := OpenPartialHomeomorph.extend_target_eventuallyEq (I := 𝓡∂ (k+1)) (chartAt (EuclideanHalfSpace (k+1)) p)
          (y := (extChartAt (𝓡∂ (k+1)) p).symm y) (by
            have := (extChartAt (𝓡∂ (k+1)) p).map_target hy
            rwa [extChartAt_source] at this)
        have h4 : (extChartAt (𝓡∂ (k+1)) p) ((extChartAt (𝓡∂ (k+1)) p).symm y) = y := (extChartAt (𝓡∂ (k+1)) p).right_inv hy
        change (extChartAt (𝓡∂ (k+1)) p).target =ᶠ[𝓝 ((extChartAt (𝓡∂ (k+1)) p) ((extChartAt (𝓡∂ (k+1)) p).symm y))] range (𝓡∂ (k+1)) at h3
        rwa [h4] at h3
      rw [h2]; exact h1
    let v : E k := WithLp.toLp 2 x
    have hv : v ≠ 0 := by
      intro h; apply hx; ext i
      have := congrArg (fun w : E k => w i) h
      simpa [v] using this
    have hDv : D v ≠ 0 := by
      intro h
      obtain ⟨e, he⟩ := hinv
      rw [← he] at h
      exact hv (e.map_eq_zero_iff.mp h)
    have h5 : v = ∑ i, x i • (EuclideanSpace.single i 1 : E k) := by
      ext j; simp [v, Finset.sum_apply, Pi.single_apply]
    have h6 := g.pos _ (D v) hDv
    have h7 : g.inner ((extChartAt (𝓡∂ (k+1)) p).symm y) (D v) (D v) = star x ⬝ᵥ (chartMetric g p y).mulVec x := by
      have h8 : D v = ∑ i, x i • D (EuclideanSpace.single i 1) := by
        rw [h5]; exact clm_sumE (F := TangentSpace (𝓡∂ (k+1)) ((extChartAt (𝓡∂ (k+1)) p).symm y)) D x
      rw [h8]
      simp only [dotProduct, Matrix.mulVec, star_trivial, map_sum, ContinuousLinearMap.sum_apply, map_smul,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [chartMetric]
      rw [← hD]; ring
    rwa [h7] at h6

set_option maxHeartbeats 400000 in
lemma tau_smooth {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source) :
    ContDiffWithinAt ℝ ∞ ((extChartAt (𝓡∂ (k+1)) p') ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (extChartAt (𝓡∂ (k+1)) p).target
      (extChartAt (𝓡∂ (k+1)) p q) := by
  have h1 := contMDiffOn_extChartAt_symm (I := 𝓡∂ (k+1)) (n := ∞) p _ ((extChartAt (𝓡∂ (k+1)) p).map_source hq)
  have h2 : ContMDiffAt (𝓡∂ (k+1)) (𝓡 (k+1)) ∞ (extChartAt (𝓡∂ (k+1)) p') ((extChartAt (𝓡∂ (k+1)) p).symm (extChartAt (𝓡∂ (k+1)) p q)) := by
    rw [(extChartAt (𝓡∂ (k+1)) p).left_inv hq]
    exact contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hq')
  exact (h2.comp_contMDiffWithinAt _ h1).contDiffWithinAt

set_option maxHeartbeats 400000 in
lemma source_pre {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source) :
    ∀ᶠ y in 𝓝[(extChartAt (𝓡∂ (k+1)) p).target] (extChartAt (𝓡∂ (k+1)) p q), (extChartAt (𝓡∂ (k+1)) p).symm y ∈ (extChartAt (𝓡∂ (k+1)) p').source := by
  have h1 := continuousOn_extChartAt_symm (I := 𝓡∂ (k+1)) p _ ((extChartAt (𝓡∂ (k+1)) p).map_source hq)
  apply h1
  rw [(extChartAt (𝓡∂ (k+1)) p).left_inv hq]
  exact (isOpen_extChartAt_source p').mem_nhds hq'

set_option maxHeartbeats 400000 in
lemma bd_iff {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) :
    q ∈ (𝓡∂ (k+1)).boundary M ↔ (extChartAt (𝓡∂ (k+1)) p q) 0 = 0 := by
  have hq2 : q ∈ (chartAt (EuclideanHalfSpace (k+1)) p).source := by rwa [extChartAt_source] at hq
  have h1 := ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ (k+1)) (n := ∞) (by simp) (chart_mem_atlas (EuclideanHalfSpace (k+1)) p) hq2
  have h3 := OpenPartialHomeomorph.extend_target_eventuallyEq (I := 𝓡∂ (k+1)) (chartAt (EuclideanHalfSpace (k+1)) p) hq2
  have h4 : (𝓡∂ (k+1)).IsInteriorPoint q ↔ 0 < (extChartAt (𝓡∂ (k+1)) p q) 0 := by
    have h3' := Filter.eventuallyEq_set.mp h3
    have h6 : (𝓡∂ (k+1)).IsInteriorPoint q ↔ (extChartAt (𝓡∂ (k+1)) p q) ∈ interior (range (𝓡∂ (k+1))) := by
      rw [h1, mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
      constructor
      · intro h; filter_upwards [h3', h] with x a b using a.mp b
      · intro h; filter_upwards [h3', h] with x a b using a.mpr b
    rw [h6, interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  have h5 : 0 ≤ (extChartAt (𝓡∂ (k+1)) p q) 0 := ((chartAt (EuclideanHalfSpace (k+1)) p) q).2
  change (𝓡∂ (k+1)).IsBoundaryPoint q ↔ _
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, h4]
  constructor
  · intro h; exact h.ne'
  · intro h; exact lt_of_le_of_ne h5 (Ne.symm h)

end Geo2
end DN
end

-- part 22
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric)

section Geo3
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
noncomputable def Tau (p p' : M) : E k → E k := (extChartAt (𝓡∂ (k+1)) p') ∘ (extChartAt (𝓡∂ (k+1)) p).symm

set_option maxHeartbeats 400000 in
noncomputable def DTau (p p' q : M) : E k →L[ℝ] E k :=
  fderivWithin ℝ (Tau p p') (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q)

set_option maxHeartbeats 400000 in
noncomputable def Pm (p p' q : M) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun a i => (DTau p p' q (EuclideanSpace.single i 1)) a

set_option maxHeartbeats 400000 in
lemma vec_sum (v : E k) : v = ∑ i, v i • (EuclideanSpace.single i 1 : E k) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

set_option maxHeartbeats 400000 in
lemma DTau_single (p p' q : M) (i) : DTau p p' q (EuclideanSpace.single i 1) = ∑ a, Pm p p' q a i • (EuclideanSpace.single a 1 : E k) :=
  vec_sum _

set_option maxHeartbeats 400000 in
lemma inner_cast (g : MetricTensor (k := k) (M := M)) {a b : M} (h : a = b) (u v : E k) :
    (show ℝ from g.inner a (show TangentSpace (𝓡∂ (k+1)) a from u) (show TangentSpace (𝓡∂ (k+1)) a from v))
      = g.inner b (show TangentSpace (𝓡∂ (k+1)) b from u) (show TangentSpace (𝓡∂ (k+1)) b from v) := by
  subst h; rfl

set_option maxHeartbeats 400000 in
noncomputable def Dc (p : M) (y : E k) : E k →L[ℝ] E k :=
  mfderivWithin (𝓡 (k+1)) (𝓡∂ (k+1)) (extChartAt (𝓡∂ (k+1)) p).symm (extChartAt (𝓡∂ (k+1)) p).target y

set_option maxHeartbeats 400000 in
noncomputable def Gi (g : MetricTensor (k := k) (M := M)) (q : M) : E k →L[ℝ] E k →L[ℝ] ℝ := g.inner q

set_option maxHeartbeats 400000 in
lemma cm_eq (g : MetricTensor (k := k) (M := M)) (p : M) (y : E k) (i j) :
    chartMetric g p y i j = Gi g ((extChartAt (𝓡∂ (k+1)) p).symm y) (Dc p y (EuclideanSpace.single i 1)) (Dc p y (EuclideanSpace.single j 1)) := rfl

set_option maxHeartbeats 400000 in
lemma tau_ev {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source) :
    ∀ᶠ y in 𝓝[(extChartAt (𝓡∂ (k+1)) p).target] (extChartAt (𝓡∂ (k+1)) p q),
      (extChartAt (𝓡∂ (k+1)) p').symm (Tau p p' y) = (extChartAt (𝓡∂ (k+1)) p).symm y := by
  filter_upwards [source_pre hq hq'] with y hy
  exact (extChartAt (𝓡∂ (k+1)) p').left_inv hy

set_option maxHeartbeats 400000 in
lemma tau_at {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) :
    Tau p p' (extChartAt (𝓡∂ (k+1)) p q) = extChartAt (𝓡∂ (k+1)) p' q := by
  simp only [Tau, Function.comp]; rw [(extChartAt (𝓡∂ (k+1)) p).left_inv hq]

set_option maxHeartbeats 400000 in
lemma tau_pre {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source) :
    (Tau p p') ⁻¹' (extChartAt (𝓡∂ (k+1)) p').target ∈ 𝓝[(extChartAt (𝓡∂ (k+1)) p).target] (extChartAt (𝓡∂ (k+1)) p q) := by
  filter_upwards [source_pre hq hq'] with y hy
  exact (extChartAt (𝓡∂ (k+1)) p').map_source hy

set_option maxHeartbeats 400000 in
lemma chg_df {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source)
    {f : M → ℝ} (hf : DifferentiableWithinAt ℝ (f ∘ (extChartAt (𝓡∂ (k+1)) p').symm) (extChartAt (𝓡∂ (k+1)) p').target (extChartAt (𝓡∂ (k+1)) p' q)) (i) :
    fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q) (EuclideanSpace.single i 1)
      = ∑ a, Pm p p' q a i * fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ (k+1)) p').symm) (extChartAt (𝓡∂ (k+1)) p').target (extChartAt (𝓡∂ (k+1)) p' q) (EuclideanSpace.single a 1) := by
  have hu := uniqueDiffOn_extChartAt_target (I := 𝓡∂ (k+1)) p _ ((extChartAt (𝓡∂ (k+1)) p).map_source hq)
  have h1 : DifferentiableWithinAt ℝ (Tau p p') (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q) :=
    (tau_smooth hq hq').differentiableWithinAt (by simp)
  have h2 : HasFDerivWithinAt (f ∘ (extChartAt (𝓡∂ (k+1)) p').symm) (fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ (k+1)) p').symm) (extChartAt (𝓡∂ (k+1)) p').target (extChartAt (𝓡∂ (k+1)) p' q))
      (extChartAt (𝓡∂ (k+1)) p').target (Tau p p' (extChartAt (𝓡∂ (k+1)) p q)) := by
    rw [tau_at hq]; exact hf.hasFDerivWithinAt
  have h3 := h2.comp_of_tendsto _ h1.hasFDerivWithinAt (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1.continuousWithinAt (tau_pre hq hq'))
  have e1 : (f ∘ (extChartAt (𝓡∂ (k+1)) p).symm) =ᶠ[𝓝[(extChartAt (𝓡∂ (k+1)) p).target] (extChartAt (𝓡∂ (k+1)) p q)] ((f ∘ (extChartAt (𝓡∂ (k+1)) p').symm) ∘ Tau p p') := by
    filter_upwards [tau_ev hq hq'] with y hy
    simp only [Function.comp]; rw [hy]
  have e2 : (f ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (extChartAt (𝓡∂ (k+1)) p q) = ((f ∘ (extChartAt (𝓡∂ (k+1)) p').symm) ∘ Tau p p') (extChartAt (𝓡∂ (k+1)) p q) := by
    simp only [Function.comp]; rw [tau_at hq, (extChartAt (𝓡∂ (k+1)) p).left_inv hq, (extChartAt (𝓡∂ (k+1)) p').left_inv hq']
  have h4 := h3.congr_of_eventuallyEq e1 e2
  rw [h4.fderivWithin hu]
  change (fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ (k+1)) p').symm) (extChartAt (𝓡∂ (k+1)) p').target (extChartAt (𝓡∂ (k+1)) p' q)) (DTau p p' q (EuclideanSpace.single i 1)) = _
  rw [DTau_single, map_sum]
  simp

set_option maxHeartbeats 400000 in
lemma chg_Dc {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source) (v : E k) :
    Dc p (extChartAt (𝓡∂ (k+1)) p q) v = Dc p' (extChartAt (𝓡∂ (k+1)) p' q) (DTau p p' q v) := by
  have hu := uniqueDiffOn_extChartAt_target (I := 𝓡∂ (k+1)) p _ ((extChartAt (𝓡∂ (k+1)) p).map_source hq)
  have h1 : DifferentiableWithinAt ℝ (Tau p p') (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q) :=
    (tau_smooth hq hq').differentiableWithinAt (by simp)
  have hg : MDifferentiableWithinAt (𝓡 (k+1)) (𝓡∂ (k+1)) (extChartAt (𝓡∂ (k+1)) p').symm (extChartAt (𝓡∂ (k+1)) p').target (extChartAt (𝓡∂ (k+1)) p' q) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ (k+1)) (n := ∞) p' _ ((extChartAt (𝓡∂ (k+1)) p').map_source hq')).mdifferentiableWithinAt (by simp)
  have h3 := mfderivWithin_comp_of_preimage_mem_nhdsWithin_of_eq (x := extChartAt (𝓡∂ (k+1)) p q) hg h1.mdifferentiableWithinAt (tau_pre hq hq') hu.uniqueMDiffWithinAt (tau_at hq)
  have h4 : Dc p (extChartAt (𝓡∂ (k+1)) p q)
      = (show E k →L[ℝ] E k from mfderivWithin (𝓡 (k+1)) (𝓡∂ (k+1)) ((extChartAt (𝓡∂ (k+1)) p').symm ∘ Tau p p') (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q)) := by
    have e1 : (extChartAt (𝓡∂ (k+1)) p).symm =ᶠ[𝓝[(extChartAt (𝓡∂ (k+1)) p).target] (extChartAt (𝓡∂ (k+1)) p q)] ((extChartAt (𝓡∂ (k+1)) p').symm ∘ Tau p p') := by
      filter_upwards [tau_ev hq hq'] with y hy
      exact hy.symm
    exact e1.mfderivWithin_eq_of_mem ((extChartAt (𝓡∂ (k+1)) p).map_source hq)
  rw [h4]
  have h5 : (show E k →L[ℝ] E k from mfderivWithin (𝓡 (k+1)) (𝓡∂ (k+1)) ((extChartAt (𝓡∂ (k+1)) p').symm ∘ Tau p p') (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q))
     = (Dc p' (extChartAt (𝓡∂ (k+1)) p' q)).comp (show E k →L[ℝ] E k from mfderivWithin (𝓡 (k+1)) (𝓡 (k+1)) (Tau p p') (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q)) := h3
  rw [h5, mfderivWithin_eq_fderivWithin]
  rfl

set_option maxHeartbeats 400000 in
lemma chg_metric {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source)
    (g : MetricTensor (k := k) (M := M)) :
    chartMetric g p (extChartAt (𝓡∂ (k+1)) p q) = (Pm p p' q)ᵀ * chartMetric g p' (extChartAt (𝓡∂ (k+1)) p' q) * Pm p p' q := by
  ext i j
  rw [cm_eq, chg_Dc hq hq', chg_Dc hq hq', DTau_single, DTau_single, (extChartAt (𝓡∂ (k+1)) p).left_inv hq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cm_eq, map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_mul,
    (extChartAt (𝓡∂ (k+1)) p').left_inv hq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

set_option maxHeartbeats 400000 in
lemma chg_det {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source)
    (g : MetricTensor (k := k) (M := M)) : (Pm (k := k) p p' q).det ≠ 0 := by
  have h1 := (chartMetric_posDef g p ((extChartAt (𝓡∂ (k+1)) p).map_source hq)).det_pos
  rw [chg_metric hq hq', Matrix.det_mul] at h1
  intro h; rw [h] at h1; simp at h1

set_option maxHeartbeats 400000 in
lemma rg_eq : range (𝓡∂ (k+1)) = {y : E k | 0 ≤ y 0} := range_euclideanHalfSpace (k+1)

set_option maxHeartbeats 400000 in
lemma tgt_nhds (p : M) {q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) :
    ∀ᶠ y in 𝓝 (extChartAt (𝓡∂ (k+1)) p q), y ∈ (extChartAt (𝓡∂ (k+1)) p).target ↔ 0 ≤ y 0 := by
  have hq2 : q ∈ (chartAt (EuclideanHalfSpace (k+1)) p).source := by rwa [extChartAt_source] at hq
  have h3 := Filter.eventuallyEq_set.mp (OpenPartialHomeomorph.extend_target_eventuallyEq (I := 𝓡∂ (k+1)) (chartAt (EuclideanHalfSpace (k+1)) p) hq2)
  filter_upwards [h3] with y hy
  rw [rg_eq] at hy
  exact hy

set_option maxHeartbeats 400000 in
lemma tgt_nonneg (p : M) {y : E k} (hy : y ∈ (extChartAt (𝓡∂ (k+1)) p).target) : 0 ≤ y 0 := by
  have h := (extChartAt_target_subset_range (I := 𝓡∂ (k+1)) p) hy
  rw [rg_eq] at h
  exact h

set_option maxHeartbeats 400000 in
lemma cone_tan {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) {v : E k} (hv : v 0 = 0) :
    v ∈ posTangentConeAt (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q) := by
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  have h1 : Tendsto (fun t : ℝ => (extChartAt (𝓡∂ (k+1)) p q) + t • v) (𝓝[>] 0) (𝓝 (extChartAt (𝓡∂ (k+1)) p q)) := by
    have : Continuous (fun t : ℝ => (extChartAt (𝓡∂ (k+1)) p q) + t • v) := by fun_prop
    have h2 := this.tendsto 0
    simp only [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (tgt_nhds p hq)] with t ht
  rw [ht]
  have := tgt_nonneg p ((extChartAt (𝓡∂ (k+1)) p).map_source hq)
  simpa [hv] using this

set_option maxHeartbeats 400000 in
lemma chg_bd {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source)
    (hb : q ∈ (𝓡∂ (k+1)).boundary M) (j : Fin k) : Pm p p' q 0 j.succ = 0 := by
  have h1 : DifferentiableWithinAt ℝ (Tau p p') (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q) :=
    (tau_smooth hq hq').differentiableWithinAt (by simp)
  let pr : E k →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h2 : HasFDerivWithinAt (fun y => (Tau p p' y) 0) (pr.comp (DTau p p' q)) (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q) :=
    pr.hasFDerivAt.comp_hasFDerivWithinAt _ h1.hasFDerivWithinAt
  have h3 : IsLocalMinOn (fun y => (Tau p p' y) 0) (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q) := by
    filter_upwards [tau_pre hq hq'] with y hy
    rw [tau_at hq, (bd_iff hq').mp hb]
    exact tgt_nonneg p' hy
  have h4 := h3.hasFDerivWithinAt_nonneg h2 (cone_tan hq (v := EuclideanSpace.single j.succ 1) (by simp))
  have h5 := h3.hasFDerivWithinAt_nonneg h2 (cone_tan hq (v := -EuclideanSpace.single j.succ 1) (by simp))
  rw [map_neg] at h5
  have h6 : (pr.comp (DTau p p' q)) (EuclideanSpace.single j.succ 1) = Pm p p' q 0 j.succ := rfl
  rw [h6] at h4 h5
  linarith

end Geo3
end DN
end

-- part 23
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric)

section Alg
variable {n : Type*} [Fintype n] [DecidableEq n]

set_option maxHeartbeats 400000 in
lemma quad_mv (A : Matrix n n ℝ) (α β : n → ℝ) : ∑ i, ∑ j, A i j * α i * β j = α ⬝ᵥ (A *ᵥ β) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 400000 in
lemma quad_inv {P G : Matrix n n ℝ} (hP : P.det ≠ 0) (α β : n → ℝ) :
    (Pᵀ *ᵥ α) ⬝ᵥ ((Pᵀ * G * P)⁻¹ *ᵥ (Pᵀ *ᵥ β)) = α ⬝ᵥ (G⁻¹ *ᵥ β) := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hu' : IsUnit (Pᵀ).det := by rw [Matrix.det_transpose]; exact hu
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
end Alg

section Geo4
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
noncomputable def dd (p : M) (f : M → ℝ) (q : M) (i : Fin (k+1)) : ℝ :=
  fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (extChartAt (𝓡∂ (k+1)) p).target (extChartAt (𝓡∂ (k+1)) p q) (EuclideanSpace.single i 1)

set_option maxHeartbeats 400000 in
noncomputable def Gm (g : MetricTensor (k := k) (M := M)) (p q : M) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  chartMetric g p (extChartAt (𝓡∂ (k+1)) p q)

set_option maxHeartbeats 400000 in
lemma Gm_pd (g : MetricTensor (k := k) (M := M)) {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) : (Gm g p q).PosDef :=
  chartMetric_posDef g p ((extChartAt (𝓡∂ (k+1)) p).map_source hq)

set_option maxHeartbeats 400000 in
lemma sm_chart {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (p : M) :
    ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (extChartAt (𝓡∂ (k+1)) p).target := by
  have h1 := contMDiffOn_extChartAt_symm (I := 𝓡∂ (k+1)) (n := ∞) p
  exact (hf.comp_contMDiffOn h1).contDiffOn

set_option maxHeartbeats 400000 in
lemma dual_inv (g : MetricTensor (k := k) (M := M)) {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source)
    {f h : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hh : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h) :
    dualMetric g f h q = ∑ i, ∑ j, (Gm g p q)⁻¹ i j * dd p f q i * dd p h q j := by
  have hqq := mem_extChartAt_source (I := 𝓡∂ (k+1)) q
  have e0 : dualMetric g f h q = ∑ i, ∑ j, (Gm g q q)⁻¹ i j * dd q f q i * dd q h q j := rfl
  have key : ∀ {f : M → ℝ}, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f → dd (k := k) q f q = (Pm (k := k) q p q)ᵀ *ᵥ dd (k := k) p f q := by
    intro f hf
    ext i
    have := chg_df hqq hq ((sm_chart hf p).differentiableOn (by simp) _ ((extChartAt (𝓡∂ (k+1)) p).map_source hq)) i
    simpa [Matrix.mulVec, dotProduct, dd, Matrix.transpose_apply] using this
  rw [e0, quad_mv, quad_mv, key hf, key hh]
  have h1 : Gm g q q = (Pm q p q)ᵀ * Gm g p q * Pm q p q := chg_metric hqq hq g
  rw [h1]
  exact quad_inv (chg_det hqq hq g) _ _

set_option maxHeartbeats 400000 in
lemma vol_eq (g : MetricTensor (k := k) (M := M)) {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source) :
    volumeDensity g p (extChartAt (𝓡∂ (k+1)) p q) = |(Pm (k := k) p p' q).det| * volumeDensity g p' (extChartAt (𝓡∂ (k+1)) p' q) := by
  unfold volumeDensity
  rw [chg_metric hq hq', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; ring

set_option maxHeartbeats 400000 in
lemma vol_pos (g : MetricTensor (k := k) (M := M)) {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) :
    0 < volumeDensity g p (extChartAt (𝓡∂ (k+1)) p q) := Real.sqrt_pos.mpr (Gm_pd g hq).det_pos

set_option maxHeartbeats 400000 in
lemma vol_ratio (g g₀ : MetricTensor (k := k) (M := M)) {p p' q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source) :
    volumeDensity g p (extChartAt (𝓡∂ (k+1)) p q) / volumeDensity g₀ p (extChartAt (𝓡∂ (k+1)) p q)
     = volumeDensity g p' (extChartAt (𝓡∂ (k+1)) p' q) / volumeDensity g₀ p' (extChartAt (𝓡∂ (k+1)) p' q) := by
  rw [vol_eq g hq hq', vol_eq g₀ hq hq']
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr (chg_det hq hq' g))

set_option maxHeartbeats 400000 in
lemma sub_mul {P G : Matrix (Fin (k+1)) (Fin (k+1)) ℝ} (hP : ∀ j : Fin k, P 0 j.succ = 0) :
    (Pᵀ * G * P).submatrix Fin.succ Fin.succ = (P.submatrix Fin.succ Fin.succ)ᵀ * (G.submatrix Fin.succ Fin.succ) * (P.submatrix Fin.succ Fin.succ) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_succ, hP, Matrix.transpose_apply]

set_option maxHeartbeats 400000 in
lemma bsub_pos (g : MetricTensor (k := k) (M := M)) {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) :
    0 < ((Gm g p q).submatrix Fin.succ Fin.succ).det :=
  ((Gm_pd g hq).submatrix (Fin.succ_injective _)).det_pos

set_option maxHeartbeats 400000 in
lemma bd_ratio (g g₀ : MetricTensor (k := k) (M := M)) {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hb : q ∈ (𝓡∂ (k+1)).boundary M) :
    boundaryDensity g₀ q / boundaryDensity g q = Real.sqrt (((Gm g₀ p q).submatrix Fin.succ Fin.succ).det / ((Gm g p q).submatrix Fin.succ Fin.succ).det) := by
  have hqq := mem_extChartAt_source (I := 𝓡∂ (k+1)) q
  have e : ∀ g : MetricTensor (k := k) (M := M), boundaryDensity g q = Real.sqrt ((Gm g q q).submatrix Fin.succ Fin.succ).det := fun g => rfl
  have h1 : ∀ g : MetricTensor (k := k) (M := M), ((Gm g q q).submatrix Fin.succ Fin.succ).det =
      ((Pm (k := k) q p q).submatrix Fin.succ Fin.succ).det ^ 2 * ((Gm g p q).submatrix Fin.succ Fin.succ).det := by
    intro g
    have h2 : Gm g q q = (Pm q p q)ᵀ * Gm g p q * Pm q p q := chg_metric hqq hq g
    rw [h2, sub_mul (chg_bd hqq hq hb), Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have h3 : ((Pm (k := k) q p q).submatrix Fin.succ Fin.succ).det ≠ 0 := by
    intro h; have := bsub_pos g hqq; rw [h1, h] at this; simp at this
  rw [e, e, ← Real.sqrt_div (bsub_pos g₀ hqq).le, h1 g, h1 g₀, mul_div_mul_left _ _ (pow_ne_zero 2 h3)]

end Geo4
end DN
end

-- part 24
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric)

section Geo5
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
def Ta (p : M) : Set (XX k) := io k ⁻¹' (extChartAt (𝓡∂ (k+1)) p).target
set_option maxHeartbeats 400000 in
noncomputable def ps (p : M) (z : XX k) : M := (extChartAt (𝓡∂ (k+1)) p).symm (io k z)
set_option maxHeartbeats 400000 in
noncomputable def ph (p q : M) : XX k := (io k).symm (extChartAt (𝓡∂ (k+1)) p q)

set_option maxHeartbeats 400000 in
lemma ps_ph {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) : ps p (ph (k := k) p q) = q := by
  unfold ps ph; rw [(io k).apply_symm_apply, (extChartAt (𝓡∂ (k+1)) p).left_inv hq]
set_option maxHeartbeats 400000 in
lemma io_ph (p q : M) : io k (ph p q) = extChartAt (𝓡∂ (k+1)) p q := by simp [ph]
set_option maxHeartbeats 400000 in
lemma c_ps {p : M} {z : XX k} (hz : z ∈ Ta p) : extChartAt (𝓡∂ (k+1)) p (ps p z) = io k z := (extChartAt (𝓡∂ (k+1)) p).right_inv hz
set_option maxHeartbeats 400000 in
lemma ph_ps {p : M} {z : XX k} (hz : z ∈ Ta p) : ph p (ps p z) = z := by
  unfold ph; rw [c_ps hz]; exact (io k).symm_apply_apply z
set_option maxHeartbeats 400000 in
lemma ps_mem {p : M} {z : XX k} (hz : z ∈ Ta p) : ps p z ∈ (extChartAt (𝓡∂ (k+1)) p).source := (extChartAt (𝓡∂ (k+1)) p).map_target hz
set_option maxHeartbeats 400000 in
lemma ph_mem {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) : ph (k := k) p q ∈ Ta p := by
  simp only [Ta, mem_preimage, io_ph]; exact (extChartAt (𝓡∂ (k+1)) p).map_source hq
set_option maxHeartbeats 400000 in
lemma ph_fst (p q : M) : (ph (k := k) p q).1 = (extChartAt (𝓡∂ (k+1)) p q) 0 := io_symm_fst _
set_option maxHeartbeats 400000 in
lemma ph_nonneg {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) : 0 ≤ (ph (k := k) p q).1 := by
  rw [ph_fst]; exact tgt_nonneg p ((extChartAt (𝓡∂ (k+1)) p).map_source hq)
set_option maxHeartbeats 400000 in
lemma io_fst (z : XX k) : (io k z) 0 = z.1 := by simp
set_option maxHeartbeats 400000 in
lemma Ta_nonneg {p : M} {z : XX k} (hz : z ∈ Ta p) : 0 ≤ z.1 := by
  rw [← io_fst]; exact tgt_nonneg p hz

set_option maxHeartbeats 400000 in
lemma Ta_nhds {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) :
    ∀ᶠ z in 𝓝 (ph (k := k) p q), z ∈ Ta p ↔ 0 ≤ z.1 := by
  have h1 : Tendsto (io k) (𝓝 (ph p q)) (𝓝 (extChartAt (𝓡∂ (k+1)) p q)) := by
    have := (io k).continuous.tendsto (ph p q); rwa [io_ph] at this
  filter_upwards [h1.eventually (tgt_nhds p hq)] with z hz
  rw [io_fst] at hz; exact hz

set_option maxHeartbeats 400000 in
lemma ps_cont (p : M) : ContinuousOn (ps (k := k) p) (Ta p) :=
  (continuousOn_extChartAt_symm (I := 𝓡∂ (k+1)) p).comp (io k).continuous.continuousOn (fun _ h => h)
set_option maxHeartbeats 400000 in
lemma ph_cont (p : M) : ContinuousOn (ph (k := k) p) (extChartAt (𝓡∂ (k+1)) p).source :=
  (io k).symm.continuous.comp_continuousOn (continuousOn_extChartAt p)

set_option maxHeartbeats 400000 in
lemma ps_src {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) : ps p '' K ⊆ (extChartAt (𝓡∂ (k+1)) p).source := by
  rintro _ ⟨z, hz, rfl⟩; exact ps_mem (hK hz)

set_option maxHeartbeats 400000 in
lemma mem_ps {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) {q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) :
    q ∈ ps p '' K ↔ ph p q ∈ K := by
  constructor
  · rintro ⟨z, hz, rfl⟩; rwa [ph_ps (hK hz)]
  · intro h; exact ⟨_, h, ps_ph hq⟩

/- small half balls lie in the chart -/
set_option maxHeartbeats 400000 in
lemma ex_R {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) {S : Set M} (hS : S ∈ 𝓝 q) :
    ∃ R, 0 < R ∧ Kb (ph (k := k) p q) R ⊆ Ta p ∧ ps p '' Kb (ph (k := k) p q) R ⊆ S := by
  have h2 : ∀ᶠ z in 𝓝[Ta p] (ph (k := k) p q), ps p z ∈ S := by
    have := ps_cont p _ (ph_mem hq)
    apply this; rw [ps_ph hq]; exact hS
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.mp ((Ta_nhds hq).and h2)
  have h3 : Kb (ph (k := k) p q) (R/2) ⊆ Ta p := by
    intro z hz
    exact (h (lt_of_le_of_lt hz.1 (by linarith))).1.mpr hz.2
  refine ⟨R/2, by linarith, h3, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (h (lt_of_le_of_lt hz.1 (by linarith))).2 (h3 hz)

/- images of half balls are neighbourhoods -/
set_option maxHeartbeats 400000 in
lemma ps_nhds {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) {z₀ : XX k} {R : ℝ} (hz : dist (ph (k := k) p q) z₀ < R)  :
    ps p '' Kb z₀ R ∈ 𝓝 q := by
  have h1 : ContinuousAt (ph (k := k) p) q := (ph_cont p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hq)
  have h2 := h1.eventually (Metric.isOpen_ball.mem_nhds hz)
  filter_upwards [h2, (isOpen_extChartAt_source (I := 𝓡∂ (k+1)) p).mem_nhds hq] with q' h h'
  exact ⟨ph p q', ⟨le_of_lt h, ph_nonneg h'⟩, ps_ph h'⟩

set_option maxHeartbeats 400000 in
lemma sm_ps {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (p : M) : ContDiffOn ℝ ∞ (fun z => f (ps (k := k) p z)) (Ta p) :=
  (sm_chart hf p).comp (io k).contDiff.contDiffOn (fun _ h => h)

set_option maxHeartbeats 400000 in
lemma pd_dd {f : M → ℝ} {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hU : UniqueDiffOn ℝ K) {z : XX k} (hz : z ∈ K)
    (hf : DifferentiableWithinAt ℝ (f ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (extChartAt (𝓡∂ (k+1)) p).target (io k z)) (i : Fin (k+1)) :
    pd K (some i) (fun z => f (ps p z)) z = dd p f (ps p z) i := by
  have h1 : HasFDerivWithinAt (fun z => f (ps (k := k) p z)) ((fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (extChartAt (𝓡∂ (k+1)) p).target (io k z)).comp (io k : XX k →L[ℝ] E k)) K z :=
    hf.hasFDerivWithinAt.comp z (io k).hasFDerivAt.hasFDerivWithinAt (fun _ h => hK h)
  rw [pd_some, h1.fderivWithin (hU z hz), dd, c_ps (hK hz)]
  simp [io_ee]

set_option maxHeartbeats 400000 in
lemma pd_sm {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hU : UniqueDiffOn ℝ K) {z : XX k} (hz : z ∈ K) (i : Fin (k+1)) :
    pd K (some i) (fun z => f (ps p z)) z = dd p f (ps p z) i :=
  pd_dd hK hU hz ((sm_chart hf p).differentiableOn (by simp) _ (hK hz)) i

set_option maxHeartbeats 400000 in
noncomputable def vd (g : MetricTensor (k := k) (M := M)) (p : M) (z : XX k) : ℝ := volumeDensity g p (io k z)

set_option maxHeartbeats 400000 in
lemma cmz_smooth (g : MetricTensor (k := k) (M := M)) (p : M) (i j) : ContDiffOn ℝ ∞ (fun z : XX k => chartMetric g p (io k z) i j) (Ta p) :=
  (chartMetric_smooth g p i j).comp (io k).contDiff.contDiffOn (fun _ h => h)

set_option maxHeartbeats 400000 in
lemma det_smooth {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F} {G : F → Matrix n n ℝ} (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) S) :
    ContDiffOn ℝ ∞ (fun z => (G z).det) S := by
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  exact (contDiffOn_prod (fun i _ => h _ _)).const_smul _

set_option maxHeartbeats 400000 in
lemma vd_pos (g : MetricTensor (k := k) (M := M)) {p : M} {z : XX k} (hz : z ∈ Ta p) : 0 < vd g p z :=
  Real.sqrt_pos.mpr (chartMetric_posDef g p hz).det_pos

set_option maxHeartbeats 400000 in
lemma vd_smooth (g : MetricTensor (k := k) (M := M)) (p : M) : ContDiffOn ℝ ∞ (vd (k := k) g p) (Ta p) :=
  (det_smooth (fun i j => cmz_smooth g p i j)).sqrt (fun z hz => (chartMetric_posDef g p hz).det_pos.ne')

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

set_option maxHeartbeats 400000 in
lemma ps_cpt {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hKc : IsCompact K) : IsCompact (ps p '' K) :=
  hKc.image_of_continuousOn ((ps_cont p).mono hK)

set_option maxHeartbeats 400000 in
lemma int_ps {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ) {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hKc : IsCompact K)
    {F : M → ℝ} (hF : ContinuousOn (fun z => F (ps p z)) K) :
    ∫ q in ps p '' K, F q ∂μ = ∫ z in K, vd g₀ p z * F (ps p z) := by
  have hso := isOpen_extChartAt_source (I := 𝓡∂ (k+1)) p
  have hsc : IsCompact (io k '' K) := hKc.image (io k).continuous
  have hsm := hsc.measurableSet
  have hsT : io k '' K ⊆ (extChartAt (𝓡∂ (k+1)) p).target := by rintro _ ⟨z, hz, rfl⟩; exact hK hz
  have hcm : AEMeasurable (extChartAt (𝓡∂ (k+1)) p) (μ.restrict (extChartAt (𝓡∂ (k+1)) p).source) :=
    (continuousOn_extChartAt p).aemeasurable hso.measurableSet
  have hFc : ContinuousOn (F ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (io k '' K) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousOn (fun y => F (ps p ((io k).symm y))) (io k '' K) := by
      refine hF.comp (io k).symm.continuous.continuousOn ?_
      rintro _ ⟨z, hz, rfl⟩; simpa using hz
    refine (h1.congr ?_) _ ⟨z, hz, rfl⟩
    intro y _
    simp only [Function.comp, ps, (io k).apply_symm_apply]
  have hset : (extChartAt (𝓡∂ (k+1)) p) ⁻¹' (io k '' K) ∩ (extChartAt (𝓡∂ (k+1)) p).source = ps p '' K := by
    ext q
    constructor
    · rintro ⟨⟨z, hz, h⟩, hq⟩
      refine ⟨z, hz, ?_⟩
      rw [ps, h]; exact (extChartAt (𝓡∂ (k+1)) p).left_inv hq
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz, (c_ps (hK hz)).symm⟩, ps_mem (hK hz)⟩
  have h1 := setIntegral_map (μ := μ.restrict (extChartAt (𝓡∂ (k+1)) p).source) (g := extChartAt (𝓡∂ (k+1)) p)
    (f := (io k '' K).indicator (F ∘ (extChartAt (𝓡∂ (k+1)) p).symm)) hsm
    ((aestronglyMeasurable_indicator_iff hsm).mpr (hFc.aestronglyMeasurable hsm)) hcm
  rw [hμ p, Measure.restrict_restrict' hso.measurableSet, hset] at h1
  have h2 : ∫ q in ps p '' K, (io k '' K).indicator (F ∘ (extChartAt (𝓡∂ (k+1)) p).symm) (extChartAt (𝓡∂ (k+1)) p q) ∂μ = ∫ q in ps p '' K, F q ∂μ := by
    have hm : MeasurableSet (ps (k := k) p '' K) := (ps_cpt hK hKc).measurableSet
    apply setIntegral_congr_fun hm
    rintro _ ⟨z, hz, rfl⟩
    simp only
    rw [c_ps (hK hz), indicator_of_mem (mem_image_of_mem _ hz)]
    rfl
  rw [← h2, ← h1]
  have hdm : AEMeasurable (fun z => ENNReal.ofReal (volumeDensity g₀ p z)) ((volume.restrict (extChartAt (𝓡∂ (k+1)) p).target).restrict (io k '' K)) := by
    rw [Measure.restrict_restrict_of_subset hsT]
    have : ContinuousOn (volumeDensity g₀ p) (extChartAt (𝓡∂ (k+1)) p).target :=
      (det_smooth (fun i j => chartMetric_smooth g₀ p i j)).continuousOn.sqrt
    exact ((this.mono hsT).aemeasurable hsm).ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hdm (by simp) _ hsm, Measure.restrict_restrict_of_subset hsT,
    io_mp.setIntegral_image_emb (io k).toHomeomorph.measurableEmbedding]
  apply setIntegral_congr_fun hKc.measurableSet
  intro z hz
  simp only
  rw [indicator_of_mem (mem_image_of_mem _ hz), ENNReal.toReal_ofReal (show 0 ≤ volumeDensity g₀ p ((io k) z) from Real.sqrt_nonneg _)]
  rfl

end Geo5
end DN
end

-- part 25
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm)

section Quad
variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*} [TopologicalSpace X]

set_option maxHeartbeats 400000 in
lemma quad_cmp {K : Set X} (hK : IsCompact K) {A B : n → n → X → ℝ} (hA : ∀ i j, ContinuousOn (A i j) K) (hB : ∀ i j, ContinuousOn (B i j) K)
    (hp : ∀ z ∈ K, ∀ ξ : n → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, A i j z * ξ j * ξ i) :
    ∃ C, 0 < C ∧ ∀ z ∈ K, ∀ ξ : n → ℝ, ∑ i, ∑ j, B i j z * ξ j * ξ i ≤ C * ∑ i, ∑ j, A i j z * ξ j * ξ i := by
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : n → ℝ) 1) := hK.prod (isCompact_sphere _ _)
  have hq : ∀ {A : n → n → X → ℝ}, (∀ i j, ContinuousOn (A i j) K) → ContinuousOn (fun x : X × (n → ℝ) => ∑ i, ∑ j, A i j x.1 * x.2 j * x.2 i) (K ×ˢ Metric.sphere (0 : n → ℝ) 1) := by
    intro A hA
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
    refine (((hA i j).comp continuousOn_fst (fun x hx => hx.1)).mul ?_).mul ?_
    · exact ((continuous_apply j).comp continuous_snd).continuousOn
    · exact ((continuous_apply i).comp continuous_snd).continuousOn
  have h0 : ∀ x ∈ K ×ˢ Metric.sphere (0 : n → ℝ) 1, ∑ i, ∑ j, A i j x.1 * x.2 j * x.2 i ≠ 0 := by
    rintro ⟨z, ξ⟩ ⟨hz, hξ⟩
    refine (hp z hz ξ ?_).ne'
    rintro rfl; simp at hξ
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn ((hq hB).div (hq hA) h0)
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro z hz ξ
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h1 := hC (z, ‖ξ‖⁻¹ • ξ) ⟨hz, by simp [norm_smul, hn.ne']⟩
  have hsc : ∀ A : n → n → X → ℝ, ∑ i, ∑ j, A i j z * (‖ξ‖⁻¹ • ξ) j * (‖ξ‖⁻¹ • ξ) i = (‖ξ‖⁻¹)^2 * ∑ i, ∑ j, A i j z * ξ j * ξ i := by
    intro A
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Pi.div_apply, hsc, hsc, mul_div_mul_left _ _ (by positivity)] at h1
  have hA0 := hp z hz ξ hξ
  have h2 := (le_abs_self _).trans h1
  rw [div_le_iff₀ hA0] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA0.le)
end Quad

section Geo6
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
lemma Ta_uniq (p : M) : UniqueDiffOn ℝ (Ta (k := k) p) :=
  (io k).uniqueDiffOn_preimage_iff.mpr (uniqueDiffOn_extChartAt_target p)

set_option maxHeartbeats 400000 in
noncomputable def aa (g : MetricTensor (k := k) (M := M)) (p : M) (i j : Fin (k+1)) (z : XX k) : ℝ :=
  vd g p z * (chartMetric g p (io k z))⁻¹ i j

set_option maxHeartbeats 400000 in
lemma inv_smooth {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F} {G : F → Matrix n n ℝ} (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) S)
    (h0 : ∀ z ∈ S, (G z).det ≠ 0) (i j) :
    ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ i j) S := by
  have e : ∀ z, (G z)⁻¹ i j = (G z).det⁻¹ * ((G z).updateRow j (Pi.single i 1)).det := by
    intro z; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Matrix.adjugate_apply]
  simp only [e]
  refine ((det_smooth h).inv h0).mul (det_smooth fun a b => ?_)
  by_cases ha : a = j
  · subst ha; simp only [Matrix.updateRow_self]; exact contDiffOn_const
  · simp only [Matrix.updateRow_ne ha]; exact h a b

set_option maxHeartbeats 400000 in
lemma aa_smooth (g : MetricTensor (k := k) (M := M)) (p : M) (i j) : ContDiffOn ℝ ∞ (aa g p i j) (Ta p) :=
  (vd_smooth g p).mul (inv_smooth (fun i j => cmz_smooth g p i j) (fun z hz => (chartMetric_posDef g p hz).det_pos.ne') i j)

set_option maxHeartbeats 400000 in
lemma aa_symm (g : MetricTensor (k := k) (M := M)) {p : M} {z : XX k} (hz : z ∈ Ta p) (i j) : aa g p i j z = aa g p j i z := by
  unfold aa
  have := (chartMetric_posDef g p hz).inv.isHermitian.apply j i
  simp only [star_trivial] at this
  rw [this]

set_option maxHeartbeats 400000 in
lemma aa_pos (g : MetricTensor (k := k) (M := M)) {p : M} {z : XX k} (hz : z ∈ Ta p) (ξ : Fin (k+1) → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, aa g p i j z * ξ j * ξ i := by
  have h1 := (chartMetric_posDef g p hz).inv.dotProduct_mulVec_pos hξ
  have h2 : ∑ i, ∑ j, aa g p i j z * ξ j * ξ i = vd g p z * (star ξ ⬝ᵥ ((chartMetric g p (io k z))⁻¹ *ᵥ ξ)) := by
    simp only [aa, dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2]; exact mul_pos (vd_pos g hz) h1

set_option maxHeartbeats 400000 in
lemma aa_nonneg (g : MetricTensor (k := k) (M := M)) {p : M} {z : XX k} (hz : z ∈ Ta p) (ξ : Fin (k+1) → ℝ) :
    0 ≤ ∑ i, ∑ j, aa g p i j z * ξ j * ξ i := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · exact (aa_pos g hz ξ hξ).le

set_option maxHeartbeats 400000 in
noncomputable def ig (g₀ g : MetricTensor (k := k) (M := M)) (f h : M → ℝ) (q : M) : ℝ :=
  (volumeDensity g q (extChartAt (𝓡∂ (k + 1)) q q) / volumeDensity g₀ q (extChartAt (𝓡∂ (k + 1)) q q)) * dualMetric g f h q

set_option maxHeartbeats 400000 in
lemma ig_self (g₀ : MetricTensor (k := k) (M := M)) (f h : M → ℝ) (q : M) : ig g₀ g₀ f h q = dualMetric g₀ f h q := by
  unfold ig; rw [div_self (vol_pos g₀ (mem_extChartAt_source q)).ne', one_mul]

set_option maxHeartbeats 400000 in
lemma ig_loc (g₀ g : MetricTensor (k := k) (M := M)) {f h : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hh : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h)
    {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hU : UniqueDiffOn ℝ K) {z : XX k} (hz : z ∈ K) :
    vd g₀ p z * ig g₀ g f h (ps p z) = bf K (aa g p) (fun z => f (ps p z)) (fun z => h (ps p z)) z := by
  have hq := ps_mem (hK hz)
  have hv := vd_pos g₀ (hK hz)
  have e1 : ∀ g : MetricTensor (k := k) (M := M), volumeDensity g p (extChartAt (𝓡∂ (k+1)) p (ps p z)) = vd g p z := by
    intro g; rw [c_ps (hK hz)]; rfl
  rw [ig, vol_ratio g g₀ (mem_extChartAt_source _) hq, dual_inv g hq hf hh, e1, e1, ← mul_assoc, mul_div_cancel₀ _ hv.ne', Finset.mul_sum, bf]
  rw [Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 := pd_sm hf hK hU hz j
  have h2 := pd_sm hh hK hU hz i
  rw [pd_some] at h1 h2
  rw [h1, h2, aa_symm g (hK hz) i j, aa, Gm, c_ps (hK hz)]
  ring

set_option maxHeartbeats 400000 in
lemma bf_cont {K : Set (XX k)} (hU : UniqueDiffOn ℝ K) {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} (hA : ∀ i j, ContinuousOn (A i j) K) {f h : XX k → ℝ}
    (hf : ContDiffOn ℝ ∞ f K) (hh : ContDiffOn ℝ ∞ h K) : ContinuousOn (bf K A f h) K := by
  unfold bf
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
  exact ((hA i j).mul (pd_smooth hU (some j) hf).continuousOn).mul (pd_smooth hU (some i) hh).continuousOn

set_option maxHeartbeats 400000 in
lemma ig_cont (g₀ g : MetricTensor (k := k) (M := M)) {f h : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hh : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h) :
    Continuous (ig g₀ g f h) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hs := (isOpen_extChartAt_source (I := 𝓡∂ (k+1)) p).mem_nhds (mem_extChartAt_source p)
  have h1 : ContinuousOn (fun z => bf (Ta p) (aa g p) (fun z => f (ps p z)) (fun z => h (ps p z)) z / vd g₀ p z) (Ta p) :=
    (bf_cont (Ta_uniq p) (fun i j => (aa_smooth g p i j).continuousOn) (sm_ps hf p) (sm_ps hh p)).div (vd_smooth g₀ p).continuousOn (fun z hz => (vd_pos g₀ hz).ne')
  have h2 := h1.comp (ph_cont (k := k) p) (fun q hq => ph_mem hq)
  refine (h2.congr ?_).continuousAt hs
  intro q hq
  have h3 := ig_loc g₀ g hf hh (p := p) subset_rfl (Ta_uniq p) (ph_mem hq)
  have hv := vd_pos g₀ (ph_mem hq)
  simp only [Function.comp]
  rw [← h3, ps_ph hq, mul_div_cancel_left₀ _ hv.ne']

set_option maxHeartbeats 400000 in
lemma dual_cont (g₀ : MetricTensor (k := k) (M := M)) {f h : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hh : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h) :
    Continuous (dualMetric g₀ f h) := by
  have := ig_cont g₀ g₀ hf hh
  rwa [show ig g₀ g₀ f h = dualMetric g₀ f h from funext fun q => ig_self g₀ f h q] at this

set_option maxHeartbeats 400000 in
lemma ig_nonneg (g₀ g : MetricTensor (k := k) (M := M)) {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (q : M) : 0 ≤ ig g₀ g f f q := by
  have hq := mem_extChartAt_source (I := 𝓡∂ (k+1)) q
  have h3 := ig_loc g₀ g hf hf (p := q) subset_rfl (Ta_uniq q) (ph_mem hq)
  rw [ps_ph hq] at h3
  have h4 : 0 ≤ vd g₀ q (ph q q) * ig g₀ g f f q := by
    rw [h3]; exact aa_nonneg g (ph_mem hq) _
  exact nonneg_of_mul_nonneg_right h4 (vd_pos g₀ (ph_mem hq))

set_option maxHeartbeats 400000 in
lemma dual_nonneg (g₀ : MetricTensor (k := k) (M := M)) {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (q : M) : 0 ≤ dualMetric g₀ f f q := by
  rw [← ig_self]; exact ig_nonneg g₀ g₀ hf q

end Geo6
end DN
end

-- part 26
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm)

section Geo7
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
lemma cov_max [CompactSpace M] {P : ℝ → M → Prop} (hm : ∀ C C' q, C ≤ C' → P C q → P C' q) (hl : ∀ p, ∃ C, ∀ᶠ q in 𝓝 p, P C q) :
    ∃ C, 0 < C ∧ ∀ q, P C q := by
  have h : ∃ C, ∀ q ∈ (univ : Set M), P C q := by
    refine isCompact_univ.induction_on (p := fun s => ∃ C, ∀ q ∈ s, P C q) ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC⟩; exact ⟨C, fun q hq => hC q (hst hq)⟩
    · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', ?_⟩
      rintro q (hq | hq)
      · exact hm _ _ _ (le_max_left _ _) (hC q hq)
      · exact hm _ _ _ (le_max_right _ _) (hC' q hq)
    · intro p _
      obtain ⟨C, hC⟩ := hl p
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun q hq => hq⟩
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun q => hm _ _ _ (le_max_left _ _) (hC q (mem_univ q))⟩

set_option maxHeartbeats 400000 in
lemma aa_cmp (g g₀ : MetricTensor (k := k) (M := M)) {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hKc : IsCompact K) :
    ∃ C, 0 < C ∧ ∀ z ∈ K, ∀ ξ : Fin (k+1) → ℝ, ∑ i, ∑ j, aa g₀ p i j z * ξ j * ξ i ≤ C * ∑ i, ∑ j, aa g p i j z * ξ j * ξ i :=
  quad_cmp hKc (fun i j => (aa_smooth g p i j).continuousOn.mono hK) (fun i j => (aa_smooth g₀ p i j).continuousOn.mono hK)
    (fun z hz ξ hξ => aa_pos g (hK hz) ξ hξ)

set_option maxHeartbeats 400000 in
lemma one_quad (ξ : Fin (k+1) → ℝ) : ∑ i, ∑ j, (if i = j then (1:ℝ) else 0) * ξ j * ξ i = ∑ i, ξ i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [hj.symm]
  · simp

set_option maxHeartbeats 400000 in
lemma aa_lo (g : MetricTensor (k := k) (M := M)) {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hKc : IsCompact K) :
    ∃ C, 0 < C ∧ ∀ z ∈ K, ∀ ξ : Fin (k+1) → ℝ, ∑ i, ξ i ^ 2 ≤ C * ∑ i, ∑ j, aa g p i j z * ξ j * ξ i := by
  obtain ⟨C, hC, h⟩ := quad_cmp (B := fun i j _ => if i = j then (1:ℝ) else 0) hKc (fun i j => (aa_smooth g p i j).continuousOn.mono hK) (fun i j => continuousOn_const)
    (fun z hz ξ hξ => aa_pos g (hK hz) ξ hξ)
  exact ⟨C, hC, fun z hz ξ => by rw [← one_quad]; exact h z hz ξ⟩

set_option maxHeartbeats 400000 in
lemma aa_hi (g : MetricTensor (k := k) (M := M)) {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hKc : IsCompact K) :
    ∃ C, 0 < C ∧ ∀ z ∈ K, ∀ ξ : Fin (k+1) → ℝ, ∑ i, ∑ j, aa g p i j z * ξ j * ξ i ≤ C * ∑ i, ξ i ^ 2 := by
  obtain ⟨C, hC, h⟩ := quad_cmp (A := fun i j _ => if i = j then (1:ℝ) else 0) hKc (fun i j => continuousOn_const) (fun i j => (aa_smooth g p i j).continuousOn.mono hK)
    (fun z hz ξ hξ => by
      rw [one_quad]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by have : ξ i ≠ 0 := hi; positivity⟩)
  exact ⟨C, hC, fun z hz ξ => by rw [← one_quad ξ]; exact h z hz ξ⟩

set_option maxHeartbeats 400000 in
lemma ig_cmp [CompactSpace M] (g₀ g : MetricTensor (k := k) (M := M)) :
    ∃ C, 0 < C ∧ ∀ q, ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → dualMetric g₀ w w q ≤ C * ig g₀ g w w q := by
  refine cov_max ?_ ?_
  · intro C C' q hC h w hw
    exact (h w hw).trans (mul_le_mul_of_nonneg_right hC (ig_nonneg g₀ g hw q))
  · intro p
    have hp := mem_extChartAt_source (I := 𝓡∂ (k+1)) p
    obtain ⟨R, hR, hK, -⟩ := ex_R hp univ_mem
    obtain ⟨C, hC, h⟩ := aa_cmp g g₀ hK (Kb_compact _ _)
    refine ⟨C, ?_⟩
    filter_upwards [ps_nhds hp (z₀ := ph p p) (R := R) (by simpa using hR)] with q hq w hw
    obtain ⟨z, hz, rfl⟩ := hq
    have hU := Kb_uniq (ph_nonneg hp) hR
    have h1 := ig_loc g₀ g₀ hw hw hK hU hz
    have h2 := ig_loc g₀ g hw hw hK hU hz
    have h3 := h z hz (fun i => fderivWithin ℝ (fun z => w (ps p z)) (Kb (ph p p) R) z (ee i))
    have hv := vd_pos g₀ (hK hz)
    unfold bf at h1 h2
    rw [← h1, ← h2, ig_self] at h3
    refine le_of_mul_le_mul_left ?_ hv
    linarith

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

set_option maxHeartbeats 400000 in
lemma mu_real {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ) {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p) :
    0 < μ.real (ps p '' Kb z₀ R) := by
  have hKc := Kb_compact z₀ R
  have h1 := int_ps hμ hK hKc (F := fun _ => (1:ℝ)) continuousOn_const
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h1
  rw [h1]
  have hne : (Kb z₀ R).Nonempty := (Kb_int hz hR).mono interior_subset
  obtain ⟨z₁, hz₁, hm⟩ := hKc.exists_isMinOn hne ((vd_smooth g₀ p).continuousOn.mono hK)
  have hv := vd_pos g₀ (hK hz₁)
  have hvol : 0 < (volume : Measure (XX k)).real (Kb z₀ R) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨?_, hKc.measure_lt_top⟩
    exact lt_of_lt_of_le (isOpen_interior.measure_pos _ (Kb_int hz hR)) (measure_mono interior_subset)
  calc (0:ℝ) < vd g₀ p z₁ * (volume : Measure (XX k)).real (Kb z₀ R) := mul_pos hv hvol
    _ = ∫ z in Kb z₀ R, vd g₀ p z₁ := by simp [mul_comm]
    _ ≤ ∫ z in Kb z₀ R, vd g₀ p z := by
        apply setIntegral_mono_on (by simp [hKc.measure_lt_top]) (pdbd hKc ((vd_smooth g₀ p).continuousOn.mono hK)) hKc.measurableSet
        intro z hz; exact hm hz

set_option maxHeartbeats 400000 in
lemma mu_fin [CompactSpace M] {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ) : IsFiniteMeasure μ := by
  have : IsLocallyFiniteMeasure μ := ⟨fun p => by
    have hp := mem_extChartAt_source (I := 𝓡∂ (k+1)) p
    obtain ⟨R, hR, hK, -⟩ := ex_R hp univ_mem
    refine ⟨_, ps_nhds hp (z₀ := ph p p) (R := R) (by simpa using hR), ?_⟩
    have := mu_real hμ (ph_nonneg hp) hR hK
    exact (ENNReal.toReal_pos_iff.mp this).2⟩
  exact ⟨isCompact_univ.measure_lt_top⟩

set_option maxHeartbeats 400000 in
lemma mu_pos {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ) : μ.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨p, hpU⟩ h0
  have hp := mem_extChartAt_source (I := 𝓡∂ (k+1)) p
  obtain ⟨R, hR, hK, hKU⟩ := ex_R hp (hU.mem_nhds hpU)
  have := mu_real hμ (ph_nonneg hp) hR hK
  have h1 := (ENNReal.toReal_pos_iff.mp this).1
  exact absurd (measure_mono_null hKU h0) h1.ne'

set_option maxHeartbeats 400000 in
lemma cInt [CompactSpace M] {μ : Measure M} [IsFiniteMeasure μ] {F : M → ℝ} (hF : Continuous F) : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

set_option maxHeartbeats 400000 in
noncomputable def Qn (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M) (w : M → ℝ) : ℝ := ∫ q, dualMetric g₀ w w q ∂μ
set_option maxHeartbeats 400000 in
noncomputable def En (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M) (w : M → ℝ) : ℝ := ∫ q, (w q)^2 + dualMetric g₀ w w q ∂μ

variable [CompactSpace M] {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ) 
include hμ

set_option maxHeartbeats 400000 in
lemma I1a {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p) :
    ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w →
      ∑ i, ∫ z in Kb z₀ R, pd (Kb z₀ R) (some i) (fun z => w (ps p z)) z ^ 2 ≤ C * Qn g₀ μ w := by
  have hKc := Kb_compact z₀ R
  have hU := Kb_uniq hz hR
  have := mu_fin hμ
  obtain ⟨C, hC, h⟩ := aa_lo g₀ hK hKc
  refine ⟨C, hC, fun w hw => ?_⟩
  have hw' := (sm_ps hw p).mono hK
  have hci : ∀ i, ContinuousOn (fun z => pd (Kb z₀ R) (some i) (fun z => w (ps p z)) z ^ 2) (Kb z₀ R) := fun i => (pd_smooth hU (some i) hw').continuousOn.pow 2
  have hdc := dual_cont g₀ hw hw
  rw [← integral_finset_sum _ (fun i _ => pdbd hKc (hci i))]
  have hc1 : ContinuousOn (fun z => dualMetric g₀ w w (ps p z)) (Kb z₀ R) := hdc.comp_continuousOn ((ps_cont p).mono hK)
  have hc2 : ContinuousOn (fun z => vd g₀ p z * dualMetric g₀ w w (ps p z)) (Kb z₀ R) := ((vd_smooth g₀ p).continuousOn.mono hK).mul hc1
  calc _ ≤ ∫ z in Kb z₀ R, C * (vd g₀ p z * dualMetric g₀ w w (ps p z)) := by
        apply setIntegral_mono_on (integrable_finset_sum _ (fun i _ => pdbd hKc (hci i))) ((pdbd hKc hc2).const_mul C) hKc.measurableSet
        intro z hz
        have h1 := ig_loc g₀ g₀ hw hw hK hU hz
        rw [ig_self] at h1
        rw [h1]
        exact h z hz (fun i => fderivWithin ℝ (fun z => w (ps p z)) (Kb z₀ R) z (ee i))
    _ = C * ∫ q in ps p '' Kb z₀ R, dualMetric g₀ w w q ∂μ := by rw [integral_const_mul, int_ps hμ hK hKc hc1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral (cInt hdc) (Eventually.of_forall (dual_nonneg g₀ hw))) hC.le

set_option maxHeartbeats 400000 in
lemma I1b {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p) :
    ∃ C, 0 < C ∧ ∀ w : M → ℝ, Continuous w → ∀ K' ⊆ Kb z₀ R, IsCompact K' → 
      ∫ z in K', w (ps p z) ^ 2 ≤ C * ∫ q in ps p '' K', w q ^ 2 ∂μ := by
  have hKc := Kb_compact z₀ R
  have hne : (Kb z₀ R).Nonempty := (Kb_int hz hR).mono interior_subset
  obtain ⟨z₁, hz₁, hm⟩ := hKc.exists_isMinOn hne ((vd_smooth g₀ p).continuousOn.mono hK)
  have hv := vd_pos g₀ (hK hz₁)
  refine ⟨(vd g₀ p z₁)⁻¹, inv_pos.mpr hv, fun w hw K' hK' hKc' => ?_⟩
  have hc1 : ContinuousOn (fun z => w (ps p z) ^ 2) K' := (hw.pow 2).comp_continuousOn ((ps_cont p).mono (hK'.trans hK))
  have hc2 : ContinuousOn (fun z => vd g₀ p z * w (ps p z) ^ 2) K' := ((vd_smooth g₀ p).continuousOn.mono (hK'.trans hK)).mul hc1
  rw [int_ps hμ (F := fun q => w q ^ 2) (hK'.trans hK) hKc' hc1, ← integral_const_mul]
  apply setIntegral_mono_on (pdbd hKc' hc1) ((pdbd hKc' hc2).const_mul _) hKc'.measurableSet
  intro z hz
  have : vd g₀ p z₁ ≤ vd g₀ p z := hm (hK' hz)
  rw [← mul_assoc]
  have h2 : 1 ≤ (vd g₀ p z₁)⁻¹ * vd g₀ p z := by rw [inv_mul_eq_div, le_div_iff₀ hv]; linarith
  nlinarith [sq_nonneg (w (ps p z))]

set_option maxHeartbeats 400000 in
lemma En_eq {w : M → ℝ} (hw : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w) : En g₀ μ w = ∫ q, w q ^ 2 ∂μ + Qn g₀ μ w := by
  have := mu_fin hμ
  exact integral_add (cInt (hw.continuous.pow 2)) (cInt (dual_cont g₀ hw hw))

set_option maxHeartbeats 400000 in
lemma Qn_nonneg {w : M → ℝ} (hw : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w) : 0 ≤ Qn g₀ μ w := integral_nonneg (dual_nonneg g₀ hw)

set_option maxHeartbeats 400000 in
lemma I1 {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p) :
    ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w →
      ‖JJ z₀ R (fun z => w (ps p z))‖ ^ 2 ≤ C * En g₀ μ w := by
  have := mu_fin hμ
  obtain ⟨C, hC, h⟩ := I1a hμ hz hR hK
  obtain ⟨C', hC', h'⟩ := I1b hμ hz hR hK
  refine ⟨C + C', by positivity, fun w hw => ?_⟩
  rw [JJ_norm hz hR ((sm_ps hw p).mono hK), Fintype.sum_option, En_eq hμ hw]
  have h1 := h w hw
  have h2 := h' w hw.continuous _ subset_rfl (Kb_compact _ _)
  have h3 : ∫ q in ps p '' Kb z₀ R, w q ^ 2 ∂μ ≤ ∫ q, w q ^ 2 ∂μ := setIntegral_le_integral (cInt (hw.continuous.pow 2)) (Eventually.of_forall fun q => sq_nonneg _)
  have h4 := Qn_nonneg hμ hw
  have h5 : 0 ≤ ∫ q, w q ^ 2 ∂μ := integral_nonneg fun q => sq_nonneg _
  simp only [pd_none] at *
  nlinarith

set_option maxHeartbeats 400000 in
lemma I2 {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p) :
    ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w →
      ∫ q in ps p '' Kb z₀ R, w q ^ 2 + dualMetric g₀ w w q ∂μ ≤ C * ‖JJ z₀ R (fun z => w (ps p z))‖ ^ 2 := by
  have hKc := Kb_compact z₀ R
  have hU := Kb_uniq hz hR
  have := mu_fin hμ
  obtain ⟨C, hC, h⟩ := aa_hi g₀ hK hKc
  obtain ⟨C', hC'⟩ := hKc.exists_bound_of_continuousOn ((vd_smooth g₀ p).continuousOn.mono hK)
  refine ⟨C + max C' 0, by positivity, fun w hw => ?_⟩
  have hw' := (sm_ps hw p).mono hK
  have hci : ∀ q, ContinuousOn (fun z => pd (Kb z₀ R) q (fun z => w (ps p z)) z ^ 2) (Kb z₀ R) := fun q => (pd_smooth hU q hw').continuousOn.pow 2
  have hdc := dual_cont g₀ hw hw
  have hc1 : ContinuousOn (fun z => w (ps p z) ^ 2 + dualMetric g₀ w w (ps p z)) (Kb z₀ R) :=
    ((hw.continuous.pow 2).add hdc).comp_continuousOn ((ps_cont p).mono hK)
  have hc2 : ContinuousOn (fun z => vd g₀ p z * (w (ps p z) ^ 2 + dualMetric g₀ w w (ps p z))) (Kb z₀ R) := ((vd_smooth g₀ p).continuousOn.mono hK).mul hc1
  rw [int_ps hμ (F := fun q => w q ^ 2 + dualMetric g₀ w w q) hK hKc hc1, JJ_norm hz hR hw', ← integral_finset_sum _ (fun q _ => pdbd hKc (hci q)), ← integral_const_mul]
  apply setIntegral_mono_on (pdbd hKc hc2) ((integrable_finset_sum _ (fun q _ => pdbd hKc (hci q))).const_mul _) hKc.measurableSet
  intro z hz
  have h1 := ig_loc g₀ g₀ hw hw hK hU hz
  rw [ig_self] at h1
  have h2 := h z hz (fun i => fderivWithin ℝ (fun z => w (ps p z)) (Kb z₀ R) z (ee i))
  have h3 := hC' z hz
  rw [Real.norm_eq_abs] at h3
  have h4 := (le_abs_self _).trans h3
  rw [mul_add, h1, Fintype.sum_option]
  simp only [pd_none, pd_some]
  unfold bf
  have h5 : 0 ≤ ∑ i, fderivWithin ℝ (fun z => w (ps p z)) (Kb z₀ R) z (ee i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h6 := sq_nonneg (w (ps p z))
  have h7 : vd g₀ p z ≤ max C' 0 := h4.trans (le_max_left _ _)
  have h8 : 0 ≤ max C' 0 := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_right h7 h6, mul_nonneg h8 h5, mul_nonneg hC.le h6]

end Geo7
end DN
end

-- part 27
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm)

section Geo8
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

set_option maxHeartbeats 400000 in
lemma union_le {μ : Measure M} {F : M → ℝ} (hF : Integrable F μ) (h0 : ∀ q, 0 ≤ F q) (s t : Set M) :
    ∫ q in s ∪ t, F q ∂μ ≤ ∫ q in s, F q ∂μ + ∫ q in t, F q ∂μ := by
  rw [← integral_add_measure hF.integrableOn hF.integrableOn]
  exact integral_mono_measure (Measure.restrict_union_le s t) (Eventually.of_forall h0) (Integrable.add_measure (show Integrable F (μ.restrict s) from hF.integrableOn) (show Integrable F (μ.restrict t) from hF.integrableOn))

set_option maxHeartbeats 400000 in
lemma sub_le {μ : Measure M} {F : M → ℝ} (hF : Integrable F μ) (h0 : ∀ q, 0 ≤ F q) {s t : Set M} (h : s ⊆ t) :
    ∫ q in s, F q ∂μ ≤ ∫ q in t, F q ∂μ :=
  integral_mono_measure (Measure.restrict_mono h le_rfl) (Eventually.of_forall h0) hF.integrableOn

/- vanishing on the boundary -/
set_option maxHeartbeats 400000 in
def Bz (w : M → ℝ) : Prop := ∀ q ∈ (𝓡∂ (k+1)).boundary M, w q = 0

/- local Poincare set -/
set_option maxHeartbeats 400000 in
def Good (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M) : Set M :=
  {p | ∃ S ∈ 𝓝 p, ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → ∫ q in S, w q ^ 2 ∂μ ≤ C * Qn g₀ μ w}

set_option maxHeartbeats 400000 in
lemma Good_open (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M) : IsOpen (Good g₀ μ) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨S, hS, C, hC, h⟩
  filter_upwards [eventually_mem_nhds_iff.mpr hS] with q hq
  exact ⟨S, hq, C, hC, h⟩

variable [CompactSpace M] {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ) 
include hμ

set_option maxHeartbeats 400000 in
lemma I2b {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p) :
    ∃ C, 0 < C ∧ ∀ w : M → ℝ, Continuous w → ∫ q in ps p '' Kb z₀ R, w q ^ 2 ∂μ ≤ C * ∫ z in Kb z₀ R, w (ps p z) ^ 2 := by
  have hKc := Kb_compact z₀ R
  obtain ⟨C', hC'⟩ := hKc.exists_bound_of_continuousOn ((vd_smooth g₀ p).continuousOn.mono hK)
  refine ⟨max C' 1, by positivity, fun w hw => ?_⟩
  have hc1 : ContinuousOn (fun z => w (ps p z) ^ 2) (Kb z₀ R) := (hw.pow 2).comp_continuousOn ((ps_cont p).mono hK)
  have hc2 : ContinuousOn (fun z => vd g₀ p z * w (ps p z) ^ 2) (Kb z₀ R) := ((vd_smooth g₀ p).continuousOn.mono hK).mul hc1
  rw [int_ps hμ (F := fun q => w q ^ 2) hK hKc hc1, ← integral_const_mul]
  apply setIntegral_mono_on (pdbd hKc hc2) ((pdbd hKc hc1).const_mul _) hKc.measurableSet
  intro z hz
  have h3 := hC' z hz
  rw [Real.norm_eq_abs] at h3
  exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans h3).trans (le_max_left _ _)) (sq_nonneg _)

set_option maxHeartbeats 400000 in
lemma I1n {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p) :
    ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w →
      ∫ z in Kb z₀ R, ‖fderivWithin ℝ (fun z => w (ps p z)) (Kb z₀ R) z‖ ^ 2 ≤ C * Qn g₀ μ w := by
  have hKc := Kb_compact z₀ R
  have hU := Kb_uniq hz hR
  obtain ⟨C, hC, h⟩ := I1a hμ hz hR hK
  refine ⟨(k+1) * C, by positivity, fun w hw => ?_⟩
  have hw' := (sm_ps hw p).mono hK
  have hci : ∀ i, ContinuousOn (fun z => pd (Kb z₀ R) (some i) (fun z => w (ps p z)) z ^ 2) (Kb z₀ R) := fun i => (pd_smooth hU (some i) hw').continuousOn.pow 2
  have h1 := h w hw
  rw [← integral_finset_sum _ (fun i _ => pdbd hKc (hci i))] at h1
  calc _ ≤ ∫ z in Kb z₀ R, ((k:ℝ)+1) * ∑ i, pd (Kb z₀ R) (some i) (fun z => w (ps p z)) z ^ 2 := by
        apply setIntegral_mono_on (pdbd hKc ((hw'.continuousOn_fderivWithin hU (by simp)).norm.pow 2)) ((integrable_finset_sum _ (fun i _ => pdbd hKc (hci i))).const_mul _) hKc.measurableSet
        intro z hz
        exact opnorm_sq _
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

set_option maxHeartbeats 400000 in
lemma Good_closed : IsClosed (Good g₀ μ) := by
  have hfin := mu_fin hμ
  rw [← closure_subset_iff_isClosed]
  intro p hp
  have hps := mem_extChartAt_source (I := 𝓡∂ (k+1)) p
  have hz := ph_nonneg hps
  obtain ⟨R, hR, hK, -⟩ := ex_R hps univ_mem
  have hn := ps_nhds hps (z₀ := ph p p) (R := R) (by simpa using hR)
  obtain ⟨q, hq1, S, hS, C1, hC1, hq2⟩ := mem_closure_iff_nhds.mp hp _ hn
  have hqs := ps_src hK hq1
  obtain ⟨R', hR', hK', hKS⟩ := ex_R hqs hS
  have hzq : ph p q ∈ Kb (ph p p) R := (mem_ps hK hqs).mp hq1
  have hKc := Kb_compact (ph (k := k) p p) R
  have hU := Kb_uniq hz hR
  set l : ℝ := min (1/2) (R' / (2 * R)) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := LP (volume : Measure (XX k)) hKc (Kb_convex _ _) hU (ph p q) hl0 hl1
  obtain ⟨C3, hC3, h3⟩ := I1b hμ hz hR hK
  obtain ⟨C4, hC4, h4⟩ := I1n hμ hz hR hK
  obtain ⟨C5, hC5, h5⟩ := I2b hμ hz hR hK
  refine ⟨_, hn, C5 * (C2 * (C3 * C1 + C4)), by positivity, fun w hw hwb => ?_⟩
  have a1 := h5 w hw.continuous
  have a2 := h2 (fun z => w (ps p z)) (((sm_ps hw p).mono hK).of_le (by simp)) (Kb (ph p q) R') (Kb_compact _ _).measurableSet
    (by
      intro x hx hx2
      refine ⟨?_, hx2.2⟩
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
      have b1 : ‖x - ph p q‖ ≤ 2 * R := by
        have := dist_triangle_right x (ph p q) (ph p p)
        have c1 := Metric.mem_closedBall.mp hx.1
        have c2 := Metric.mem_closedBall.mp hzq.1
        rw [← dist_eq_norm]; linarith
      calc l * ‖x - ph p q‖ ≤ (R' / (2*R)) * (2 * R) := mul_le_mul (min_le_right _ _) b1 (norm_nonneg _) (by positivity)
        _ = R' := by field_simp)
    (by
      intro x hx
      refine ⟨l, ⟨le_rfl, hl1.le⟩, ?_, Or.inl rfl⟩
      exact (Kb_convex _ _).add_smul_sub_mem hzq hx ⟨hl0.le, hl1.le⟩)
  have a3 := h3 w hw.continuous (Kb (ph p p) R ∩ Kb (ph p q) R') inter_subset_left (hKc.inter (Kb_compact _ _))
  have a4 := h4 w hw
  have a5 := hq2 w hw hwb
  have a6 : ∫ q in ps p '' (Kb (ph p p) R ∩ Kb (ph p q) R'), w q ^ 2 ∂μ ≤ ∫ q in S, w q ^ 2 ∂μ :=
    sub_le (cInt (hw.continuous.pow 2)) (fun _ => sq_nonneg _) ((image_mono inter_subset_right).trans hKS)
  calc _ ≤ _ := a1
    _ ≤ C5 * (C2 * (C3 * (C1 * Qn g₀ μ w) + C4 * Qn g₀ μ w)) := by
        refine mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left (add_le_add (a3.trans (mul_le_mul_of_nonneg_left (a6.trans a5) hC3.le)) a4) hC2.le)) hC5.le
    _ = _ := by ring

set_option maxHeartbeats 400000 in
lemma Good_bd {p : M} (hp : p ∈ (𝓡∂ (k+1)).boundary M) : p ∈ Good g₀ μ := by
  have hps := mem_extChartAt_source (I := 𝓡∂ (k+1)) p
  have hz := ph_nonneg hps
  have hz0 : (ph (k := k) p p).1 = 0 := by rw [ph_fst]; exact (bd_iff hps).mp hp
  obtain ⟨R, hR, hK, -⟩ := ex_R hps univ_mem
  have hn := ps_nhds hps (z₀ := ph p p) (R := R) (by simpa using hR)
  have hKc := Kb_compact (ph (k := k) p p) R
  have hU := Kb_uniq hz hR
  set z₀ := ph (k := k) p p with hz₀
  obtain ⟨C2, hC2, h2⟩ := LP (volume : Measure (XX k)) hKc (Kb_convex _ _) hU (-R, z₀.2) (l := 1/4) (by norm_num) (by norm_num)
  obtain ⟨C4, hC4, h4⟩ := I1n hμ hz hR hK
  obtain ⟨C5, hC5, h5⟩ := I2b hμ hz hR hK
  refine ⟨_, hn, C5 * (C2 * C4), by positivity, fun w hw hwb => ?_⟩
  have a1 := h5 w hw.continuous
  have hx1 : ∀ x ∈ Kb z₀ R, 0 ≤ x.1 ∧ x.1 ≤ R ∧ ‖x.2 - z₀.2‖ ≤ R := by
    intro x hx
    have := mem_closedBall_iff_norm.mp hx.1
    rw [Prod.norm_def, max_le_iff] at this
    refine ⟨hx.2, ?_, this.2⟩
    have h := (le_abs_self _).trans this.1
    simpa [hz0] using h
  have a2 := h2 (fun z => w (ps p z)) (((sm_ps hw p).mono hK).of_le (by simp)) ∅ MeasurableSet.empty
    (by
      intro x hx hx2
      exfalso
      obtain ⟨b1, b2, b3⟩ := hx1 x hx
      have h := hx2.2
      simp only [mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at h
      linarith)
    (by
      intro x hx
      obtain ⟨b1, b2, b3⟩ := hx1 x hx
      have b4 : 0 < x.1 + R := by linarith
      have t1 : R / (x.1 + R) ≤ 1 := by rw [div_le_one b4]; linarith
      have e1 : ((-R, z₀.2) + (R / (x.1 + R)) • (x - (-R, z₀.2)) : XX k).1 = 0 := by
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        field_simp; ring
      have hin : ((-R, z₀.2) + (R / (x.1 + R)) • (x - (-R, z₀.2)) : XX k) ∈ Kb z₀ R := by
        refine ⟨?_, e1.ge⟩
        rw [mem_closedBall_iff_norm, Prod.norm_def, max_le_iff]
        constructor
        · rw [Prod.fst_sub, e1, hz0]; simpa using hR.le
        · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, add_sub_cancel_left]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          calc _ ≤ 1 * R := mul_le_mul t1 b3 (norm_nonneg _) one_pos.le
            _ = R := one_mul R
      refine ⟨R / (x.1 + R), ⟨?_, t1⟩, hin, Or.inr ?_⟩
      · rw [div_le_div_iff₀ (by norm_num) b4]; linarith
      · apply hwb
        rw [bd_iff (ps_mem (hK hin)), c_ps (hK hin), io_fst]
        exact e1)
  have a4 := h4 w hw
  simp only [inter_empty, setIntegral_empty, zero_add] at a2
  calc _ ≤ _ := a1
    _ ≤ C5 * (C2 * (C4 * Qn g₀ μ w)) := mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left a4 hC2.le)) hC5.le
    _ = _ := by ring

set_option maxHeartbeats 400000 in
lemma Poi : ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → (∀ q ∉ Good g₀ μ, w q = 0) →
    ∫ q, w q ^ 2 ∂μ ≤ C * Qn g₀ μ w := by
  have hfin := mu_fin hμ
  have hc : IsCompact (Good g₀ μ) := (Good_closed hμ).isCompact
  have h : ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → ∫ q in Good g₀ μ, w q ^ 2 ∂μ ≤ C * Qn g₀ μ w := by
    refine hc.induction_on (p := fun s => ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → ∫ q in s, w q ^ 2 ∂μ ≤ C * Qn g₀ μ w) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, fun w hw _ => by simpa using Qn_nonneg hμ hw⟩
    · rintro s t hst ⟨C, hC, h⟩
      exact ⟨C, hC, fun w hw hb => (sub_le (cInt (hw.continuous.pow 2)) (fun _ => sq_nonneg _) hst).trans (h w hw hb)⟩
    · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
      refine ⟨C + C', by positivity, fun w hw hb => (union_le (cInt (hw.continuous.pow 2)) (fun _ => sq_nonneg _) s t).trans ?_⟩
      rw [add_mul]; exact add_le_add (h w hw hb) (h' w hw hb)
    · rintro p ⟨S, hS, h⟩
      exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, h⟩
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun w hw hb h0 => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Good g₀ μ) (fun q hq => by rw [h0 q hq]; simp)]
  exact h w hw hb

end Geo8

section Cut
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] 

set_option maxHeartbeats 400000 in
lemma ind_smooth {S : Set M} (hS : IsClopen S) {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (S.indicator f) := by
  intro q
  by_cases hq : q ∈ S
  · refine (hf q).congr_of_eventuallyEq ?_
    filter_upwards [hS.isOpen.mem_nhds hq] with x hx
    exact indicator_of_mem hx f
  · refine (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hS.compl.isOpen.mem_nhds hq] with x hx
    exact indicator_of_notMem hx f
end Cut
end DN
end

-- part 28
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm)

section Geo9
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
lemma ph_smooth {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) : ContMDiffAt (𝓡∂ (k+1)) 𝓘(ℝ, XX k) ∞ (ph (k := k) p) q := by
  have h1 : ContMDiffAt (𝓡∂ (k+1)) 𝓘(ℝ, E k) ∞ (extChartAt (𝓡∂ (k+1)) p) q := contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hq)
  exact ((io k).symm.contDiff.contMDiff.contMDiffAt).comp q h1

set_option maxHeartbeats 400000 in
lemma cma_ph {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) {z₀ : XX k} {R : ℝ} (hd : dist (ph (k := k) p q) z₀ < R) {F : XX k → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Kb z₀ R)) : ContMDiffAt (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (fun q => F (ph p q)) q := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, XX k) 𝓘(ℝ,ℝ) ∞ F (Kb z₀ R) (ph p q) := (hF _ ⟨hd.le, ph_nonneg hq⟩).contMDiffWithinAt
  have h2 : ph p ⁻¹' (Kb z₀ R) ∈ 𝓝 q := by
    have h3 : ContinuousAt (ph (k := k) p) q := (ph_cont p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hq)
    filter_upwards [h3.eventually (Metric.isOpen_ball.mem_nhds hd), (isOpen_extChartAt_source (I := 𝓡∂ (k+1)) p).mem_nhds hq] with q' h h'
    exact ⟨le_of_lt h, ph_nonneg h'⟩
  have h4 := ContMDiffWithinAt.comp (s := ph p ⁻¹' (Kb z₀ R)) q h1 (ph_smooth hq).contMDiffWithinAt (mapsTo_preimage _ _)
  exact h4.contMDiffAt h2

/- extension by zero -/
set_option maxHeartbeats 400000 in
noncomputable def ext0 (p : M) (K : Set (XX k)) (w : XX k → ℝ) : M → ℝ := (ps p '' K).indicator (fun q => w (ph p q))

set_option maxHeartbeats 400000 in
lemma ext0_ps {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) {w : XX k → ℝ} {z : XX k} (hz : z ∈ K) : ext0 p K w (ps p z) = w z := by
  rw [ext0, indicator_of_mem (mem_image_of_mem _ hz), ph_ps (hK hz)]

set_option maxHeartbeats 400000 in
lemma ext0_smooth [T2Space M] {p : M} {z₀ : XX k} {R : ℝ} (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p) {w : XX k → ℝ} (hw : Vloc z₀ R w) :
    ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (ext0 p (Kb z₀ R) w) := by
  intro q
  have hC : IsCompact (Kb z₀ R ∩ Metric.closedBall z₀ (3*R/4)) := (Kb_compact _ _).inter_right Metric.isClosed_closedBall
  have hCl := (hC.image_of_continuousOn ((ps_cont p).mono (inter_subset_left.trans hK))).isClosed
  by_cases hq : q ∈ ps p '' (Kb z₀ R ∩ Metric.closedBall z₀ (3*R/4))
  · have hqs : q ∈ (extChartAt (𝓡∂ (k+1)) p).source := ps_src (inter_subset_left.trans hK) hq
    have h1 := (mem_ps (inter_subset_left.trans hK) hqs).mp hq
    have hd : dist (ph (k := k) p q) z₀ < R := lt_of_le_of_lt h1.2 (by linarith)
    refine (cma_ph hqs hd hw.smooth).congr_of_eventuallyEq ?_
    filter_upwards [ps_nhds hqs hd] with q' hq'
    exact indicator_of_mem hq' _
  · refine (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hCl.isOpen_compl.mem_nhds hq] with q' hq'
    by_cases h : q' ∈ ps p '' Kb z₀ R
    · rw [ext0, indicator_of_mem h]
      have h2 := (mem_ps hK (ps_src hK h)).mp h
      refine hw.far _ h2 fun h3 => hq' ?_
      exact ⟨_, ⟨h2, h3⟩, ps_ph (ps_src hK h)⟩
    · exact indicator_of_notMem h _

set_option maxHeartbeats 400000 in
lemma ext0_bz {p : M} {z₀ : XX k} {R : ℝ} (hK : Kb z₀ R ⊆ Ta p) {w : XX k → ℝ} (hw : Vloc z₀ R w) :
    ∀ q ∈ (𝓡∂ (k+1)).boundary M, ext0 p (Kb z₀ R) w q = 0 := by
  intro q hq
  by_cases h : q ∈ ps p '' Kb z₀ R
  · rw [ext0, indicator_of_mem h]
    have hs := ps_src hK h
    refine hw.bd _ ((mem_ps hK hs).mp h) ?_
    rw [ph_fst]; exact (bd_iff hs).mp hq
  · exact indicator_of_notMem h _

set_option maxHeartbeats 400000 in
lemma dd_congr {f f' : M → ℝ} {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (h : f =ᶠ[𝓝 q] f') (i) : dd (k := k) p f q i = dd p f' q i := by
  unfold dd
  have hm := (extChartAt (𝓡∂ (k+1)) p).map_source hq
  have h1 : (f ∘ (extChartAt (𝓡∂ (k+1)) p).symm) =ᶠ[𝓝[(extChartAt (𝓡∂ (k+1)) p).target] (extChartAt (𝓡∂ (k+1)) p q)] (f' ∘ (extChartAt (𝓡∂ (k+1)) p).symm) := by
    have h2 := continuousOn_extChartAt_symm (I := 𝓡∂ (k+1)) p _ hm
    unfold ContinuousWithinAt at h2
    rw [(extChartAt (𝓡∂ (k+1)) p).left_inv hq] at h2
    exact h2.eventually h
  rw [h1.fderivWithin_eq_of_mem hm]

set_option maxHeartbeats 400000 in
lemma dual_def (g : MetricTensor (k := k) (M := M)) (f h : M → ℝ) (q : M) :
    dualMetric g f h q = ∑ i, ∑ j, (Gm g q q)⁻¹ i j * dd q f q i * dd q h q j := rfl

set_option maxHeartbeats 400000 in
lemma ig_congr (g₀ g : MetricTensor (k := k) (M := M)) {f f' h h' : M → ℝ} {q : M} (hf : f =ᶠ[𝓝 q] f') (hh : h =ᶠ[𝓝 q] h') : ig g₀ g f h q = ig g₀ g f' h' q := by
  have hq := mem_extChartAt_source (I := 𝓡∂ (k+1)) q
  rw [ig, ig, dual_def, dual_def]
  simp only [dd_congr hq hf, dd_congr hq hh]

set_option maxHeartbeats 400000 in
lemma dd_zero (p q : M) (i) : dd (k := k) p (fun _ => (0:ℝ)) q i = 0 := by
  unfold dd
  have : ((fun _ => (0:ℝ)) ∘ (extChartAt (𝓡∂ (k+1)) p).symm) = fun _ => (0:ℝ) := rfl
  rw [this, fderivWithin_const_apply]; rfl

set_option maxHeartbeats 400000 in
lemma ig_zero_right (g₀ g : MetricTensor (k := k) (M := M)) (f : M → ℝ) {h : M → ℝ} {q : M} (hh : h =ᶠ[𝓝 q] fun _ => 0) : ig g₀ g f h q = 0 := by
  rw [ig_congr g₀ g (EventuallyEq.refl _ f) hh, ig, dual_def]
  simp [dd_zero]

set_option maxHeartbeats 400000 in
lemma ig_zero_left (g₀ g : MetricTensor (k := k) (M := M)) (h : M → ℝ) {f : M → ℝ} {q : M} (hf : f =ᶠ[𝓝 q] fun _ => 0) : ig g₀ g f h q = 0 := by
  rw [ig_congr g₀ g hf (EventuallyEq.refl _ h), ig, dual_def]
  simp [dd_zero]

set_option maxHeartbeats 400000 in
lemma bf_congr {K : Set (XX k)} {A : Fin (k+1) → Fin (k+1) → XX k → ℝ} {f f' h h' : XX k → ℝ} (hf : EqOn f f' K) (hh : EqOn h h' K) {z : XX k} (hz : z ∈ K) :
    bf K A f h z = bf K A f' h' z := by
  unfold bf; rw [fderivWithin_congr hf (hf hz), fderivWithin_congr hh (hh hz)]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

set_option maxHeartbeats 400000 in
lemma form_ig (μ : Measure M) (g₀ g : MetricTensor (k := k) (M := M)) (f h : M → ℝ) : dirichletForm μ g₀ g f h = ∫ q, ig g₀ g f h q ∂μ := rfl

/- the form against a function supported in one half ball -/
set_option maxHeartbeats 400000 in
lemma form_loc {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ) (g : MetricTensor (k := k) (M := M)) {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p)
    {f h : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hh : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h) (h0 : ∀ q ∉ ps p '' Kb z₀ R, h q = 0) :
    dirichletForm μ g₀ g f h = ∫ z in Kb z₀ R, bf (Kb z₀ R) (aa g p) (fun z => f (ps p z)) (fun z => h (ps p z)) z := by
  have hKc := Kb_compact z₀ R
  have hU := Kb_uniq hz hR
  rw [form_ig, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ps p '' Kb z₀ R)]
  · rw [int_ps hμ hK hKc ((ig_cont g₀ g hf hh).comp_continuousOn ((ps_cont p).mono hK))]
    apply setIntegral_congr_fun hKc.measurableSet
    intro z hz'
    exact ig_loc g₀ g hf hh hK hU hz'
  · intro q hq
    apply ig_zero_right
    filter_upwards [(ps_cpt hK hKc).isClosed.isOpen_compl.mem_nhds hq] with q' hq'
    exact h0 q' hq'

set_option maxHeartbeats 400000 in
lemma form_ext {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ) (g : MetricTensor (k := k) (M := M)) {p : M} {z₀ : XX k} {R : ℝ} (hz : 0 ≤ z₀.1) (hR : 0 < R) (hK : Kb z₀ R ⊆ Ta p)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) {w : XX k → ℝ} (hw : Vloc z₀ R w) :
    dirichletForm μ g₀ g f (ext0 p (Kb z₀ R) w) = ∫ z in Kb z₀ R, bf (Kb z₀ R) (aa g p) (fun z => f (ps p z)) w z := by
  rw [form_loc hμ g hz hR hK hf (ext0_smooth hR hK hw) (fun q hq => indicator_of_notMem hq _)]
  apply setIntegral_congr_fun (Kb_compact _ _).measurableSet
  intro z hz'
  exact bf_congr (fun _ _ => rfl) (fun z hz => ext0_ps hK hz) hz'

end Geo9
end DN
end

-- part 29
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm)

section Geo10
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ)

include hμ in
set_option maxHeartbeats 400000 in
lemma l2_ps {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hKc : IsCompact K) :
    ∃ C, 0 < C ∧ ∀ F : M → ℝ, ContinuousOn (fun z => F (ps p z)) K →
      ∫ q in ps p '' K, F q ^ 2 ∂μ ≤ C * ∫ z in K, F (ps p z) ^ 2 := by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((vd_smooth g₀ p).continuousOn.mono hK)
  refine ⟨|C| + 1, by positivity, fun F hF => ?_⟩
  have hF2 : ContinuousOn (fun z => F (ps p z) ^ 2) K := hF.pow 2
  rw [int_ps hμ hK hKc (F := fun q => F q ^ 2) hF2, ← integral_const_mul]
  refine setIntegral_mono_on ((((vd_smooth g₀ p).continuousOn.mono hK).mul hF2).integrableOn_compact hKc)
    ((continuousOn_const.mul hF2).integrableOn_compact hKc) hKc.measurableSet fun z hz => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := hC z hz
  rw [Real.norm_eq_abs] at h1
  linarith [le_abs_self (vd g₀ p z), le_abs_self C]

variable {g : MetricTensor (k := k) (M := M)} {W : ℕ → M → ℝ}

include hμ in
set_option maxHeartbeats 400000 in
lemma reg_loc (hk : 0 < k) (hW : ∀ n, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (W n))
    (hWb : ∀ n, ∀ q ∈ (𝓡∂ (k+1)).boundary M, W n q = W 0 q)
    (hWc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, En g₀ μ (fun q => W n q - W m q) ≤ ε)
    (hWe : ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → Tendsto (fun n => dirichletForm μ g₀ g (W n) w) atTop (𝓝 0))
    (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ Kb (ph (k := k) p p) ρ ⊆ Ta p ∧ ∃ U : XX k → ℝ, ContDiffOn ℝ ∞ U (Kb (ph (k := k) p p) ρ) ∧
      (∀ z ∈ Kb (ph (k := k) p p) ρ, z.1 = 0 → U z = W 0 (ps p z)) ∧
      ∀ q, Tendsto (fun n => ∫ z in Kb (ph (k := k) p p) ρ, (pd (Kb (ph (k := k) p p) ρ) q (fun z => W n (ps p z)) z
        - pd (Kb (ph (k := k) p p) ρ) q U z) ^ 2) atTop (𝓝 0) := by
  have hp : p ∈ (extChartAt (𝓡∂ (k+1)) p).source := mem_extChartAt_source p
  obtain ⟨R, hR, hK, -⟩ := ex_R (k := k) hp (S := univ) univ_mem
  have hz := ph_nonneg (k := k) hp
  obtain ⟨C, hC, hC2⟩ := aa_lo g hK (Kb_compact (ph (k := k) p p) R)
  obtain ⟨C', hC', hC2'⟩ := I1 hμ hz hR hK
  obtain ⟨ρ, h1, h2, U, h3, h4, h5⟩ := LOCAL (A := aa g p) (W := fun n z => W n (ps p z)) (c := C⁻¹) hk hz hR
    (fun i j => (aa_smooth g p i j).mono hK) (inv_pos.mpr hC)
    (fun z hz ξ => by rw [inv_mul_le_iff₀ hC]; exact hC2 z hz ξ)
    (fun n => (sm_ps (hW n) p).mono hK)
    (fun n z hz h0 => by
      apply hWb
      rw [bd_iff (ps_mem (hK hz)), ← ph_fst, ph_ps (hK hz)]; exact h0)
    (fun ε hε => by
      obtain ⟨N, hN⟩ := hWc (ε / C') (div_pos hε hC')
      refine ⟨N, fun n hn m hm => ?_⟩
      rw [← JJ_sub hz hR ((sm_ps (hW n) p).mono hK) ((sm_ps (hW m) p).mono hK)]
      refine (hC2' (fun q => W n q - W m q) ((hW n).sub (hW m))).trans ?_
      have := mul_le_mul_of_nonneg_left (hN n hn m hm) hC'.le
      rwa [mul_div_cancel₀ _ hC'.ne'] at this)
    (fun w hw => by
      refine (hWe _ (ext0_smooth hR hK hw) (ext0_bz hK hw)).congr fun n => ?_
      exact form_ext hμ g hz hR hK (hW n) hw)
  refine ⟨ρ, h1, fun z hz => hK ⟨Metric.closedBall_subset_closedBall h2 hz.1, hz.2⟩, U, h3, h4, h5⟩

include hμ in
set_option maxHeartbeats 400000 in
lemma reg_l2 (hW : ∀ n, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (W n)) {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hKc : IsCompact K) {U : XX k → ℝ}
    (hU : ContinuousOn U K) (h : Tendsto (fun n => ∫ z in K, (W n (ps p z) - U z) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q in ps p '' K, (W n q - U (ph p q)) ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hC2⟩ := l2_ps hμ hK hKc
  have h2 := h.const_mul C
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => integral_nonneg fun q => sq_nonneg _) (fun n => ?_) h2
  have h3 : ContinuousOn (fun z => (W n (ps p z) - U (ph p (ps p z)))) K := by
    have : ContinuousOn (fun z => (W n (ps p z) - U z)) K := (((sm_ps (hW n) p).mono hK).continuousOn).sub hU
    refine this.congr fun z hz => ?_
    simp only [ph_ps (hK hz)]
  refine (hC2 (fun q => W n q - U (ph p q)) h3).trans (le_of_eq ?_)
  congr 1
  refine setIntegral_congr_fun hKc.measurableSet fun z hz => ?_
  simp only [ph_ps (hK hz)]

include hμ in
set_option maxHeartbeats 400000 in
lemma reg_uniq (hW : ∀ n, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (W n)) {p p' q : M} {z₀ z₀' : XX k} {ρ ρ' : ℝ} {U U' : XX k → ℝ}
    (hK : Kb z₀ ρ ⊆ Ta p) (hK' : Kb z₀' ρ' ⊆ Ta p') (hU : ContinuousOn U (Kb z₀ ρ)) (hU' : ContinuousOn U' (Kb z₀' ρ'))
    (h : Tendsto (fun n => ∫ z in Kb z₀ ρ, (W n (ps p z) - U z) ^ 2) atTop (𝓝 0))
    (h' : Tendsto (fun n => ∫ z in Kb z₀' ρ', (W n (ps p' z) - U' z) ^ 2) atTop (𝓝 0))
    (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hq' : q ∈ (extChartAt (𝓡∂ (k+1)) p').source)
    (hd : dist (ph (k := k) p q) z₀ < ρ) (hd' : dist (ph (k := k) p' q) z₀' < ρ') : U (ph p q) = U' (ph p' q) := by
  haveI := mu_fin hμ
  haveI := mu_pos hμ
  have a1 := reg_l2 hμ hW hK (Kb_compact z₀ ρ) hU h
  have a2 := reg_l2 hμ hW hK' (Kb_compact z₀' ρ') hU' h'
  have c1 : IsCompact (ps p '' Kb z₀ ρ) := ps_cpt hK (Kb_compact z₀ ρ)
  have c2 : IsCompact (ps p' '' Kb z₀' ρ') := ps_cpt hK' (Kb_compact z₀' ρ')
  have u1 : ContinuousOn (fun q => U (ph p q)) (ps p '' Kb z₀ ρ) := by
    refine hU.comp ((ph_cont p).mono (ps_src hK)) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [ph_ps (hK hz)]; exact hz
  have u2 : ContinuousOn (fun q => U' (ph p' q)) (ps p' '' Kb z₀' ρ') := by
    refine hU'.comp ((ph_cont p').mono (ps_src hK')) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [ph_ps (hK' hz)]; exact hz
  set S := ps p '' Kb z₀ ρ ∩ ps p' '' Kb z₀' ρ' with hS
  have cS : IsCompact S := c1.inter c2
  have i1 : ∀ n, IntegrableOn (fun q => (W n q - U (ph p q)) ^ 2) (ps p '' Kb z₀ ρ) μ := fun n =>
    ContinuousOn.integrableOn_compact c1 (((hW n).continuous.continuousOn.sub u1).pow 2)
  have i2 : ∀ n, IntegrableOn (fun q => (W n q - U' (ph p' q)) ^ 2) (ps p' '' Kb z₀' ρ') μ := fun n =>
    ContinuousOn.integrableOn_compact c2 (((hW n).continuous.continuousOn.sub u2).pow 2)
  have iS : IntegrableOn (fun q => (U (ph p q) - U' (ph p' q)) ^ 2) S μ :=
    ContinuousOn.integrableOn_compact cS (((u1.mono inter_subset_left).sub (u2.mono inter_subset_right)).pow 2)
  have b1 : ∀ n, ∫ q in S, (U (ph p q) - U' (ph p' q)) ^ 2 ∂μ ≤
      2 * (∫ q in ps p '' Kb z₀ ρ, (W n q - U (ph p q)) ^ 2 ∂μ) + 2 * ∫ q in ps p' '' Kb z₀' ρ', (W n q - U' (ph p' q)) ^ 2 ∂μ := by
    intro n
    have e1 : ∫ q in S, (W n q - U (ph p q)) ^ 2 ∂μ ≤ ∫ q in ps p '' Kb z₀ ρ, (W n q - U (ph p q)) ^ 2 ∂μ :=
      setIntegral_mono_set (i1 n) (Eventually.of_forall fun q => sq_nonneg _) inter_subset_left.eventuallyLE
    have e2 : ∫ q in S, (W n q - U' (ph p' q)) ^ 2 ∂μ ≤ ∫ q in ps p' '' Kb z₀' ρ', (W n q - U' (ph p' q)) ^ 2 ∂μ :=
      setIntegral_mono_set (i2 n) (Eventually.of_forall fun q => sq_nonneg _) inter_subset_right.eventuallyLE
    have j1 := (i1 n).mono_set (inter_subset_left (t := ps p' '' Kb z₀' ρ'))
    have j2 := (i2 n).mono_set (inter_subset_right (s := ps p '' Kb z₀ ρ))
    have e3 : ∫ q in S, (U (ph p q) - U' (ph p' q)) ^ 2 ∂μ ≤ ∫ q in S, (2 * (W n q - U (ph p q)) ^ 2 + 2 * (W n q - U' (ph p' q)) ^ 2) ∂μ := by
      refine integral_mono iS ((j1.const_mul 2).add (j2.const_mul 2)) fun q => ?_
      simp only
      nlinarith [sq_nonneg ((W n q - U (ph p q)) + (W n q - U' (ph p' q)))]
    rw [integral_add (j1.const_mul 2) (j2.const_mul 2), integral_const_mul, integral_const_mul] at e3
    linarith
  have b2 : ∫ q in S, (U (ph p q) - U' (ph p' q)) ^ 2 ∂μ ≤ 0 := by
    have := (a1.const_mul 2).add (a2.const_mul 2)
    simp only [mul_zero, add_zero] at this
    exact ge_of_tendsto' this b1
  have b3 : ∫ q in S, (U (ph p q) - U' (ph p' q)) ^ 2 ∂μ = 0 := le_antisymm b2 (integral_nonneg fun q => sq_nonneg _)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun q => sq_nonneg _) iS] at b3
  have b4 : (fun q => U (ph p q)) =ᵐ[μ.restrict (interior S)] fun q => U' (ph p' q) := by
    have := ae_restrict_of_ae_restrict_of_subset interior_subset b3
    filter_upwards [this] with q hq
    have : (U (ph p q) - U' (ph p' q)) ^ 2 = 0 := hq
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have b5 := Measure.eqOn_open_of_ae_eq b4 isOpen_interior (u1.mono (interior_subset.trans inter_subset_left))
    (u2.mono (interior_subset.trans inter_subset_right))
  exact b5 (mem_interior_iff_mem_nhds.mpr (inter_mem (ps_nhds hq hd) (ps_nhds hq' hd')))

end Geo10
end DN
end

-- part 30
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm)

section Geo11
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ)

include hμ in
/- finite cover argument -/
set_option maxHeartbeats 400000 in
lemma cover_tendsto {F : ℕ → M → ℝ} (hF : ∀ n, Continuous (F n)) (h0 : ∀ n q, 0 ≤ F n q)
    (h : ∀ p : M, ∃ S ∈ 𝓝 p, Tendsto (fun n => ∫ q in S, F n q ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q, F n q ∂μ) atTop (𝓝 0) := by
  haveI := mu_fin hμ
  choose S hS hT using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover S (fun p _ => hS p)
  have key : ∀ t : Finset M, Tendsto (fun n => ∫ q in ⋃ p ∈ t, S p, F n q ∂μ) atTop (𝓝 0) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have := (hT a).add ih
      rw [add_zero] at this
      refine squeeze_zero (fun n => integral_nonneg fun q => h0 n q) (fun n => ?_) this
      rw [Finset.set_biUnion_insert]
      exact union_le (cInt (hF n)) (h0 n) _ _
  refine squeeze_zero (fun n => integral_nonneg fun q => h0 n q) (fun n => ?_) (key t)
  have := sub_le (μ := μ) (cInt (hF n)) (h0 n) ht.2
  rwa [Measure.restrict_univ] at this

variable {g : MetricTensor (k := k) (M := M)} {W : ℕ → M → ℝ}

include hμ in
set_option maxHeartbeats 400000 in
theorem REG (hk : 0 < k) (hW : ∀ n, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (W n))
    (hWb : ∀ n, ∀ q ∈ (𝓡∂ (k+1)).boundary M, W n q = W 0 q)
    (hWc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, En g₀ μ (fun q => W n q - W m q) ≤ ε)
    (hWe : ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → Tendsto (fun n => dirichletForm μ g₀ g (W n) w) atTop (𝓝 0)) :
    ∃ u : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ u ∧ (∀ q ∈ (𝓡∂ (k+1)).boundary M, u q = W 0 q) ∧
      Tendsto (fun n => En g₀ μ (fun q => W n q - u q)) atTop (𝓝 0) := by
  choose ρ hρ hK U hU hUb hUt using reg_loc hμ (g := g) hk hW hWb hWc hWe
  have hs : ∀ p : M, p ∈ (extChartAt (𝓡∂ (k+1)) p).source := fun p => mem_extChartAt_source p
  let u : M → ℝ := fun q => U q (ph q q)
  have key : ∀ p q : M, q ∈ (extChartAt (𝓡∂ (k+1)) p).source → dist (ph (k := k) p q) (ph p p) < ρ p → u q = U p (ph p q) := by
    intro p q hq hd
    have a1 := hUt p none
    have a2 := hUt q none
    simp only [pd_none] at a1 a2
    exact (reg_uniq hμ hW (hK p) (hK q) (hU p).continuousOn (hU q).continuousOn a1 a2 hq (hs q) hd (by rw [dist_self]; exact hρ q)).symm
  have hus : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ u := by
    intro p
    have h1 : dist (ph (k := k) p p) (ph p p) < ρ p := by rw [dist_self]; exact hρ p
    refine (cma_ph (hs p) h1 (hU p)).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ q in 𝓝 p, q ∈ (extChartAt (𝓡∂ (k+1)) p).source := extChartAt_source_mem_nhds p
    have h3 : ContinuousAt (ph (k := k) p) p := (ph_cont p).continuousAt h2
    have h4 : ∀ᶠ q in 𝓝 p, dist (ph (k := k) p q) (ph p p) < ρ p := by
      have := h3.dist (continuousAt_const (y := ph (k := k) p p))
      exact this.eventually_lt continuousAt_const h1
    filter_upwards [h2, h4] with q h5 h6 using key p q h5 h6
  refine ⟨u, hus, ?_, ?_⟩
  · intro q hq
    have h0 : (ph (k := k) q q).1 = 0 := by rw [ph_fst]; exact (bd_iff (hs q)).mp hq
    have := hUb q (ph q q) ⟨Metric.mem_closedBall_self (hρ q).le, h0.ge⟩ h0
    rw [ps_ph (hs q)] at this
    exact this
  · have hsub : ∀ n, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (fun q => W n q - u q) := fun n => (hW n).sub hus
    refine cover_tendsto hμ (F := fun n q => (W n q - u q) ^ 2 + dualMetric g₀ (fun q => W n q - u q) (fun q => W n q - u q) q)
      (fun n => ((hsub n).continuous.pow 2).add (dual_cont g₀ (hsub n) (hsub n)))
      (fun n q => add_nonneg (sq_nonneg _) (dual_nonneg g₀ (hsub n) q)) fun p => ?_
    have hz := ph_nonneg (k := k) (hs p)
    have hr : 0 < ρ p / 2 := half_pos (hρ p)
    have hss : Kb (ph (k := k) p p) (ρ p / 2) ⊆ Kb (ph (k := k) p p) (ρ p) := fun z hz =>
      ⟨Metric.closedBall_subset_closedBall (by linarith [hρ p]) hz.1, hz.2⟩
    have hK2 := hss.trans (hK p)
    obtain ⟨C, hC, hC2⟩ := I2 hμ hz hr hK2
    refine ⟨ps p '' Kb (ph (k := k) p p) (ρ p / 2), ps_nhds (hs p) (by rw [dist_self]; exact hr), ?_⟩
    have hT : Tendsto (fun n => C * ∑ q, ∫ z in Kb (ph (k := k) p p) (ρ p), (pd (Kb (ph (k := k) p p) (ρ p)) q (fun z => W n (ps p z)) z
        - pd (Kb (ph (k := k) p p) (ρ p)) q (U p) z) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_finset_sum Finset.univ (fun q _ => hUt p q)).const_mul C
      simpa using this
    refine squeeze_zero (fun n => integral_nonneg fun q => add_nonneg (sq_nonneg _) (dual_nonneg g₀ (hsub n) q)) (fun n => ?_) hT
    refine (hC2 _ (hsub n)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [JJ_norm hz hr ((sm_ps (hsub n) p).mono hK2)]
    refine Finset.sum_le_sum fun q _ => ?_
    have uq := Kb_uniq hz (hρ p)
    have uq2 := Kb_uniq hz hr
    have sW : ContDiffOn ℝ ∞ (fun z => W n (ps p z)) (Kb (ph (k := k) p p) (ρ p)) := (sm_ps (hW n) p).mono (hK p)
    have ic : IntegrableOn (fun z => (pd (Kb (ph (k := k) p p) (ρ p)) q (fun z => W n (ps p z)) z
        - pd (Kb (ph (k := k) p p) (ρ p)) q (U p) z) ^ 2) (Kb (ph (k := k) p p) (ρ p)) := by
      refine ContinuousOn.integrableOn_compact (Kb_compact _ _) ?_
      exact (((pd_smooth uq q sW).continuousOn).sub ((pd_smooth uq q (hU p)).continuousOn)).pow 2
    refine le_trans (le_of_eq ?_) (setIntegral_mono_set ic (Eventually.of_forall fun z => sq_nonneg _) hss.eventuallyLE)
    refine setIntegral_congr_fun (Kb_compact _ _).measurableSet fun z hz' => ?_
    congr 1
    have e1 : EqOn (fun z => W n (ps p z) - u (ps p z)) ((fun z => W n (ps p z)) - U p) (Kb (ph (k := k) p p) (ρ p / 2)) := by
      intro z hz'
      have hzT := hK p (hss hz')
      have h5 : dist (ph (k := k) p (ps p z)) (ph p p) < ρ p := by
        rw [ph_ps hzT]
        have := Metric.mem_closedBall.mp hz'.1
        linarith [hρ p]
      have := key p (ps p z) (ps_mem hzT) h5
      simp only [Pi.sub_apply]
      rw [this, ph_ps hzT]
    have e2 : pd (Kb (ph (k := k) p p) (ρ p / 2)) q (fun z => W n (ps p z) - u (ps p z)) z
        = pd (Kb (ph (k := k) p p) (ρ p / 2)) q ((fun z => W n (ps p z)) - U p) z := by
      cases q with
      | none => exact e1 hz'
      | some i => simp only [pd_some]; rw [fderivWithin_congr e1 (e1 hz')]
    rw [e2, pd_sub uq2 q (sW.mono hss) ((hU p).mono hss) hz', pd_mono hss uq2 q sW hz', pd_mono hss uq2 q (hU p) hz']

end Geo11
end DN
end

-- part 31
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section Blocks
variable {k : ℕ} {za : XX k} {R : ℝ}

/- operator of the form f, v ↦ ∫ A(∇f, ∇(η v)) -/
set_option maxHeartbeats 400000 in
noncomputable def Bl (za : XX k) (R : ℝ) (A : Fin (k+1) → Fin (k+1) → XX k → ℝ) (η : XX k → ℝ) : LL za R →L[ℝ] LL za R :=
  Op za R (fun i j => cm (Kb za R) (fun z => A i j z * η z)) +
  ∑ i, ∑ j, ent (β := fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R))) (some j) none
    (Mul (mK (Kb za R)) (cm (Kb za R) (fun z => A i j z * pd (Kb za R) (some i) η z)))

set_option maxHeartbeats 400000 in
lemma fd_mul {K : Set (XX k)} (hK : UniqueDiffOn ℝ K) {f h : XX k → ℝ} (hf : ContDiffOn ℝ ∞ f K) (hh : ContDiffOn ℝ ∞ h K) {z : XX k} (hz : z ∈ K) (v : XX k) :
    fderivWithin ℝ (fun z => f z * h z) K z v = f z * fderivWithin ℝ h K z v + h z * fderivWithin ℝ f K z v := by
  have h1 := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.mul (hh.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have h2 := h1.fderivWithin (hK z hz)
  have h3 : fderivWithin ℝ (fun z => f z * h z) K z = _ := h2
  rw [h3]; simp

set_option maxHeartbeats 400000 in
lemma Bl_JJ (hz : 0 ≤ za.1) (hR : 0 < R) {A : Fin (k+1) → Fin (k+1) → XX k → ℝ}
    (hA : ∀ i j, ContinuousOn (A i j) (Kb za R)) {η f w : XX k → ℝ} (hη : ContDiffOn ℝ ∞ η (Kb za R))
    (hf : ContDiffOn ℝ ∞ f (Kb za R)) (hw : ContDiffOn ℝ ∞ w (Kb za R)) :
    inner ℝ (Bl za R A η (JJ za R f)) (JJ za R w) = ∫ z in Kb za R, bf (Kb za R) A f (fun z => η z * w z) z := by
  have hK := Kb_uniq hz hR
  have hKc := Kb_compact za R
  have c1 : ∀ i j, ContinuousOn (fun z => A i j z * η z) (Kb za R) := fun i j => (hA i j).mul hη.continuousOn
  have c2 : ∀ i j, ContinuousOn (fun z => A i j z * pd (Kb za R) (some i) η z) (Kb za R) := fun i j => (hA i j).mul (pd_smooth hK (some i) hη).continuousOn
  have c3 : ∀ i j, ContinuousOn (fun z => (A i j z * pd (Kb za R) (some i) η z) * pd (Kb za R) (some j) f z * pd (Kb za R) none w z) (Kb za R) :=
    fun i j => ((c2 i j).mul (pd_smooth hK (some j) hf).continuousOn).mul (pd_smooth hK none hw).continuousOn
  have e : ∀ i j, inner ℝ (Mul (mK (Kb za R)) (cm (Kb za R) (fun z => A i j z * pd (Kb za R) (some i) η z)) (JJ za R f (some j))) (JJ za R w none)
      = ∫ z in Kb za R, (A i j z * pd (Kb za R) (some i) η z) * pd (Kb za R) (some j) f z * pd (Kb za R) none w z := by
    intro i j
    rw [JJ_apply, JJ_apply, Mul_tL, inner_tL, ← int_mK hKc.measurableSet]
    congr 1; ext z
    rw [ContinuousMap.mul_apply, cm_apply (c2 i j), cm_apply (pd_smooth hK _ hf).continuousOn, cm_apply (pd_smooth hK _ hw).continuousOn]
  have hbf : IntegrableOn (fun z => bf (Kb za R) (fun i j z => A i j z * η z) f w z) (Kb za R) := by
    refine pdbd hKc ?_
    unfold bf
    exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
      ((c1 i j).mul (pd_smooth hK (some j) hf).continuousOn).mul (pd_smooth hK (some i) hw).continuousOn
  rw [Bl, ContinuousLinearMap.add_apply, inner_add_left, Op_JJ hz hR c1 hf hw]
  simp only [ContinuousLinearMap.sum_apply, sum_inner, inner_ent]
  simp only [e]
  have s1 : ∀ i, ∑ j, ∫ z in Kb za R, (A i j z * pd (Kb za R) (some i) η z) * pd (Kb za R) (some j) f z * pd (Kb za R) none w z
      = ∫ z in Kb za R, ∑ j, (A i j z * pd (Kb za R) (some i) η z) * pd (Kb za R) (some j) f z * pd (Kb za R) none w z := fun i =>
    (integral_finset_sum _ (fun j _ => pdbd hKc (c3 i j))).symm
  simp only [s1]
  rw [← integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => pdbd hKc (c3 i j))),
    ← integral_add hbf (integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => pdbd hKc (c3 i j))))]
  refine setIntegral_congr_fun hKc.measurableSet fun z hz' => ?_
  simp only [bf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [fd_mul hK hη hw hz', pd_some, pd_some, pd_none]; ring

set_option maxHeartbeats 400000 in
lemma Bl_an {A : ℝ → Fin (k+1) → Fin (k+1) → XX k → ℝ} {η : ℝ → XX k → ℝ} {t₀ : ℝ}
    (h1 : ∀ i j, AnalyticAt ℝ (fun t => cm (Kb za R) (fun z => A t i j z * η t z)) t₀)
    (h2 : ∀ i j, AnalyticAt ℝ (fun t => cm (Kb za R) (fun z => A t i j z * pd (Kb za R) (some i) (η t) z)) t₀) :
    AnalyticAt ℝ (fun t => Bl za R (A t) (η t)) t₀ := by
  unfold Bl Op
  refine AnalyticAt.add ?_ ?_
  · refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact (((ent (β := fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R))) (some j) (some i)).comp (Mul (mK (Kb za R)))).analyticAt _).comp (h1 i j)
  · refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact (((ent (β := fun _ : Option (Fin (k+1)) => Lp ℝ 2 (mK (Kb za R))) (some j) none).comp (Mul (mK (Kb za R)))).analyticAt _).comp (h2 i j)

end Blocks
end DN
end

-- part 32
section

namespace DN
open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

section AnSqrt
variable {D : Type} [TopologicalSpace D] [CompactSpace D]

set_option maxHeartbeats 400000 in
lemma an_sqrt {G S : ℝ → C(D, ℝ)} {t₀ : ℝ} (hG : AnalyticAt ℝ G t₀) (hp : ∀ x, 0 < G t₀ x)
    (hS : ∀ᶠ t in 𝓝 t₀, ∀ x, S t x = √(G t x)) : AnalyticAt ℝ S t₀ := by
  let q : C(ℝ, ℝ) := ⟨Real.sqrt, Real.continuous_sqrt⟩
  have hS' : S =ᶠ[𝓝 t₀] fun t => q.comp (G t) := by
    filter_upwards [hS] with t ht
    ext x; exact ht x
  refine AnalyticAt.congr ?_ hS'.symm
  set s := q.comp (G t₀) with hs
  have hspos : ∀ x, 0 < s x := fun x => Real.sqrt_pos.mpr (hp x)
  let i : C(D, ℝ) := ⟨fun x => (2 * s x)⁻¹, (continuous_const.mul s.continuous).inv₀ (fun x => mul_ne_zero two_ne_zero (hspos x).ne')⟩
  let e : C(D, ℝ) ≃L[ℝ] C(D, ℝ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.mul ℝ C(D, ℝ) (s + s)) (ContinuousLinearMap.mul ℝ C(D, ℝ) i)
    (fun f => by
      ext x
      change (2 * s x)⁻¹ * ((s x + s x) * f x) = f x
      have := hspos x; field_simp; ring)
    (fun f => by
      ext x
      change (s x + s x) * ((2 * s x)⁻¹ * f x) = f x
      have := hspos x; field_simp; ring)
  let sq : C(D, ℝ) → C(D, ℝ) := fun y => y * y
  have hsa : AnalyticAt ℝ sq s := analyticAt_id.mul analyticAt_id
  have hd : HasStrictFDerivAt sq (e : C(D, ℝ) →L[ℝ] C(D, ℝ)) s := by
    have h1 := (hasStrictFDerivAt_id (𝕜 := ℝ) s).mul' (hasStrictFDerivAt_id (𝕜 := ℝ) s)
    refine HasStrictFDerivAt.congr_fderiv h1 ?_
    ext f x
    change s x * f x + f x * s x = (s x + s x) * f x
    ring
  let P := hd.toOpenPartialHomeomorph sq
  have hmem : s ∈ P.source := hd.mem_toOpenPartialHomeomorph_source
  have hPs : AnalyticAt ℝ P.symm (sq s) := P.analyticAt_symm' (i := e) hmem hsa hd.hasFDerivAt.fderiv
  have hsqs : ∀ᶠ t in 𝓝 t₀, sq (q.comp (G t)) = G t := by
    have h2 : ∀ᶠ g in 𝓝 (G t₀), ∀ x, 0 < g x := by
      have h3 : IsOpen {g : C(D, ℝ) | MapsTo g univ (Ioi 0)} := ContinuousMap.isOpen_setOf_mapsTo isCompact_univ isOpen_Ioi
      filter_upwards [h3.mem_nhds (fun x _ => hp x)] with g hg x using hg (mem_univ x)
    filter_upwards [hG.continuousAt.eventually h2] with t ht
    ext x
    exact Real.mul_self_sqrt (ht x).le
  have h4 : ContinuousAt (fun t => q.comp (G t)) t₀ := (ContinuousMap.continuous_postcomp q).continuousAt.comp hG.continuousAt
  have h5 : ∀ᶠ t in 𝓝 t₀, q.comp (G t) ∈ P.source := h4 (P.open_source.mem_nhds hmem)
  have h6 : (fun t => q.comp (G t)) =ᶠ[𝓝 t₀] fun t => P.symm (G t) := by
    filter_upwards [hsqs, h5] with t h7 h8
    have h9 := P.left_inv h8
    change P.symm (sq (q.comp (G t))) = _ at h9
    rw [h7] at h9; exact h9.symm
  refine AnalyticAt.congr ?_ h6.symm
  have h10 : sq s = G t₀ := hsqs.self_of_nhds
  rw [h10] at hPs
  exact hPs.comp hG

set_option maxHeartbeats 400000 in
lemma an_inv {G S : ℝ → C(D, ℝ)} {t₀ : ℝ} (hG : AnalyticAt ℝ G t₀)
    (hS : ∀ᶠ t in 𝓝 t₀, G t * S t = 1) : AnalyticAt ℝ S t₀ := by
  let u : C(D, ℝ)ˣ := ⟨G t₀, S t₀, hS.self_of_nhds, by rw [mul_comm]; exact hS.self_of_nhds⟩
  have h1 : AnalyticAt ℝ (Ring.inverse : C(D, ℝ) → C(D, ℝ)) (G t₀) := analyticAt_inverse (𝕜 := ℝ) u
  refine (h1.comp hG).congr ?_
  filter_upwards [hS] with t ht
  let u : C(D, ℝ)ˣ := ⟨G t, S t, ht, by rw [mul_comm]; exact ht⟩
  exact Ring.inverse_unit u

end AnSqrt

section ACs
variable {k : ℕ} {K : Set (XX k)} [CompactSpace ↥K] {J : Set ℝ}

set_option maxHeartbeats 400000 in
lemma coM {f h : XX k → ℝ} (hf : ContinuousOn f K) (hh : ContinuousOn h K) : ContinuousOn (fun z => f z * h z) K := hf.mul hh
set_option maxHeartbeats 400000 in
lemma coA {f h : XX k → ℝ} (hf : ContinuousOn f K) (hh : ContinuousOn h K) : ContinuousOn (fun z => f z + h z) K := hf.add hh
set_option maxHeartbeats 400000 in
lemma cm_mul {f h : XX k → ℝ} (hf : ContinuousOn f K) (hh : ContinuousOn h K) : cm K (fun z => f z * h z) = cm K f * cm K h := by
  ext z; rw [ContinuousMap.mul_apply, cm_apply (coM hf hh), cm_apply hf, cm_apply hh]
set_option maxHeartbeats 400000 in
lemma cm_add {f h : XX k → ℝ} (hf : ContinuousOn f K) (hh : ContinuousOn h K) : cm K (fun z => f z + h z) = cm K f + cm K h := by
  ext z; rw [ContinuousMap.add_apply, cm_apply (coA hf hh), cm_apply hf, cm_apply hh]

structure AC (K : Set (XX k)) [CompactSpace ↥K] (J : Set ℝ) (F : ℝ → XX k → ℝ) : Prop where
  sm : ∀ t ∈ J, ContDiffOn ℝ ∞ (F t) K
  an : ∀ q, AnalyticOnNhd ℝ (fun t => cm K (pd K q (F t))) J

variable (hK : UniqueDiffOn ℝ K) (hJ : IsOpen J) {F G : ℝ → XX k → ℝ}

set_option maxHeartbeats 400000 in
lemma pd_congr {f h : XX k → ℝ} (e : EqOn f h K) (q) : EqOn (pd K q f) (pd K q h) K := by
  intro z hz
  cases q with
  | none => exact e hz
  | some i => simp only [pd_some]; rw [fderivWithin_congr e (e hz)]

include hJ in
set_option maxHeartbeats 400000 in
lemma AC.congr (h : AC K J F) (e : ∀ t ∈ J, EqOn (G t) (F t) K) : AC K J G := by
  refine ⟨fun t ht => (h.sm t ht).congr (e t ht), fun q t ht => (h.an q t ht).congr ?_⟩
  filter_upwards [hJ.mem_nhds ht] with s hs
  exact (cm_congr (pd_congr (e s hs) q)).symm

set_option maxHeartbeats 400000 in
lemma AC.const {f : XX k → ℝ} (hf : ContDiffOn ℝ ∞ f K) : AC K J (fun _ => f) :=
  ⟨fun _ _ => hf, fun q t _ => analyticAt_const⟩

include hK hJ in
set_option maxHeartbeats 400000 in
lemma AC.add (hF : AC K J F) (hG : AC K J G) : AC K J (fun t z => F t z + G t z) := by
  refine ⟨fun t ht => (hF.sm t ht).add (hG.sm t ht), fun q t ht => ((hF.an q t ht).add (hG.an q t ht)).congr ?_⟩
  filter_upwards [hJ.mem_nhds ht] with s hs
  have a := (pd_smooth hK q (hF.sm s hs)).continuousOn
  have b := (pd_smooth hK q (hG.sm s hs)).continuousOn
  change cm K (pd K q (F s)) + cm K (pd K q (G s)) = _
  rw [← cm_add a b]
  refine cm_congr fun z hz => ?_
  cases q with
  | none => rfl
  | some i =>
    have h2 := ((hF.sm s hs).differentiableOn (by simp) z hz).hasFDerivWithinAt.add ((hG.sm s hs).differentiableOn (by simp) z hz).hasFDerivWithinAt
    have h3 : fderivWithin ℝ (fun z => F s z + G s z) K z = _ := h2.fderivWithin (hK z hz)
    simp only [pd_some]; rw [h3]; rfl

include hK hJ in
set_option maxHeartbeats 400000 in
lemma AC.mul (hF : AC K J F) (hG : AC K J G) : AC K J (fun t z => F t z * G t z) := by
  refine ⟨fun t ht => (hF.sm t ht).mul (hG.sm t ht), fun q t ht => ?_⟩
  cases q with
  | none =>
    refine ((hF.an none t ht).mul (hG.an none t ht)).congr ?_
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact (cm_mul (hF.sm s hs).continuousOn (hG.sm s hs).continuousOn).symm
  | some i =>
    refine (((hF.an none t ht).mul (hG.an (some i) t ht)).add ((hG.an none t ht).mul (hF.an (some i) t ht))).congr ?_
    filter_upwards [hJ.mem_nhds ht] with s hs
    have a := (hF.sm s hs).continuousOn
    have b := (hG.sm s hs).continuousOn
    have a' := (pd_smooth hK (some i) (hF.sm s hs)).continuousOn
    have b' := (pd_smooth hK (some i) (hG.sm s hs)).continuousOn
    change cm K (F s) * cm K (pd K (some i) (G s)) + cm K (G s) * cm K (pd K (some i) (F s)) = _
    rw [← cm_mul a b', ← cm_mul b a', ← cm_add (coM a b') (coM b a')]
    refine cm_congr fun z hz => ?_
    simp only [pd_some]
    exact (fd_mul hK (hF.sm s hs) (hG.sm s hs) hz _).symm

include hK hJ in
set_option maxHeartbeats 400000 in
lemma AC.sum {κ : Type*} (s : Finset κ) {F : κ → ℝ → XX k → ℝ} (h : ∀ a, AC K J (F a)) : AC K J (fun t z => ∑ a ∈ s, F a t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AC.const (f := fun _ => (0:ℝ)) contDiffOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact AC.add hK hJ (h a) ih

include hK hJ in
set_option maxHeartbeats 400000 in
lemma AC.prod {κ : Type*} (s : Finset κ) {F : κ → ℝ → XX k → ℝ} (h : ∀ a, AC K J (F a)) : AC K J (fun t z => ∏ a ∈ s, F a t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AC.const (f := fun _ => (1:ℝ)) contDiffOn_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]; exact AC.mul hK hJ (h a) ih

include hK hJ in
set_option maxHeartbeats 400000 in
lemma AC.det {n : Type*} [Fintype n] [DecidableEq n] {G : ℝ → XX k → Matrix n n ℝ} (h : ∀ i j, AC K J (fun t z => G t z i j)) :
    AC K J (fun t z => (G t z).det) := by
  simp only [Matrix.det_apply']
  exact AC.sum hK hJ _ fun σ => AC.mul hK hJ (AC.const contDiffOn_const) (AC.prod hK hJ _ fun i => h _ _)

include hK hJ in
/- derivative rule for one-variable functions -/
set_option maxHeartbeats 400000 in
lemma AC.chain {φ : ℝ → ℝ} {ψ : ℝ → XX k → ℝ} (hF : AC K J F) (hs : ∀ t ∈ J, ContDiffOn ℝ ∞ (fun z => φ (F t z)) K)
    (hd : ∀ t ∈ J, ∀ z ∈ K, HasDerivAt φ (ψ t z) (F t z)) (hψ : ∀ t ∈ J, ContinuousOn (ψ t) K)
    (h0 : AnalyticOnNhd ℝ (fun t => cm K (fun z => φ (F t z))) J) (h1 : AnalyticOnNhd ℝ (fun t => cm K (ψ t)) J) :
    AC K J (fun t z => φ (F t z)) := by
  refine ⟨hs, fun q t ht => ?_⟩
  cases q with
  | none => exact h0 t ht
  | some i =>
    refine ((h1 t ht).mul (hF.an (some i) t ht)).congr ?_
    filter_upwards [hJ.mem_nhds ht] with s hs'
    change cm K (ψ s) * cm K (pd K (some i) (F s)) = _
    rw [← cm_mul (hψ s hs') (pd_smooth hK (some i) (hF.sm s hs')).continuousOn]
    refine cm_congr fun z hz => ?_
    have h2 := (hd s hs' z hz).comp_hasFDerivWithinAt z ((hF.sm s hs').differentiableOn (by simp) z hz).hasFDerivWithinAt
    have h3 : fderivWithin ℝ (fun z => φ (F s z)) K z = _ := h2.fderivWithin (hK z hz)
    simp only [pd_some]; rw [h3]; rfl

include hK hJ in
set_option maxHeartbeats 400000 in
lemma AC.inv (hF : AC K J F) (hp : ∀ t ∈ J, ∀ z ∈ K, F t z ≠ 0) : AC K J (fun t z => (F t z)⁻¹) := by
  have c : ∀ t ∈ J, ContinuousOn (fun z => (F t z)⁻¹) K := fun t ht => (hF.sm t ht).continuousOn.inv₀ (hp t ht)
  have h0 : AnalyticOnNhd ℝ (fun t => cm K (fun z => (F t z)⁻¹)) J := by
    intro t ht
    refine an_inv (hF.an none t ht) ?_
    filter_upwards [hJ.mem_nhds ht] with s hs
    change cm K (F s) * _ = 1
    rw [← cm_mul (hF.sm s hs).continuousOn (c s hs)]
    ext z
    rw [cm_apply (coM (hF.sm s hs).continuousOn (c s hs))]
    exact mul_inv_cancel₀ (hp s hs z z.2)
  refine AC.chain hK hJ (φ := fun x => x⁻¹) (ψ := fun t z => (-1) * ((F t z)⁻¹ * (F t z)⁻¹)) hF (fun t ht => (hF.sm t ht).inv (hp t ht)) (fun t ht z hz => ?_)
    (fun t ht => continuousOn_const.mul ((c t ht).mul (c t ht))) h0 ?_
  · refine (hasDerivAt_inv (hp t ht z hz)).congr_deriv ?_
    have := hp t ht z hz; field_simp
  · intro t ht
    refine ((analyticAt_const (v := cm K (fun _ => (-1:ℝ)))).mul ((h0 t ht).mul (h0 t ht))).congr ?_
    filter_upwards [hJ.mem_nhds ht] with s hs
    change cm K (fun _ => (-1:ℝ)) * (cm K (fun z => (F s z)⁻¹) * cm K (fun z => (F s z)⁻¹)) = _
    rw [← cm_mul (c s hs) (c s hs), ← cm_mul continuousOn_const (coM (c s hs) (c s hs))]

include hK hJ in
set_option maxHeartbeats 400000 in
lemma AC.sqrt (hF : AC K J F) (hp : ∀ t ∈ J, ∀ z ∈ K, 0 < F t z) : AC K J (fun t z => √(F t z)) := by
  have c : ∀ t ∈ J, ContinuousOn (fun z => √(F t z)) K := fun t ht => (hF.sm t ht).continuousOn.sqrt
  have h0 : AnalyticOnNhd ℝ (fun t => cm K (fun z => √(F t z))) J := by
    intro t ht
    refine an_sqrt (hF.an none t ht) (fun x => ?_) ?_
    · rw [cm_apply (pd_smooth hK none (hF.sm t ht)).continuousOn]; exact hp t ht x x.2
    · filter_upwards [hJ.mem_nhds ht] with s hs x
      rw [cm_apply (pd_smooth hK none (hF.sm s hs)).continuousOn, cm_apply (c s hs)]; rfl
  have c2 : ∀ t ∈ J, ContinuousOn (fun z => 2 * √(F t z)) K := fun t ht => continuousOn_const.mul (c t ht)
  have p2 : ∀ t ∈ J, ∀ z ∈ K, 2 * √(F t z) ≠ 0 := fun t ht z hz => by have := Real.sqrt_pos.mpr (hp t ht z hz); positivity
  have c3 : ∀ t ∈ J, ContinuousOn (fun z => (2 * √(F t z))⁻¹) K := fun t ht => (c2 t ht).inv₀ (p2 t ht)
  refine AC.chain hK hJ (φ := Real.sqrt) (ψ := fun t z => (2 * √(F t z))⁻¹) hF (fun t ht => (hF.sm t ht).sqrt (fun z hz => (hp t ht z hz).ne')) (fun t ht z hz => ?_)
    c3 h0 ?_
  · simpa using Real.hasDerivAt_sqrt (hp t ht z hz).ne'
  · intro t ht
    refine an_inv ((analyticAt_const (v := cm K (fun _ => (2:ℝ)))).mul (h0 t ht)) ?_
    filter_upwards [hJ.mem_nhds ht] with s hs
    change cm K (fun _ => (2:ℝ)) * cm K (fun z => √(F s z)) * cm K (fun z => (2 * √(F s z))⁻¹) = 1
    rw [← cm_mul continuousOn_const (c s hs), ← cm_mul (c2 s hs) (c3 s hs)]
    ext z
    rw [cm_apply (coM (c2 s hs) (c3 s hs))]
    exact mul_inv_cancel₀ (p2 s hs z z.2)

end ACs

/- pointwise convergence of Taylor sums gives analyticity -/
set_option maxHeartbeats 400000 in
lemma an_series {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {f : ℝ → Y} {c : ℕ → Y} {t₀ r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Metric.ball t₀ r, Tendsto (fun N => ∑ m ∈ Finset.range N, (t - t₀) ^ m • c m) atTop (𝓝 (f t))) : AnalyticAt ℝ f t₀ := by
  let p : FormalMultilinearSeries ℝ ℝ Y := fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  have hp : ∀ n, p.coeff n = c n := fun n => by simp [p, FormalMultilinearSeries.coeff]
  refine ⟨p, hasFPowerSeriesAt_iff'.mpr ?_⟩
  have h1 := h (t₀ + r/2) (by rw [Metric.mem_ball, Real.dist_eq]; rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith)
  simp only [add_sub_cancel_left] at h1
  have h2 : Tendsto (fun N => (r/2) ^ N • c N) atTop (𝓝 0) := by
    have := (h1.comp (tendsto_add_atTop_nat 1)).sub h1
    simpa [Finset.sum_range_succ, Function.comp_def] using this
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ h2).exists_norm_le
  have hB' : ∀ n, (r/2) ^ n * ‖c n‖ ≤ B := fun n => by
    have := hB _ (mem_range_self n)
    rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at this
  filter_upwards [Metric.ball_mem_nhds t₀ (show 0 < r/4 by linarith)] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  simp only [hp]
  have h3 : Summable (fun n => (t - t₀) ^ n • c n) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n => B * (1/2:ℝ) ^ n) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B) (Eventually.of_forall fun n => ?_)
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have e1 : |t - t₀| ^ n ≤ (r/4) ^ n := pow_le_pow_left₀ (abs_nonneg _) ht.le n
    have e2 : (r/4) ^ n = (1/2:ℝ) ^ n * (r/2) ^ n := by rw [← mul_pow]; congr 1; ring
    calc |t - t₀| ^ n * ‖c n‖ ≤ (r/4) ^ n * ‖c n‖ := mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
      _ = (1/2:ℝ) ^ n * ((r/2) ^ n * ‖c n‖) := by rw [e2]; ring
      _ ≤ (1/2:ℝ) ^ n * B := mul_le_mul_of_nonneg_left (hB' n) (by positivity)
      _ = _ := by ring
  have h4 := h t (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  exact (h3.hasSum_iff_tendsto_nat).mpr h4

end DN
end

-- part 33
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm IsAnalyticFamily)

section Geo12
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

set_option maxHeartbeats 400000 in
def dq : Option (Fin (k+1)) → ℕ
  | none => 0
  | some _ => 1

set_option maxHeartbeats 400000 in
noncomputable def vq : (q : Option (Fin (k+1))) → Fin (dq q) → E k
  | none => fun _ => 0
  | some i => fun _ => EuclideanSpace.single i 1

set_option maxHeartbeats 400000 in
lemma vq_norm (q : Option (Fin (k+1))) (a) : ‖vq q a‖ ≤ 1 := by
  cases q with
  | none => simp [vq]
  | some i => simp [vq]

set_option maxHeartbeats 400000 in
lemma pd_it {p : M} {K : Set (XX k)} (hK : K ⊆ Ta p) (hU : UniqueDiffOn ℝ K) {h : E k → ℝ}
    (hh : ContDiffOn ℝ ∞ h (extChartAt (𝓡∂ (k+1)) p).target) (q : Option (Fin (k+1))) {z : XX k} (hz : z ∈ K) :
    pd K q (fun z => h (io k z)) z = iteratedFDerivWithin ℝ (dq q) h (extChartAt (𝓡∂ (k+1)) p).target (io k z) (vq q) := by
  have hzT : io k z ∈ (extChartAt (𝓡∂ (k+1)) p).target := hK hz
  cases q with
  | none =>
    exact (iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := h) (s := (extChartAt (𝓡∂ (k+1)) p).target) (x := io k z) (fun _ => (0 : E k))).symm
  | some i =>
    have h1 : HasFDerivWithinAt (fun z => h (io k z)) ((fderivWithin ℝ h (extChartAt (𝓡∂ (k+1)) p).target (io k z)).comp (io k : XX k →L[ℝ] E k)) K z :=
      ((hh.differentiableOn (by simp) _ hzT).hasFDerivWithinAt).comp z (io k).hasFDerivAt.hasFDerivWithinAt (fun _ h => hK h)
    refine Eq.trans ?_ (iteratedFDerivWithin_one_apply (𝕜 := ℝ) (f := h) (uniqueDiffOn_extChartAt_target p _ hzT) (fun _ => (EuclideanSpace.single i 1 : E k))).symm
    rw [pd_some, h1.fderivWithin (hU z hz)]
    simp [io_ee]

variable {J : Set ℝ} (hJ : IsOpen J) {g : ℝ → MetricTensor (k := k) (M := M)} (hg : IsAnalyticFamily J g)
  {p : M} {K : Set (XX k)} [CompactSpace ↥K] (hK : K ⊆ Ta p) (hU : UniqueDiffOn ℝ K)

include hJ hg hK hU in
set_option maxHeartbeats 400000 in
lemma AC_metric (i j : Fin (k+1)) : AC K J (fun t z => chartMetric (g t) p (io k z) i j) := by
  refine ⟨fun t _ => (cmz_smooth (g t) p i j).mono hK, fun q t₀ ht₀ => ?_⟩
  obtain ⟨r, hr, h⟩ := hg t₀ ht₀
  obtain ⟨a, ha, hT⟩ := h p i j
  obtain ⟨r', hr', hrJ⟩ := Metric.isOpen_iff.mp hJ t₀ ht₀
  have hKc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hsub : io k '' K ⊆ (extChartAt (𝓡∂ (k+1)) p).target := by rintro _ ⟨z, hz, rfl⟩; exact hK hz
  have hsm : ∀ m, ContDiffOn ℝ ∞ (fun z => a m (io k z)) K := fun m => (ha m).comp (io k).contDiff.contDiffOn (fun z hz => hK hz)
  refine an_series (r := min r r') (c := fun m => cm K (pd K q (fun z => a m (io k z)))) (lt_min hr hr') fun t ht => ?_
  have ht1 : t ∈ J ∩ Metric.ball t₀ r := ⟨hrJ (Metric.ball_subset_ball (min_le_right _ _) ht), Metric.ball_subset_ball (min_le_left _ _) ht⟩
  have h2 := hT t ht1 (dq q) _ hsub (hKc.image (io k).continuous)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h2 (ε/2) (half_pos hε))
  refine ⟨N, fun n hn => lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun z => ?_) (half_lt_self hε)⟩
  have h3 := hN n hn (io k z) ⟨z, z.2, rfl⟩
  have h4 : ∀ m, cm K (pd K q (fun z => a m (io k z))) z = iteratedFDerivWithin ℝ (dq q) (a m) (extChartAt (𝓡∂ (k+1)) p).target (io k z) (vq q) := fun m => by
    rw [cm_apply (pd_smooth hU q (hsm m)).continuousOn, pd_it hK hU (ha m) q z.2]
  rw [ContinuousMap.sum_apply]
  simp only [ContinuousMap.smul_apply, h4]
  rw [cm_apply (pd_smooth hU q ((cmz_smooth (g t) p i j).mono hK)).continuousOn, pd_it hK hU (chartMetric_smooth (g t) p i j) q z.2, dist_comm]
  rw [dist_eq_norm] at h3 ⊢
  have h5 := (iteratedFDerivWithin ℝ (dq q) (fun z => chartMetric (g t) p z i j) (extChartAt (𝓡∂ (k+1)) p).target (io k z) -
    ∑ m ∈ Finset.range n, (t - t₀) ^ m • iteratedFDerivWithin ℝ (dq q) (a m) (extChartAt (𝓡∂ (k+1)) p).target (io k z)).le_opNorm (vq q)
  have h6 : ∏ a, ‖vq q a‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun a _ => vq_norm q a)
  have h7 := h5.trans (mul_le_of_le_one_right (norm_nonneg _) h6)
  simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply] at h7
  exact h7.trans h3.le

include hJ hg hK hU in
set_option maxHeartbeats 400000 in
lemma AC_aa (i j : Fin (k+1)) : AC K J (fun t z => aa (g t) p i j z) := by
  have hm := AC_metric hJ hg hK hU
  have hd := AC.det hU hJ hm
  have hp : ∀ t ∈ J, ∀ z ∈ K, 0 < (chartMetric (g t) p (io k z)).det := fun t _ z hz => (chartMetric_posDef (g t) p (hK hz)).det_pos
  have hadj : AC K J (fun t z => ((chartMetric (g t) p (io k z)).updateRow j (Pi.single i 1)).det) := by
    refine AC.det hU hJ fun a b => ?_
    by_cases h : a = j
    · subst h
      simp only [Matrix.updateRow_self]
      exact AC.const contDiffOn_const
    · simp only [Matrix.updateRow_ne h]
      exact hm a b
  refine AC.congr hJ (AC.mul hU hJ (AC.sqrt hU hJ hd hp) (AC.mul hU hJ (AC.inv hU hJ hd fun t ht z hz => (hp t ht z hz).ne') hadj)) fun t ht z hz => ?_
  simp only [aa, vd, volumeDensity, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply, Ring.inverse_eq_inv']

/- square root of the ratio of the tangential determinants -/
set_option maxHeartbeats 400000 in
noncomputable def bb (g₀ g : MetricTensor (k := k) (M := M)) (p : M) (z : XX k) : ℝ :=
  √(((chartMetric g₀ p (io k z)).submatrix Fin.succ Fin.succ).det * (((chartMetric g p (io k z)).submatrix Fin.succ Fin.succ).det)⁻¹)

set_option maxHeartbeats 400000 in
lemma sub_pos' (g : MetricTensor (k := k) (M := M)) {p : M} {z : XX k} (hz : z ∈ Ta p) : 0 < ((chartMetric g p (io k z)).submatrix Fin.succ Fin.succ).det :=
  ((chartMetric_posDef g p hz).submatrix (Fin.succ_injective _)).det_pos

set_option maxHeartbeats 400000 in
lemma bb_smooth (g₀ g : MetricTensor (k := k) (M := M)) (p : M) : ContDiffOn ℝ ∞ (bb g₀ g p) (Ta p) := by
  have h1 : ∀ g : MetricTensor (k := k) (M := M), ContDiffOn ℝ ∞ (fun z => ((chartMetric g p (io k z)).submatrix Fin.succ Fin.succ).det) (Ta p) :=
    fun g => det_smooth fun i j => cmz_smooth g p _ _
  exact ((h1 g₀).mul ((h1 g).inv fun z hz => (sub_pos' g hz).ne')).sqrt fun z hz => (mul_pos (sub_pos' g₀ hz) (inv_pos.mpr (sub_pos' g hz))).ne'

include hJ hg hK hU in
set_option maxHeartbeats 400000 in
lemma AC_bb (g₀ : MetricTensor (k := k) (M := M)) : AC K J (fun t z => bb g₀ (g t) p z) := by
  have hm := AC_metric hJ hg hK hU
  have hd : AC K J (fun t z => ((chartMetric (g t) p (io k z)).submatrix Fin.succ Fin.succ).det) := AC.det hU hJ fun a b => hm _ _
  have h0 : ContDiffOn ℝ ∞ (fun z => ((chartMetric g₀ p (io k z)).submatrix Fin.succ Fin.succ).det) K :=
    (det_smooth fun i j => cmz_smooth g₀ p _ _).mono hK
  exact AC.sqrt hU hJ (AC.mul hU hJ (AC.const h0) (AC.inv hU hJ hd fun t _ z hz => (sub_pos' (g t) (hK hz)).ne'))
    fun t _ z hz => mul_pos (sub_pos' g₀ (hK hz)) (inv_pos.mpr (sub_pos' (g t) (hK hz)))

set_option maxHeartbeats 400000 in
lemma bb_ratio (g₀ g : MetricTensor (k := k) (M := M)) {p q : M} (hq : q ∈ (extChartAt (𝓡∂ (k+1)) p).source) (hb : q ∈ (𝓡∂ (k+1)).boundary M) :
    bb g₀ g p (ph p q) = boundaryDensity g₀ q / boundaryDensity g q := by
  rw [bd_ratio g g₀ hq hb, bb, io_ph, div_eq_mul_inv]; rfl

end Geo12
end DN
end

-- part 34
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm IsAnalyticFamily)

section Geo13
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]

/- finite atlas of half balls with a subordinate partition of unity -/
structure Atl (k m : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M] where
  p : Fin m → M
  z : Fin m → XX k
  R : Fin m → ℝ
  hz : ∀ a, 0 ≤ (z a).1
  hR : ∀ a, 0 < R a
  hK : ∀ a, Kb (z a) (R a) ⊆ Ta (p a)
  χ : Fin m → M → ℝ
  sm : ∀ a, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (χ a)
  sum : ∀ q, ∑ a, χ a q = 1
  supp : ∀ a, ∀ q ∈ tsupport (χ a), q ∈ (extChartAt (𝓡∂ (k+1)) (p a)).source ∧ dist (ph (k := k) (p a) q) (z a) < R a

set_option maxHeartbeats 400000 in
lemma exists_atl [T2Space M] [CompactSpace M] : ∃ m, Nonempty (Atl k m M) := by
  have h0 : ∀ p : M, ∃ R, 0 < R ∧ Kb (ph (k := k) p p) R ⊆ Ta p := fun p => by
    obtain ⟨R, h1, h2, -⟩ := ex_R (k := k) (mem_extChartAt_source (I := 𝓡∂ (k+1)) p) (S := univ) univ_mem
    exact ⟨R, h1, h2⟩
  choose R hR hK using h0
  let U : M → Set M := fun p => (extChartAt (𝓡∂ (k+1)) p).source ∩ ph (k := k) p ⁻¹' Metric.ball (ph p p) (R p)
  have hU : ∀ p, IsOpen (U p) := fun p => (ph_cont p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hpU : ∀ p, p ∈ U p := fun p => ⟨mem_extChartAt_source p, Metric.mem_ball_self (hR p)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun p _ => (hU p).mem_nhds (hpU p))
  let e := t.equivFin
  have hcov : (univ : Set M) ⊆ ⋃ a : Fin t.card, U (e.symm a) := by
    intro q hq
    obtain ⟨p, hp, hq'⟩ := mem_iUnion₂.mp (ht.2 hq)
    exact mem_iUnion.mpr ⟨e ⟨p, hp⟩, by simpa using hq'⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ (k+1)) isClosed_univ (fun a : Fin t.card => U (e.symm a)) (fun a => hU _) hcov
  refine ⟨t.card, ⟨{ p := fun a => e.symm a, z := fun a => ph (e.symm a : M) (e.symm a : M), R := fun a => R (e.symm a), hz := fun a => ph_nonneg (mem_extChartAt_source _), hR := fun a => hR _, hK := fun a => hK _, χ := fun a => f a, sm := fun a => (f a).contMDiff, sum := fun q => ?_, supp := fun a q hq => hf a hq }⟩⟩
  have := f.sum_eq_one (mem_univ q)
  rwa [finsum_eq_sum_of_fintype] at this

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ)

set_option maxHeartbeats 400000 in
lemma dd_add {h h' : M → ℝ} (hh : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h) (hh' : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h') (q : M) (i) :
    dd (k := k) q (fun q => h q + h' q) q i = dd q h q i + dd q h' q i := by
  have hq := (extChartAt (𝓡∂ (k+1)) q).map_source (mem_extChartAt_source q)
  have h1 := ((sm_chart hh q).differentiableOn (by simp) _ hq).hasFDerivWithinAt.add ((sm_chart hh' q).differentiableOn (by simp) _ hq).hasFDerivWithinAt
  have h2 : fderivWithin ℝ ((fun q => h q + h' q) ∘ (extChartAt (𝓡∂ (k+1)) q).symm) (extChartAt (𝓡∂ (k+1)) q).target (extChartAt (𝓡∂ (k+1)) q q) = _ :=
    h1.fderivWithin (uniqueDiffOn_extChartAt_target q _ hq)
  unfold dd; rw [h2]; rfl

include hμ in
set_option maxHeartbeats 400000 in
lemma form_add (g : MetricTensor (k := k) (M := M)) {f h h' : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hh : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h) (hh' : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ h') :
    dirichletForm μ g₀ g f (fun q => h q + h' q) = dirichletForm μ g₀ g f h + dirichletForm μ g₀ g f h' := by
  have := mu_fin hμ
  rw [form_ig, form_ig, form_ig, ← integral_add (cInt (ig_cont g₀ g hf hh)) (cInt (ig_cont g₀ g hf hh'))]
  congr 1; ext q
  unfold ig
  rw [← mul_add]; congr 1
  simp only [dual_def, dd_add hh hh', mul_add, Finset.sum_add_distrib]

include hμ in
set_option maxHeartbeats 400000 in
lemma form_sum (g : MetricTensor (k := k) (M := M)) {f : M → ℝ} {κ : Type} (s : Finset κ) {h : κ → M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hh : ∀ a, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (h a)) :
    dirichletForm μ g₀ g f (fun q => ∑ a ∈ s, h a q) = ∑ a ∈ s, dirichletForm μ g₀ g f (h a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [form_ig]
    simp [ig_zero_right g₀ g f (h := fun _ => 0) (EventuallyEq.refl _ _)]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [form_add hμ g (h := h a) (h' := fun q => ∑ a ∈ s, h a q) hf (hh a) (contMDiff_finsetSum fun a _ => hh a), ih]

namespace Atl
variable {m : ℕ} (T : Atl k m M)

set_option maxHeartbeats 400000 in
abbrev LG : Type := PiLp 2 (fun a : Fin m => LL (T.z a) (T.R a))

set_option maxHeartbeats 400000 in
noncomputable def GJ (w : M → ℝ) : T.LG := WithLp.toLp 2 (fun a => JJ (T.z a) (T.R a) (fun z => w (ps (T.p a) z)))

set_option maxHeartbeats 400000 in
lemma GJ_apply (w : M → ℝ) (a) : T.GJ w a = JJ (T.z a) (T.R a) (fun z => w (ps (T.p a) z)) := rfl

set_option maxHeartbeats 400000 in
lemma sK {w : M → ℝ} (hw : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w) (a) : ContDiffOn ℝ ∞ (fun z => w (ps (k := k) (T.p a) z)) (Kb (T.z a) (T.R a)) :=
  (sm_ps hw _).mono (T.hK a)

set_option maxHeartbeats 400000 in
lemma GJ_add {w w' : M → ℝ} (hw : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w) (hw' : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w') : T.GJ (w + w') = T.GJ w + T.GJ w' := by
  ext1 a
  exact JJ_add (T.hz a) (T.hR a) (T.sK hw a) (T.sK hw' a)

set_option maxHeartbeats 400000 in
lemma GJ_smul {w : M → ℝ} (c : ℝ) (hw : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w) : T.GJ (c • w) = c • T.GJ w := by
  ext1 a
  exact JJ_smul (T.hz a) (T.hR a) c (T.sK hw a)

set_option maxHeartbeats 400000 in
lemma GJ_sub {w w' : M → ℝ} (hw : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w) (hw' : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w') : T.GJ (fun q => w q - w' q) = T.GJ w - T.GJ w' := by
  ext1 a
  exact JJ_sub (T.hz a) (T.hR a) (T.sK hw a) (T.sK hw' a)

set_option maxHeartbeats 400000 in
lemma supp0 {a} {q : M} (h : q ∉ ps (T.p a) '' Kb (T.z a) (T.R a)) : T.χ a q = 0 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := T.supp a q (subset_tsupport _ hne)
  exact h ((mem_ps (T.hK a) h1).mpr ⟨Metric.mem_closedBall.mpr h2.le, ph_nonneg h1⟩)

set_option maxHeartbeats 400000 in
lemma cov (q : M) : ∃ a, q ∈ ps (T.p a) '' Kb (T.z a) (T.R a) := by
  by_contra h
  push Not at h
  have := T.sum q
  rw [Finset.sum_eq_zero fun a _ => T.supp0 (h a)] at this
  exact zero_ne_one this

include hμ in
set_option maxHeartbeats 400000 in
lemma GJ_le : ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → ‖T.GJ w‖ ^ 2 ≤ C * En g₀ μ w := by
  choose C hC h using fun a => I1 hμ (T.hz a) (T.hR a) (T.hK a)
  refine ⟨∑ a, C a + 1, by have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => (hC a).le); positivity, fun w hw => ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, add_mul, Finset.sum_mul, one_mul]
  have h1 : 0 ≤ En g₀ μ w := integral_nonneg fun q => add_nonneg (sq_nonneg _) (dual_nonneg g₀ hw q)
  exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun a _ => h a w hw) h1

include hμ in
set_option maxHeartbeats 400000 in
lemma le_GJ : ∃ C, 0 < C ∧ ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → En g₀ μ w ≤ C * ‖T.GJ w‖ ^ 2 := by
  have := mu_fin hμ
  choose C hC h using fun a => I2 hμ (T.hz a) (T.hR a) (T.hK a)
  have h0 := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => (hC a).le)
  refine ⟨∑ a, C a + 1, by positivity, fun w hw => ?_⟩
  have hF : Continuous (fun q => w q ^ 2 + dualMetric g₀ w w q) := (hw.continuous.pow 2).add (dual_cont g₀ hw hw)
  have hF0 : ∀ q, 0 ≤ w q ^ 2 + dualMetric g₀ w w q := fun q => add_nonneg (sq_nonneg _) (dual_nonneg g₀ hw q)
  have key : ∀ s : Finset (Fin m), ∫ q in ⋃ a ∈ s, ps (T.p a) '' Kb (T.z a) (T.R a), w q ^ 2 + dualMetric g₀ w w q ∂μ ≤ ∑ a ∈ s, C a * ‖T.GJ w a‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (union_le (cInt hF) hF0 _ _).trans (add_le_add (h a w hw) ih)
  have h1 := key Finset.univ
  have h2 : ⋃ a ∈ (Finset.univ : Finset (Fin m)), ps (T.p a) '' Kb (T.z a) (T.R a) = univ := by
    ext q; simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_univ, iff_true]; exact T.cov q
  rw [h2, Measure.restrict_univ] at h1
  refine h1.trans ?_
  have h3 : ∀ a, ‖T.GJ w a‖ ^ 2 ≤ ‖T.GJ w‖ ^ 2 := fun a => by
    rw [PiLp.norm_sq_eq_of_L2 _ (T.GJ w)]; exact Finset.single_le_sum (f := fun a => ‖T.GJ w a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  calc _ ≤ ∑ a, C a * ‖T.GJ w‖ ^ 2 := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h3 a) (hC a).le
    _ ≤ _ := by rw [← Finset.sum_mul]; nlinarith [sq_nonneg ‖T.GJ w‖]

/- glued multiplier -/
set_option maxHeartbeats 400000 in
noncomputable def mm (e : Fin m → XX k → ℝ) (q : M) : ℝ := ∑ a, T.χ a q * e a (ph (T.p a) q)

set_option maxHeartbeats 400000 in
lemma mm1 (q : M) : T.mm (fun _ _ => 1) q = 1 := by simp [mm, T.sum q]

set_option maxHeartbeats 400000 in
lemma piece_smooth {e : XX k → ℝ} (a) (he : ContDiffOn ℝ ∞ e (Ta (T.p a))) : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (fun q => T.χ a q * e (ph (T.p a) q)) := by
  refine contMDiff_of_tsupport fun q hq => ?_
  have h1 := T.supp a q (tsupport_mul_subset_left hq)
  exact (T.sm a q).mul (cma_ph h1.1 h1.2 (he.mono (T.hK a)))

set_option maxHeartbeats 400000 in
lemma mm_smooth {e : Fin m → XX k → ℝ} (he : ∀ a, ContDiffOn ℝ ∞ (e a) (Ta (T.p a))) : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (T.mm e) :=
  contMDiff_finsetSum fun a _ => T.piece_smooth a (he a)

set_option maxHeartbeats 400000 in
noncomputable def GO (g : MetricTensor (k := k) (M := M)) (e : Fin m → XX k → ℝ) : T.LG →L[ℝ] T.LG :=
  ∑ a, ent (β := fun a : Fin m => LL (T.z a) (T.R a)) a a (Bl (T.z a) (T.R a) (aa g (T.p a)) (fun z => T.χ a (ps (T.p a) z) * e a z))

include hμ in
set_option maxHeartbeats 400000 in
lemma GO_form (g : MetricTensor (k := k) (M := M)) {e : Fin m → XX k → ℝ} (he : ∀ a, ContDiffOn ℝ ∞ (e a) (Ta (T.p a)))
    {f v : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hv : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ v) :
    inner ℝ (T.GO g e (T.GJ f)) (T.GJ v) = dirichletForm μ g₀ g f (fun q => T.mm e q * v q) := by
  simp only [GO, ContinuousLinearMap.sum_apply, sum_inner, inner_ent, GJ_apply, mm, Finset.sum_mul]
  rw [form_sum hμ g _ (h := fun a q => T.χ a q * e a (ph (T.p a) q) * v q) hf (fun a => (T.piece_smooth a (he a)).mul hv)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Bl_JJ (T.hz a) (T.hR a) (fun i j => ((aa_smooth g _ i j).mono (T.hK a)).continuousOn) ((T.sK (T.sm a) a).mul ((he a).mono (T.hK a))) (T.sK hf a) (T.sK hv a),
    form_loc hμ g (h := fun q => T.χ a q * e a (ph (T.p a) q) * v q) (T.hz a) (T.hR a) (T.hK a) hf ((T.piece_smooth a (he a)).mul hv) (fun q hq => by simp [T.supp0 hq])]
  refine setIntegral_congr_fun (Kb_compact _ _).measurableSet fun z hz => ?_
  refine bf_congr (fun _ _ => rfl) (fun z hz => ?_) hz
  simp only [ph_ps (T.hK a hz)]

set_option maxHeartbeats 400000 in
lemma GO_an {J : Set ℝ} (hJ : IsOpen J) {g : ℝ → MetricTensor (k := k) (M := M)} (hg : IsAnalyticFamily J g) {e : ℝ → Fin m → XX k → ℝ}
    (he : ∀ a, AC (Kb (T.z a) (T.R a)) J (fun t => e t a)) : AnalyticOnNhd ℝ (fun t => T.GO (g t) (e t)) J := by
  intro t₀ ht₀
  refine Finset.analyticAt_fun_sum _ fun a _ => ?_
  have hU := Kb_uniq (T.hz a) (T.hR a)
  have hχ : AC (Kb (T.z a) (T.R a)) J (fun t z => T.χ a (ps (T.p a) z) * e t a z) := AC.mul hU hJ (AC.const (T.sK (T.sm a) a)) (he a)
  have hA := AC_aa hJ hg (T.hK a) hU
  have h := Bl_an (za := T.z a) (R := T.R a) (A := fun t => aa (g t) (T.p a)) (η := fun t z => T.χ a (ps (T.p a) z) * e t a z) (t₀ := t₀)
    (fun i j => (AC.mul hU hJ (hA i j) hχ).an none t₀ ht₀)
    (fun i j => by
      refine (((hA i j).an none t₀ ht₀).mul (hχ.an (some i) t₀ ht₀)).congr ?_
      filter_upwards [hJ.mem_nhds ht₀] with s hs
      exact (cm_mul ((hA i j).sm s hs).continuousOn (pd_smooth hU (some i) (hχ.sm s hs)).continuousOn).symm)
  exact ((ent (β := fun a : Fin m => LL (T.z a) (T.R a)) a a).analyticAt _).comp h

end Atl
end Geo13
end DN
end

-- part 35
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm IsAnalyticFamily)

section Geo14
universe u
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ)

/- cut off the closed components -/
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def cut (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M) (f : M → ℝ) : M → ℝ := (Good g₀ μ).indicator f

include hμ in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma cut_smooth {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (cut g₀ μ f) :=
  ind_smooth ⟨Good_closed hμ, Good_open g₀ μ⟩ hf

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma cut_out (f : M → ℝ) {q : M} (hq : q ∉ Good g₀ μ) : cut g₀ μ f q = 0 := indicator_of_notMem hq f
include hμ in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma cut_bd (f : M → ℝ) {q : M} (hq : q ∈ (𝓡∂ (k+1)).boundary M) : cut g₀ μ f q = f q := indicator_of_mem (Good_bd hμ hq) f

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma cut_ev (f : M → ℝ) {q : M} (hq : q ∈ Good g₀ μ) : cut g₀ μ f =ᶠ[𝓝 q] f := by
  filter_upwards [(Good_open g₀ μ).mem_nhds hq] with x hx using indicator_of_mem hx f

include hμ in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma out_ev {f : M → ℝ} (hf : ∀ q ∉ Good g₀ μ, f q = 0) {q : M} (hq : q ∉ Good g₀ μ) : f =ᶠ[𝓝 q] fun _ => 0 := by
  filter_upwards [(Good_closed hμ).isOpen_compl.mem_nhds hq] with x hx using hf x hx

include hμ in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma cut_En {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) : En g₀ μ (cut g₀ μ f) ≤ En g₀ μ f := by
  have := mu_fin hμ
  have hc := cut_smooth hμ hf
  refine integral_mono (cInt ((hc.continuous.pow 2).add (dual_cont g₀ hc hc))) (cInt ((hf.continuous.pow 2).add (dual_cont g₀ hf hf))) fun q => ?_
  simp only
  by_cases hq : q ∈ Good g₀ μ
  · have h1 := cut_ev (g₀ := g₀) (μ := μ) f hq
    rw [← ig_self g₀ (cut g₀ μ f), ig_congr g₀ g₀ h1 h1, ig_self, h1.self_of_nhds]
  · have h1 := out_ev hμ (fun q hq => cut_out (g₀ := g₀) (μ := μ) f hq) hq
    rw [← ig_self g₀ (cut g₀ μ f), ig_zero_left g₀ g₀ _ h1, cut_out f hq]
    have := dual_nonneg g₀ hf q
    nlinarith [sq_nonneg (f q)]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma sm_smul (c : ℝ) {w : M → ℝ} (hw : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w) : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (c • w) :=
  (contMDiff_const (c := c)).mul hw

namespace Atl
variable {m : ℕ} (T : Atl k m M)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def V0 (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M) : Submodule ℝ T.LG where
  carrier := {v | ∃ w, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w ∧ Bz (k := k) w ∧ (∀ q ∉ Good g₀ μ, w q = 0) ∧ T.GJ w = v}
  add_mem' := by
    rintro _ _ ⟨w, h1, h2, h3, rfl⟩ ⟨w', h1', h2', h3', rfl⟩
    exact ⟨w + w', h1.add h1', fun q hq => by simp [h2 q hq, h2' q hq], fun q hq => by simp [h3 q hq, h3' q hq], T.GJ_add h1 h1'⟩
  zero_mem' := by
    have h0 : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) := contMDiff_const
    exact ⟨(0:ℝ) • fun _ => 0, sm_smul 0 h0, fun q _ => by simp, fun q _ => by simp, by rw [T.GJ_smul 0 h0, zero_smul]⟩
  smul_mem' := by
    rintro c _ ⟨w, h1, h2, h3, rfl⟩
    exact ⟨c • w, sm_smul c h1, fun q hq => by simp [h2 q hq], fun q hq => by simp [h3 q hq], T.GJ_smul c h1⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def VG (g₀ : MetricTensor (k := k) (M := M)) (μ : Measure M) : Submodule ℝ T.LG := (T.V0 g₀ μ).topologicalClosure

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
instance instVG : CompleteSpace (T.VG g₀ μ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma VG_mem {w : M → ℝ} (h1 : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w) (h2 : Bz (k := k) w) (h3 : ∀ q ∉ Good g₀ μ, w q = 0) : T.GJ w ∈ T.VG g₀ μ :=
  Submodule.le_topologicalClosure _ ⟨w, h1, h2, h3, rfl⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma VG_ind {P : T.LG → Prop} (hP : IsClosed {v | P v})
    (h : ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → (∀ q ∉ Good g₀ μ, w q = 0) → P (T.GJ w)) : ∀ v ∈ T.VG g₀ μ, P v := by
  intro v hv
  have h1 : (T.V0 g₀ μ : Set T.LG) ⊆ {v | P v} := by
    rintro _ ⟨w, h1, h2, h3, rfl⟩; exact h w h1 h2 h3
  exact closure_minimal h1 hP hv

/- operator of the Dirichlet form -/
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable abbrev GA (g : MetricTensor (k := k) (M := M)) : T.LG →L[ℝ] T.LG := T.GO g (fun _ _ => 1)

include hμ in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma GA_form (g : MetricTensor (k := k) (M := M)) {f v : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) (hv : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ v) :
    inner ℝ (T.GA g (T.GJ f)) (T.GJ v) = dirichletForm μ g₀ g f v := by
  rw [GO_form hμ T g (fun a => contDiffOn_const) hf hv]
  simp only [mm1, one_mul]

include hμ in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma GA_coer (g : MetricTensor (k := k) (M := M)) : IsUnit (compr (T.VG g₀ μ) (T.GA g)) := by
  have := mu_fin hμ
  obtain ⟨C, hC, h1⟩ := ig_cmp g₀ g
  obtain ⟨C', hC', h2⟩ := Poi hμ
  obtain ⟨C2, hC2, h3⟩ := T.GJ_le hμ
  have hpos : 0 < C2 * ((C' + 1) * C) := by positivity
  refine compr_isUnit _ (inv_pos.mpr hpos) (T.VG_ind ?_ ?_)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro w hw hb ho
    rw [GA_form hμ T g hw hw, inv_mul_le_iff₀ hpos]
    have e1 : Qn g₀ μ w ≤ C * dirichletForm μ g₀ g w w := by
      rw [form_ig, ← integral_const_mul]
      exact integral_mono (cInt (dual_cont g₀ hw hw)) ((cInt (ig_cont g₀ g hw hw)).const_mul C) fun q => h1 q w hw
    have e2 := h2 w hw hb ho
    have e3 := h3 w hw
    rw [En_eq hμ hw] at e3
    have e4 : ∫ q, w q ^ 2 ∂μ + Qn g₀ μ w ≤ (C' + 1) * (C * dirichletForm μ g₀ g w w) := by nlinarith
    calc _ ≤ _ := e3
      _ ≤ C2 * ((C' + 1) * (C * dirichletForm μ g₀ g w w)) := mul_le_mul_of_nonneg_left e4 hC2.le
      _ = _ := by ring

include hμ in
/- the Dirichlet problem -/
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma solve (hk : 0 < k) (g : MetricTensor (k := k) (M := M)) {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) :
    ∃ u : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ u ∧ (∀ q ∈ (𝓡∂ (k+1)).boundary M, u q = f q) ∧
      (∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → dirichletForm μ g₀ g u w = 0) ∧
      T.GJ u = T.GJ (cut g₀ μ f) - RR (T.VG g₀ μ) (T.GA g) (T.GJ (cut g₀ μ f)) := by
  have hc := cut_smooth hμ hf
  have hA := T.GA_coer hμ g
  set F := T.GJ (cut g₀ μ f) with hF
  have hmem : RR (T.VG g₀ μ) (T.GA g) F ∈ closure (T.V0 g₀ μ : Set T.LG) := RR_mem (T.VG g₀ μ) (T.GA g) F
  obtain ⟨x, hx, hxl⟩ := mem_closure_iff_seq_limit.mp hmem
  choose v hv hvb hvo hvx using hx
  let W : ℕ → M → ℝ := fun n q => cut g₀ μ f q - v n q
  have hW : ∀ n, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ (W n) := fun n => hc.sub (hv n)
  have hWJ : ∀ n, T.GJ (W n) = F - x n := fun n => by rw [T.GJ_sub hc (hv n), hvx]
  have hlim : Tendsto (fun n => T.GJ (W n)) atTop (𝓝 (F - RR (T.VG g₀ μ) (T.GA g) F)) := by
    simp only [hWJ]; exact tendsto_const_nhds.sub hxl
  have hWb : ∀ n, ∀ q ∈ (𝓡∂ (k+1)).boundary M, W n q = f q := fun n q hq => by
    have := hvb n q hq
    simp only [W, this, cut_bd hμ f hq, sub_zero]
  have hWo : ∀ n, ∀ q ∉ Good g₀ μ, W n q = 0 := fun n q hq => by simp only [W, hvo n q hq, cut_out f hq, sub_zero]
  have hform : ∀ w : M → ℝ, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ w → Bz (k := k) w → Tendsto (fun n => dirichletForm μ g₀ g (W n) w) atTop (𝓝 0) := by
    intro w hw hwb
    have hcw := cut_smooth hμ hw
    have e1 : ∀ n, dirichletForm μ g₀ g (W n) w = inner ℝ (T.GA g (T.GJ (W n))) (T.GJ (cut g₀ μ w)) := fun n => by
      rw [T.GA_form hμ g (hW n) hcw, form_ig, form_ig]
      congr 1; ext q
      by_cases hq : q ∈ Good g₀ μ
      · exact ig_congr g₀ g (EventuallyEq.refl _ _) (cut_ev w hq).symm
      · rw [ig_zero_left g₀ g _ (out_ev hμ (hWo n) hq), ig_zero_left g₀ g _ (out_ev hμ (hWo n) hq)]
    simp only [e1]
    have h2 : inner ℝ (T.GA g (F - RR (T.VG g₀ μ) (T.GA g) F)) (T.GJ (cut g₀ μ w)) = 0 :=
      RR_orth _ hA _ _ (T.VG_mem hcw (fun q hq => by rw [cut_bd hμ w hq]; exact hwb q hq) (fun q hq => cut_out w hq))
    rw [← h2]
    exact (((T.GA g).continuous.tendsto _).comp hlim).inner tendsto_const_nhds
  obtain ⟨C, hC, hCE⟩ := T.le_GJ hμ
  obtain ⟨C', hC', hCE'⟩ := T.GJ_le hμ
  obtain ⟨u, hu, hub, hul⟩ := REG hμ (g := g) (W := W) hk hW (fun n q hq => by rw [hWb n q hq, hWb 0 q hq]) (by
    intro ε hε
    have hcs := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcs
    obtain ⟨N, hN⟩ := hcs (√(ε / C)) (Real.sqrt_pos.mpr (div_pos hε hC))
    refine ⟨N, fun n hn m hm => ?_⟩
    refine (hCE _ ((hW n).sub (hW m))).trans ?_
    have h1 := hN n hn m hm
    rw [dist_eq_norm, ← T.GJ_sub (hW n) (hW m)] at h1
    have h2 : ‖T.GJ (fun q => W n q - W m q)‖ ^ 2 ≤ ε / C := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
      rwa [Real.sq_sqrt (div_pos hε hC).le] at this
    calc _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left h2 hC.le
      _ = ε := mul_div_cancel₀ _ hC.ne') hform
  have hJu : Tendsto (fun n => T.GJ (W n)) atTop (𝓝 (T.GJ u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => ‖T.GJ (W n) - T.GJ u‖ ^ 2) atTop (𝓝 0) := by
      have h2 := hul.const_mul C'
      rw [mul_zero] at h2
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h2
      rw [← T.GJ_sub (hW n) hu]
      exact hCE' _ ((hW n).sub hu)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def, Real.sqrt_sq] using h2
  refine ⟨u, hu, fun q hq => by rw [hub q hq, hWb 0 q hq], fun w hw hwb => ?_, tendsto_nhds_unique hJu hlim⟩
  have h1 : Tendsto (fun n => dirichletForm μ g₀ g (W n) w) atTop (𝓝 (dirichletForm μ g₀ g u w)) := by
    have e1 : ∀ f, ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f → dirichletForm μ g₀ g f w = inner ℝ (T.GA g (T.GJ f)) (T.GJ w) := fun f hf => (T.GA_form hμ g hf hw).symm
    rw [e1 u hu]
    simp only [fun n => e1 (W n) (hW n)]
    exact (((T.GA g).continuous.tendsto _).comp hJu).inner tendsto_const_nhds
  exact tendsto_nhds_unique h1 (hform w hw hwb)

end Atl
end Geo14
end DN
end

-- part 36
section

namespace DN
open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal NNReal Matrix
open OMA.S_mo_458801 (E MetricTensor chartMetric volumeDensity boundaryDensity IsVolume dualMetric dirichletForm IsAnalyticFamily IsTraceCompletion IsNeumannOperator SameBoundary)

section Geo15
universe u v
variable {k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k+1)) M] [IsManifold (𝓡∂ (k+1)) ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {g₀ : MetricTensor (k := k) (M := M)} {μ : Measure M} (hμ : IsVolume g₀ μ)

variable (k M) in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
def SM : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f}
  add_mem' h h' := h.add h'
  zero_mem' := contMDiff_const (c := (0:ℝ))
  smul_mem' c _ h := sm_smul c h

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma cut_add (f f' : M → ℝ) : cut g₀ μ (f + f') = cut g₀ μ f + cut g₀ μ f' := indicator_add _ _ _
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma cut_smul (c : ℝ) (f : M → ℝ) : cut g₀ μ (c • f) = c • cut g₀ μ f := by
  classical
  ext q
  simp only [cut, indicator, Pi.smul_apply]
  split_ifs <;> simp

namespace Atl
variable {m : ℕ} (T : Atl k m M)

variable (g₀ μ) in
/- projection to the orthogonal complement -/
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def QG : T.LG →L[ℝ] T.LG := ContinuousLinearMap.id ℝ _ - (T.VG g₀ μ).subtypeL ∘L (T.VG g₀ μ).orthogonalProjectionOnto

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma QG_eq (x : T.LG) : ∃ p ∈ T.VG g₀ μ, T.QG g₀ μ x = x - p :=
  ⟨((T.VG g₀ μ).orthogonalProjectionOnto x : T.VG g₀ μ), Submodule.coe_mem _, rfl⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma QG_zero {x : T.LG} (hx : x ∈ T.VG g₀ μ) : T.QG g₀ μ x = 0 := by
  have h : (T.VG g₀ μ).orthogonalProjectionOnto x = ⟨x, hx⟩ := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
  change x - (((T.VG g₀ μ).orthogonalProjectionOnto x : T.VG g₀ μ) : T.LG) = 0
  rw [h, sub_self]

include hμ in
variable (g₀ μ) in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def e0 : SM k M →ₗ[ℝ] T.LG where
  toFun f := T.QG g₀ μ (T.GJ (cut g₀ μ f))
  map_add' f f' := by
    rw [Submodule.coe_add, cut_add, T.GJ_add (cut_smooth hμ f.2) (cut_smooth hμ f'.2), map_add]
  map_smul' c f := by
    rw [Submodule.coe_smul, cut_smul, T.GJ_smul c (cut_smooth hμ f.2), map_smul]; rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma e0_eq (f : SM k M) : T.e0 g₀ μ hμ f = T.QG g₀ μ (T.GJ (cut g₀ μ f)) := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma e0_bd {f h : SM k M} (hb : ∀ q ∈ (𝓡∂ (k+1)).boundary M, h.1 q = f.1 q) : T.e0 g₀ μ hμ f = T.e0 g₀ μ hμ h := by
  have hf' := cut_smooth hμ f.2
  have hh' := cut_smooth hμ h.2
  rw [← sub_eq_zero, e0_eq, e0_eq, ← map_sub, ← T.GJ_sub hf' hh']
  refine T.QG_zero (T.VG_mem (hf'.sub hh') (fun q hq => ?_) (fun q hq => ?_))
  · simp only [cut_bd hμ _ hq, hb q hq, sub_self]
  · simp only [cut_out _ hq, sub_self]

variable {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] {tr : (M → ℝ) → H} (htr : IsTraceCompletion g₀ μ tr)

include htr in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
def tl : SM k M →ₗ[ℝ] H where
  toFun f := tr f
  map_add' f f' := htr.2.1 _ _ f.2 f'.2
  map_smul' c f := htr.2.2.1 c _ f.2

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma tl_dense : DenseRange (tl htr) := by
  have h := htr.1
  refine h.mono ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma e0_le : ∃ C, ∀ f : SM k M, ‖T.e0 g₀ μ hμ f‖ ≤ C * ‖tl htr f‖ := by
  obtain ⟨C, hC, h⟩ := T.GJ_le hμ
  set c := (‖T.QG g₀ μ‖ + 1) * √C with hc
  have hcp : 0 < c := mul_pos (by positivity) (Real.sqrt_pos.mpr hC)
  refine ⟨c, fun f => ?_⟩
  have h1 : ‖tl htr f‖ = _ := htr.2.2.2 f f.2
  rw [h1, ← div_le_iff₀' hcp]
  refine le_csInf ⟨_, f, f.2, fun _ _ => rfl, rfl⟩ ?_
  rintro _ ⟨h', hh', hb, rfl⟩
  rw [div_le_iff₀' hcp, T.e0_bd hμ (f := f) (h := ⟨h', hh'⟩) hb, e0_eq]
  have h2 := h _ (cut_smooth hμ hh')
  have h3 := cut_En hμ hh'
  have h4 : ‖T.GJ (cut g₀ μ h')‖ ≤ √C * √(En g₀ μ h') := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.le_sqrt_of_sq_le (h2.trans (mul_le_mul_of_nonneg_left h3 hC.le))
  calc _ ≤ ‖T.QG g₀ μ‖ * ‖T.GJ (cut g₀ μ h')‖ := (T.QG g₀ μ).le_opNorm _
    _ ≤ (‖T.QG g₀ μ‖ + 1) * (√C * √(En g₀ μ h')) := mul_le_mul (by linarith) h4 (norm_nonneg _) (by positivity)
    _ = c * √(En g₀ μ h') := by rw [hc]; ring

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def E0 : H →L[ℝ] T.LG := (T.e0 g₀ μ hμ).extendOfNorm (tl htr)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma E0_tr {f : M → ℝ} (hf : ContMDiff (𝓡∂ (k+1)) 𝓘(ℝ,ℝ) ∞ f) : T.E0 hμ htr (tr f) = T.QG g₀ μ (T.GJ (cut g₀ μ f)) :=
  LinearMap.extendOfNorm_eq (tl_dense htr) (T.e0_le hμ htr) ⟨f, hf⟩

/- boundary density ratio, extended inside -/
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def GB (g₀ g : MetricTensor (k := k) (M := M)) : T.LG →L[ℝ] T.LG := T.GO g (fun a => bb g₀ g (T.p a))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma mm_bd (g₀ g : MetricTensor (k := k) (M := M)) {q : M} (hq : q ∈ (𝓡∂ (k+1)).boundary M) :
    T.mm (fun a => bb g₀ g (T.p a)) q = boundaryDensity g₀ q / boundaryDensity g q := by
  have h : ∀ a, T.χ a q * bb g₀ g (T.p a) (ph (T.p a) q) = T.χ a q * (boundaryDensity g₀ q / boundaryDensity g q) := by
    intro a
    by_cases h0 : T.χ a q = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [bb_ratio g₀ g (T.supp a q (subset_tsupport _ h0)).1 hq]
  rw [mm, Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, T.sum q, one_mul]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def Ph0 (g : MetricTensor (k := k) (M := M)) : H →L[ℝ] T.LG :=
  T.GB g₀ g ∘L (ContinuousLinearMap.id ℝ _ - RR (T.VG g₀ μ) (T.GA g)) ∘L T.E0 hμ htr

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def pair : (H →L[ℝ] T.LG) →L[ℝ] (H →L[ℝ] (H →L[ℝ] ℝ)) :=
  ContinuousLinearMap.compL ℝ H T.LG (H →L[ℝ] ℝ) (((ContinuousLinearMap.compL ℝ H T.LG ℝ).flip (T.E0 hμ htr)).comp (innerSL ℝ : T.LG →L[ℝ] T.LG →L[ℝ] ℝ))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def DD (g : MetricTensor (k := k) (M := M)) : H →L[ℝ] (H →L[ℝ] ℝ) := T.pair hμ htr (T.Ph0 hμ htr g)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma DD_apply (g : MetricTensor (k := k) (M := M)) (ξ η : H) : T.DD hμ htr g ξ η =
    inner ℝ (T.GB g₀ g (T.E0 hμ htr ξ - RR (T.VG g₀ μ) (T.GA g) (T.E0 hμ htr ξ))) (T.E0 hμ htr η) := rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma DD_neumann (hk : 0 < k) (g : MetricTensor (k := k) (M := M)) : IsNeumannOperator μ g₀ g tr (T.DD hμ htr g) := by
  intro f hf
  obtain ⟨u, hu, hub, hue, huJ⟩ := T.solve hμ hk g hf
  have hA := T.GA_coer hμ g
  have hb : ∀ a, ContDiffOn ℝ ∞ (bb g₀ g (T.p a)) (Ta (T.p a)) := fun a => bb_smooth g₀ g _
  refine ⟨u, hu, hub, fun w hw hwb => hue w hw hwb, fun v hv => ?_⟩
  have hcv := cut_smooth hμ hv
  refine ⟨fun q => T.mm (fun a => bb g₀ g (T.p a)) q * cut g₀ μ v q, (T.mm_smooth hb).mul hcv, fun q hq => ?_, ?_⟩
  · simp only [T.mm_bd g₀ g hq, cut_bd hμ v hq]
  · rw [DD_apply, T.E0_tr hμ htr hf, T.E0_tr hμ htr hv]
    obtain ⟨p, hp, hpe⟩ := T.QG_eq (g₀ := g₀) (μ := μ) (T.GJ (cut g₀ μ f))
    obtain ⟨p', hp', hpe'⟩ := T.QG_eq (g₀ := g₀) (μ := μ) (T.GJ (cut g₀ μ v))
    have h1 : (0 : T.LG) = p - RR (T.VG g₀ μ) (T.GA g) p :=
      RR_unique _ hA 0 p (by rw [zero_sub]; exact Submodule.neg_mem _ hp) (fun v _ => by simp)
    have h2 : T.GJ (cut g₀ μ f) - p - RR (T.VG g₀ μ) (T.GA g) (T.GJ (cut g₀ μ f) - p) = T.GJ u := by
      have h3 : RR (T.VG g₀ μ) (T.GA g) p = p := (sub_eq_zero.mp h1.symm).symm
      rw [map_sub, h3, huJ]; abel
    have h4 : ∀ x ∈ T.VG g₀ μ, inner ℝ (T.GB g₀ g (T.GJ u)) x = 0 := by
      refine T.VG_ind (isClosed_eq (by fun_prop) (by fun_prop)) fun w hw hwb _ => ?_
      rw [GB, T.GO_form hμ g hb hu hw]
      exact hue _ ((T.mm_smooth hb).mul hw) (fun q hq => by simp only [hwb q hq, mul_zero])
    rw [hpe, hpe', h2, inner_sub_right, h4 p' hp', sub_zero, GB, T.GO_form hμ g hb hu hcv]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma DD_an {J : Set ℝ} (hJ : IsOpen J) {g : ℝ → MetricTensor (k := k) (M := M)} (hg : IsAnalyticFamily J g) (ξ : H) :
    AnalyticOnNhd ℝ (fun t => T.DD hμ htr (g t) ξ) J := by
  intro t ht
  have hA : AnalyticAt ℝ (fun t => T.GA (g t)) t := T.GO_an hJ hg (e := fun _ _ _ => 1) (fun a => AC.const contDiffOn_const) t ht
  have hB : AnalyticAt ℝ (fun t => T.GB g₀ (g t)) t :=
    T.GO_an hJ hg (e := fun t a => bb g₀ (g t) (T.p a)) (fun a => AC_bb hJ hg (T.hK a) (Kb_uniq (T.hz a) (T.hR a)) g₀) t ht
  have hR : AnalyticAt ℝ (fun t => RR (T.VG g₀ μ) (T.GA (g t))) t := AnalyticAt.comp (f := fun t => T.GA (g t)) (g := RR (T.VG g₀ μ)) (RR_analytic _ (T.GA_coer hμ (g t))) hA
  have h1 : AnalyticAt ℝ (fun t => T.E0 hμ htr ξ - RR (T.VG g₀ μ) (T.GA (g t)) (T.E0 hμ htr ξ)) t :=
    analyticAt_const.sub (an_clm_apply hR analyticAt_const)
  have h2 := an_clm_apply hB h1
  exact ((((ContinuousLinearMap.compL ℝ H T.LG ℝ).flip (T.E0 hμ htr)).comp (innerSL ℝ : T.LG →L[ℝ] T.LG →L[ℝ] ℝ)).analyticAt _).comp h2

end Atl
end Geo15
end DN

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_458801.main := by
  intro k hk M _ _ _ _ _ _ _ _ J hJ _ g hg g₀ μ hμ H _ _ _ tr htr
  obtain ⟨m, ⟨T⟩⟩ := DN.exists_atl (k := k) (M := M)
  exact ⟨fun t => T.DD hμ htr (g t), fun t _ => T.DD_neumann hμ htr hk (g t), fun ξ => T.DD_an hμ htr hJ hg ξ⟩
end
