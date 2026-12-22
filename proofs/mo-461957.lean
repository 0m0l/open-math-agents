import OMAStatements.S_mo_461957

/- The crux is the coordinate second-derivative equation. For every finite-dimensional
real normed space E, every B and Q from E to the continuous real bilinear forms on E,
every F : E → E and every x : E, assume B is differentiable at x, Q is differentiable
at F x and F is smooth at x. Assume B(x)(v,v) and Q(F x)(v,v) are positive for every
nonzero v, and Q(F x)(v,w) = Q(F x)(w,v) for every v and w. If there is a neighborhood
of x such that Q(F y)(DF(y)v, DF(y)w) = B(y)(v,w) for every y in that neighborhood
and every v and w, then for every u and v,
D²F(x)(u,v) = DF(x)(Γ_B(x)(u,v)) − Γ_Q(F x)(DF(x)u, DF(x)v).
Here Γ_B at x is determined by pairing against every w with B(x), which gives
one half of DB(x)[u](v,w) + DB(x)[v](u,w) − DB(x)[w](u,v).
The same definition with Q and F x gives Γ_Q at F x. -/

namespace OMA.MO461957

open Bundle Manifold MeasureTheory Filter Set
open scoped ContDiff ENNReal Manifold NNReal Topology
open OMA.S_mo_461957

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Bilinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

private noncomputable def koszul (B : E → Bilinear E) (x u v w : E) : ℝ :=
  fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v

set_option synthInstance.maxHeartbeats 100000 in
private theorem derivative_pullback_metric {B Q : E → Bilinear E} {F : E → E} {x : E}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q (F x))
    (hF : ContDiffAt ℝ ∞ F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) = B y v w)
    (u v w : E) :
    fderiv ℝ B x u v w =
      fderiv ℝ Q (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) +
      Q (F x) (fderiv ℝ (fderiv ℝ F) x u v) (fderiv ℝ F x w) +
      Q (F x) (fderiv ℝ F x v) (fderiv ℝ (fderiv ℝ F) x u w) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hD' (a : E) : HasFDerivAt (fun y ↦ fderiv ℝ F y a)
      ((ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x hD.hasFDerivAt
  have hF' := (hF.differentiableAt (by simp)).hasFDerivAt
  have hQ' : HasFDerivAt (fun y ↦ Q (F y))
      ((fderiv ℝ Q (F x)).comp (fderiv ℝ F x)) x :=
    HasFDerivAt.comp (g := Q) x hQ.hasFDerivAt hF'
  have hleft := ((HasFDerivAt.clm_apply (G := E) (H := E →L[ℝ] ℝ) hQ' (hD' v)).clm_apply
    (hD' w))
  have hright := (HasFDerivAt.clm_apply (G := E) (H := E →L[ℝ] ℝ)
    hB.hasFDerivAt (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have heq : (fun y ↦ Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w)) =ᶠ[𝓝 x]
      (fun y ↦ B y v w) := h.mono fun y hy ↦ hy v w
  have H := congrArg (fun L : E →L[ℝ] ℝ ↦ L u)
    ((hleft.congr_of_eventuallyEq heq.symm).unique hright)
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, Function.comp_apply,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_apply, zero_add, add_comm, add_left_comm] using H.symm

private theorem koszul_pullback {B Q : E → Bilinear E} {F : E → E} {x : E}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q (F x))
    (hF : ContDiffAt ℝ ∞ F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) = B y v w)
    (hs : ∀ v w, Q (F x) v w = Q (F x) w v)
    (u v w : E) :
    2 * Q (F x) (fderiv ℝ (fderiv ℝ F) x u v) (fderiv ℝ F x w) =
      koszul B x u v w -
        koszul Q (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  let L := fderiv ℝ F x
  let H := fderiv ℝ (fderiv ℝ F) x
  have h₁ := derivative_pullback_metric hB hQ hF h u v w
  have h₂ := derivative_pullback_metric hB hQ hF h v u w
  have h₃ := derivative_pullback_metric hB hQ hF h w u v
  have hsnd := hF.isSymmSndFDerivAt (by
    simp only [minSmoothness, if_pos (inferInstance : IsRCLikeNormedField ℝ)]
    exact WithTop.coe_le_coe.mpr le_top)
  change fderiv ℝ B x u v w =
    fderiv ℝ Q (F x) (L u) (L v) (L w) + Q (F x) (H u v) (L w) +
      Q (F x) (L v) (H u w) at h₁
  change fderiv ℝ B x v u w =
    fderiv ℝ Q (F x) (L v) (L u) (L w) + Q (F x) (H v u) (L w) +
      Q (F x) (L u) (H v w) at h₂
  change fderiv ℝ B x w u v =
    fderiv ℝ Q (F x) (L w) (L u) (L v) + Q (F x) (H w u) (L v) +
      Q (F x) (L u) (H w v) at h₃
  rw [show H v u = H u v from hsnd.eq v u] at h₂
  rw [show H w u = H u w from hsnd.eq w u, show H w v = H v w from hsnd.eq w v,
    hs (H u w) (L v)] at h₃
  unfold koszul
  change 2 * Q (F x) (H u v) (L w) =
    (fderiv ℝ B x u v w + fderiv ℝ B x v u w - fderiv ℝ B x w u v) -
    (fderiv ℝ Q (F x) (L u) (L v) (L w) + fderiv ℝ Q (F x) (L v) (L u) (L w) -
      fderiv ℝ Q (F x) (L w) (L u) (L v))
  rw [h₁, h₂, h₃]
  ring

private noncomputable def koszulCovector (B : E → Bilinear E) (x u v : E) :
    E →L[ℝ] ℝ :=
  fderiv ℝ B x u v + fderiv ℝ B x v u -
    ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)).comp (fderiv ℝ B x)

private theorem koszulCovector_apply (B : E → Bilinear E) (x u v w : E) :
    koszulCovector B x u v w = koszul B x u v w := rfl

private noncomputable def christoffel (B : E → Bilinear E) (x u v : E) : E :=
  (B x).inverse ((1 / 2 : ℝ) • koszulCovector B x u v)

private theorem injective_positive (S : Bilinear E)
    (hS : ∀ v ≠ 0, 0 < S v v) : Function.Injective S := by
  intro v w h
  by_contra hvw
  have hz : S (v - w) = 0 := by rw [map_sub, h, sub_self]
  have hp := hS (v - w) (sub_ne_zero.mpr hvw)
  rw [hz, ContinuousLinearMap.zero_apply] at hp
  exact (lt_irrefl _ hp)

variable [FiniteDimensional ℝ E]

private theorem invertible_positive (S : Bilinear E)
    (hS : ∀ v ≠ 0, 0 < S v v) : S.IsInvertible := by
  have hinj : Function.Injective S.toLinearMap := injective_positive S hS
  have hrank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩

private theorem christoffel_spec {B : E → Bilinear E} {x : E}
    (hB : ∀ v ≠ 0, 0 < B x v v) (u v w : E) :
    B x (christoffel B x u v) w = (1 / 2 : ℝ) * koszul B x u v w := by
  rw [christoffel, (invertible_positive (B x) hB).self_apply_inverse]
  rfl

private theorem fderiv_fderiv_metric {B Q : E → Bilinear E} {F : E → E} {x : E}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q (F x))
    (hF : ContDiffAt ℝ ∞ F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) = B y v w)
    (hs : ∀ v w, Q (F x) v w = Q (F x) w v)
    (hBp : ∀ v ≠ 0, 0 < B x v v) (hQp : ∀ v ≠ 0, 0 < Q (F x) v v)
    (u v : E) :
    fderiv ℝ (fderiv ℝ F) x u v =
      fderiv ℝ F x (christoffel B x u v) -
        christoffel Q (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  let L := fderiv ℝ F x
  have hp := h.self_of_nhds
  have hinj : Function.Injective L := by
    intro a b hab
    by_contra hn
    have hz : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have heq := hp (a - b) (a - b)
    change Q (F x) (L (a - b)) (L (a - b)) = _ at heq
    rw [hz, map_zero] at heq
    exact (ne_of_gt (hBp _ (sub_ne_zero.mpr hn))) heq.symm
  have hsurj : Function.Surjective L := L.toLinearMap.surjective_of_injective hinj
  apply injective_positive (Q (F x)) hQp
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  change Q (F x) (fderiv ℝ (fderiv ℝ F) x u v) (L w) =
    Q (F x) (L (christoffel B x u v) - christoffel Q (F x) (L u) (L v)) (L w)
  rw [map_sub, ContinuousLinearMap.sub_apply, hp, christoffel_spec hBp,
    christoffel_spec hQp]
  have hk := koszul_pullback hB hQ hF h hs u v w
  linarith only [hk]

set_option synthInstance.maxHeartbeats 120000 in
private noncomputable def christoffelMap (B : E → Bilinear E) (x : E) :
    E →L[ℝ] E →L[ℝ] E := by
  letI : NormedAddCommGroup (Bilinear E) := inferInstance
  letI : NormedSpace ℝ (Bilinear E) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] Bilinear E) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Bilinear E)
  letI : NormedSpace ℝ (E →L[ℝ] Bilinear E) := ContinuousLinearMap.toNormedSpace
  let D := fderiv ℝ B x
  let flip : Bilinear E →L[ℝ] Bilinear E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (B x).inverse).comp
    ((1 / 2 : ℝ) • (D + D.flip - flip.comp D.flip))

private theorem christoffelMap_apply (B : E → Bilinear E) (x u v : E) :
    christoffelMap B x u v = christoffel B x u v := by
  unfold christoffelMap christoffel
  apply congrArg (B x).inverse
  ext w
  rfl

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
private theorem contDiffAt_christoffelMap {B : E → Bilinear E} {x : E}
    (hB : ContDiffAt ℝ ∞ B x) (hp : ∀ u ≠ 0, 0 < B x u u) :
    ContDiffAt ℝ ∞ (christoffelMap B) x := by
  letI : NormedAddCommGroup (Bilinear E) := inferInstance
  letI : NormedSpace ℝ (Bilinear E) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] Bilinear E) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := Bilinear E)
  letI : NormedSpace ℝ (E →L[ℝ] Bilinear E) := ContinuousLinearMap.toNormedSpace
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ B) x := hB.fderiv_right (by simp)
  have hI : ContDiffAt ℝ ∞ (fun y ↦ (B y).inverse) x :=
    (invertible_positive (B x) hp).contDiffAt_map_inverse.comp x hB
  let flipOuter : (E →L[ℝ] Bilinear E) →L[ℝ] E →L[ℝ] Bilinear E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip : ContDiffAt ℝ ∞ (fun y ↦ (fderiv ℝ B y).flip) x :=
    flipOuter.contDiff.contDiffAt.comp x hD
  let flipInner : Bilinear E →L[ℝ] Bilinear E :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hK := (hD.add hflip).sub ((contDiffAt_const (c := flipInner)).clm_comp hflip)
  have hC := (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.contDiffAt.comp x hI
  exact hC.clm_comp ((contDiffAt_const (c := (1 / 2 : ℝ))).smul hK)

private abbrev State (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × E × (E →L[ℝ] E)

private noncomputable def jetField (B Q : E → Bilinear E) (z : State E) :
    E →L[ℝ] State E :=
  let L := z.2.2
  let comp := ContinuousLinearMap.compL ℝ E E E
  let H := (comp L).comp (christoffelMap B z.1) -
    (comp.flip L).comp ((christoffelMap Q z.2.1).comp L)
  (ContinuousLinearMap.id ℝ E).prod (L.prod H)

private noncomputable def jet (F : E → E) (x : E) : State E :=
  (x, F x, fderiv ℝ F x)

private theorem hasFDerivAt_jet {B Q : E → Bilinear E} {F : E → E} {x : E}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q (F x))
    (hF : ContDiffAt ℝ ∞ F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, Q (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) = B y v w)
    (hs : ∀ v w, Q (F x) v w = Q (F x) w v)
    (hBp : ∀ v ≠ 0, 0 < B x v v) (hQp : ∀ v ≠ 0, 0 < Q (F x) v v) :
    HasFDerivAt (jet F) (jetField B Q (jet F x)) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hcalc := (hasFDerivAt_id x).prodMk
    ((hF.differentiableAt (by simp)).hasFDerivAt.prodMk hD.hasFDerivAt)
  have hfield : jetField B Q (jet F x) =
      (ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ F x).prod (fderiv ℝ (fderiv ℝ F) x)) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    apply ContinuousLinearMap.ext
    intro v
    simp only [jet, jetField, ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, christoffelMap_apply]
    exact (fderiv_fderiv_metric hB hQ hF h hs hBp hQp u v).symm
  rw [hfield]
  exact hcalc

private theorem contDiffAt_clm_pair
    {S U V W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : S → U →L[ℝ] V} {g : S → U →L[ℝ] W} {s : S}
    (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    ContDiffAt ℝ ∞ (fun x ↦ (f x).prod (g x)) s := by
  let L := ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := U) (F := V) (G := W)
  exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp s (hf.prodMk hg)

set_option synthInstance.maxHeartbeats 110000 in
set_option maxHeartbeats 700000 in
private theorem contDiffAt_jetField {B Q : E → Bilinear E} {z : State E}
    (hB : ContDiffAt ℝ ∞ B z.1) (hQ : ContDiffAt ℝ ∞ Q z.2.1)
    (hBp : ∀ v ≠ 0, 0 < B z.1 v v) (hQp : ∀ v ≠ 0, 0 < Q z.2.1 v v) :
    ContDiffAt ℝ ∞ (jetField B Q) z := by
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := E →L[ℝ] E)
  have hL : ContDiffAt ℝ ∞ (fun z : State E ↦ z.2.2) z := by fun_prop
  have hB' := (contDiffAt_christoffelMap hB hBp).comp z (by fun_prop : ContDiffAt ℝ ∞ Prod.fst z)
  have hQ' := (contDiffAt_christoffelMap hQ hQp).comp z
    (by fun_prop : ContDiffAt ℝ ∞ (fun z : State E ↦ z.2.1) z)
  let comp := ContinuousLinearMap.compL ℝ E E E
  have hcomp := comp.contDiff.contDiffAt.comp z hL
  have hcomp' := comp.flip.contDiff.contDiffAt.comp z hL
  have hH := (hcomp.clm_comp hB').sub (hcomp'.clm_comp (hQ'.clm_comp hL))
  exact contDiffAt_clm_pair contDiffAt_const (contDiffAt_clm_pair hL hH)

end Calculus

section Prolongation

variable {E S G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup G] [NormedSpace ℝ G]

private noncomputable def prolong (V : S → E →L[ℝ] S) (P : S → G) :
    (n : ℕ) → S → E [×n]→L[ℝ] G
  | 0 => fun z ↦ (continuousMultilinearCurryFin0 ℝ E G).symm (P z)
  | n + 1 => fun z ↦
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) G).symm
        ((fderiv ℝ (prolong V P n) z).comp (V z))

set_option synthInstance.maxHeartbeats 80000 in
private theorem contDiffOn_prolong {V : S → E →L[ℝ] S} {P : S → G}
    {o : Set S} (ho : IsOpen o) (hV : ContDiffOn ℝ ∞ V o)
    (hP : ContDiffOn ℝ ∞ P o) (n : ℕ) : ContDiffOn ℝ ∞ (prolong V P n) o := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn hP
  | succ n ih =>
    intro z hz
    have hD : ContDiffAt ℝ ∞ (fderiv ℝ (prolong V P n)) z :=
      (ih.contDiffAt (ho.mem_nhds hz)).fderiv_right (by simp)
    have hc := hD.clm_comp (hV.contDiffAt (ho.mem_nhds hz))
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) G).symm
      |>.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hc).contDiffWithinAt

private theorem iteratedFDeriv_eq_prolong {V : S → E →L[ℝ] S} {P : S → G} {Z : E → S}
    {o : Set S} {u : Set E} (ho : IsOpen o) (hu : IsOpen u)
    (hV : ContDiffOn ℝ ∞ V o) (hP : ContDiffOn ℝ ∞ P o) (hZ : MapsTo Z u o)
    (hder : ∀ x ∈ u, HasFDerivAt Z (V (Z x)) x)
    (n : ℕ) (x : E) (hx : x ∈ u) :
    iteratedFDeriv ℝ n (P ∘ Z) x = prolong V P n (Z x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have heq : iteratedFDeriv ℝ n (P ∘ Z) =ᶠ[𝓝 x] prolong V P n ∘ Z :=
      (show ∀ᶠ y in 𝓝 x, y ∈ u from hu.mem_nhds hx).mono fun y hy ↦ ih y hy
    have hD : DifferentiableAt ℝ (prolong V P n) (Z x) :=
      ((contDiffOn_prolong ho hV hP n).contDiffAt (ho.mem_nhds (hZ hx))).differentiableAt (by simp)
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_succ_apply_left v, heq.fderiv_eq,
      (hD.hasFDerivAt.comp x (hder x hx)).fderiv]
    rfl

private theorem lipschitzOnWith_of_contDiffOn {P : S → G} {o K : Set S}
    (hK : IsCompact K) (ho : IsOpen o) (hKo : K ⊆ o) (hP : ContDiffOn ℝ 1 P o) :
    ∃ C, LipschitzOnWith C P K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨C, t, ht, hC⟩ := (hP.contDiffAt (ho.mem_nhds (hKo hx))).exists_lipschitzOnWith
  exact ⟨C, t, nhdsWithin_le_nhds ht, hC⟩

end Prolongation

section LocalBounds

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def firstJet (h : E → E) (y : E) : E × (E →L[ℝ] E) :=
  (h y, fderiv ℝ h y)

private theorem exists_ball_large_displacement {h : E → E} {x : E} {A L r : ℝ}
    (hA : 0 ≤ A) (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 0 ≤ L) (hLr : L * r ≤ 1 / 4)
    (hD : ∀ y ∈ closedBall x r, DifferentiableAt ℝ h y)
    (hDJ : ∀ y ∈ closedBall x r, DifferentiableAt ℝ (firstJet h) y)
    (hJ : ∀ y ∈ closedBall x r, ‖firstJet h y‖ ≤ A)
    (hmax : ∃ y ∈ closedBall x r, A ≤ ‖firstJet h y‖)
    (hbound : ∀ y ∈ closedBall x r, ‖fderiv ℝ (firstJet h) y‖ ≤ L * A) :
    ∃ z ∈ closedBall x (r / 2), ∀ y ∈ ball z (r / 32), r * A / 32 ≤ ‖h y‖ := by
  have hx := mem_closedBall_self hr.le (x := x)
  have hmove (y : E) (hy : y ∈ closedBall x r) : ‖firstJet h y - firstJet h x‖ ≤ A / 4 := by
    have hn : ‖y - x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    calc
      ‖firstJet h y - firstJet h x‖ ≤ L * A * ‖y - x‖ :=
        (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hDJ hbound hx hy
      _ ≤ L * A * r := mul_le_mul_of_nonneg_left hn (mul_nonneg hL hA)
      _ = (L * r) * A := by ring
      _ ≤ A / 4 := by linarith [mul_le_mul_of_nonneg_right hLr hA]
  have hnormD (y : E) (hy : y ∈ closedBall x r) : ‖fderiv ℝ h y‖ ≤ A :=
    (norm_prod_le_iff.mp (hJ y hy)).2
  have ⟨y₀, hy₀, hy₀A⟩ := hmax
  have hnear : A ≤ ‖firstJet h x‖ + A / 4 :=
    hy₀A.trans ((norm_le_insert' _ _).trans (by gcongr; exact hmove y₀ hy₀))
  suffices hlarge : ∃ z ∈ closedBall x (r / 2), r * A / 16 ≤ ‖h z‖ by
    obtain ⟨z, hz, hb⟩ := hlarge
    refine ⟨z, hz, fun y hy ↦ ?_⟩
    have hz' : z ∈ closedBall x r := closedBall_subset_closedBall (by linarith) hz
    have hy' : y ∈ closedBall x r := by
      change dist y x ≤ r
      have hu : dist y z < r / 32 := hy
      have hv : dist z x ≤ r / 2 := hz
      linarith [dist_triangle y z x]
    have huv : ‖y - z‖ ≤ r / 32 := by
      rw [← dist_eq_norm]
      exact hy.le
    have hdiff := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hD hnormD hz' hy'
    have htri : ‖h z‖ ≤ ‖h y‖ + ‖h y - h z‖ := norm_le_insert _ _
    linarith [mul_le_mul_of_nonneg_left huv hA]
  by_cases hc : r * A / 16 ≤ ‖h x‖
  · exact ⟨x, mem_closedBall_self (by positivity), hc⟩
  have hc' : ‖h x‖ < r * A / 16 := lt_of_not_ge hc
  have hder : A / 2 < ‖fderiv ℝ h x‖ := by
    by_contra! hle
    have hc'' : ‖h x‖ ≤ A / 2 := by linarith [mul_le_mul_of_nonneg_right hr₁ hA]
    have hB : ‖firstJet h x‖ ≤ A / 2 := norm_prod_le_iff.mpr ⟨hc'', hle⟩
    have hp : 0 < A := by
      by_contra! hn
      have hz : A = 0 := le_antisymm hn hA
      simp only [hz, mul_zero, zero_div] at hc'
      exact (norm_nonneg _).not_gt hc'
    linarith
  obtain ⟨w, hw⟩ : ∃ w : E, A / 2 * ‖w‖ < ‖fderiv ℝ h x w‖ := by
    by_contra! hn
    exact hder.not_ge ((fderiv ℝ h x).opNorm_le_bound (by positivity) hn)
  have hw₀ : ‖w‖ ≠ 0 := by
    intro hn
    have hzero := norm_eq_zero.mp hn
    simp [hzero] at hw
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w), hw₀]
  have hv' : A / 2 < ‖fderiv ℝ h x v‖ := by
    rw [show fderiv ℝ h x v = ‖w‖⁻¹ • fderiv ℝ h x w from map_smul _ _ _, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_eq_div]
    exact (lt_div_iff₀ (lt_of_le_of_ne (norm_nonneg w) hw₀.symm)).mpr hw
  let z := x + (r / 2) • v
  have hzx : ‖z - x‖ = r / 2 := by
    simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le, hv]
  have hz : z ∈ closedBall x (r / 2) := by simp [Metric.mem_closedBall, dist_eq_norm, hzx]
  have hz' : z ∈ closedBall x r := closedBall_subset_closedBall (by linarith) hz
  let U : E → E := fun y ↦ h y - fderiv ℝ h x y
  have hU (y : E) (hy : y ∈ closedBall x r) : HasFDerivAt U (fderiv ℝ h y - fderiv ℝ h x) y :=
    (hD y hy).hasFDerivAt.sub (fderiv ℝ h x).hasFDerivAt
  have hrem := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ (hU y hy).differentiableAt)
    (fun y hy ↦ by
      rw [(hU y hy).fderiv]
      exact (norm_prod_le_iff.mp (hmove y hy)).2) hx hz'
  have hrem' : ‖h z - h x - fderiv ℝ h x (z - x)‖ ≤ A / 4 * (r / 2) := by
    simpa only [U, hzx, map_sub, sub_sub_sub_comm] using hrem
  have hlinear : r / 2 * (A / 2) < ‖fderiv ℝ h x (z - x)‖ := by
    have heq : z - x = (r / 2) • v := by change x + (r / 2) • v - x = _; abel
    rw [heq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r / 2)]
    exact mul_lt_mul_of_pos_left hv' (by positivity)
  have htri : ‖fderiv ℝ h x (z - x)‖ ≤ ‖h z‖ + ‖h x‖ + ‖h z - h x - fderiv ℝ h x (z - x)‖ :=
    (norm_le_insert (h z - h x) _).trans (by gcongr; exact norm_sub_le _ _)
  exact ⟨z, hz, by linarith⟩

end LocalBounds

section LocalEstimate

open Metric

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem firstJet_sub_id {F : E → E} {y : E} (hF : DifferentiableAt ℝ F y) :
    firstJet (fun x ↦ F x - x) y = (jet F y - jet id y).2 := by
  change (F y - y, fderiv ℝ (F - id) y) =
    (F y, fderiv ℝ F y) - (id y, fderiv ℝ (id : E → E) y)
  rw [fderiv_sub hF differentiableAt_id, fderiv_id]
  rfl

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
private theorem local_jet_estimate {V : State E → E →L[ℝ] State E} {P : State E → G}
    {o K : Set (State E)} (ho : IsOpen o) (hK : IsCompact K) (hKo : K ⊆ o)
    (hV : ContDiffOn ℝ ∞ V o) (hP : ContDiffOn ℝ ∞ P o)
    (hP0 : ∀ y, P (jet (id : E → E) y) = 0) (j : ℕ) (x : E) {R : ℝ} (hR : 0 < R) :
    ∃ r > 0, r ≤ R ∧ ∃ L : ℝ≥0,
      ∀ (F : E → E) (u : Set E), IsOpen u → closedBall x r ⊆ u →
        ContDiffOn ℝ ∞ F u →
        (∀ y ∈ u, HasFDerivAt (jet F) (V (jet F y)) y) →
        (∀ y ∈ u, HasFDerivAt (jet (id : E → E)) (V (jet id y)) y) →
        MapsTo (jet F) (closedBall x r) K → MapsTo (jet id) (closedBall x r) K →
        ∃ A : ℝ, 0 ≤ A ∧
          (∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ j (P ∘ jet F) y‖ ≤ L * A) ∧
          ∃ z ∈ closedBall x (r / 2), ∀ y ∈ ball z (r / 32), r * A / 32 ≤ ‖F y - y‖ := by
  obtain ⟨D, hD⟩ := lipschitzOnWith_of_contDiffOn hK ho hKo (hV.of_le (by simp))
  obtain ⟨L, hL⟩ := lipschitzOnWith_of_contDiffOn hK ho hKo
    ((contDiffOn_prolong ho hV hP j).of_le (by simp))
  let r := min R (min 1 ((4 * ((D : ℝ) + 1))⁻¹))
  have hr : 0 < r := lt_min hR (lt_min zero_lt_one (by positivity))
  have hrR : r ≤ R := min_le_left _ _
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hDr : (D : ℝ) * r ≤ 1 / 4 := by
    have hri : r ≤ (4 * ((D : ℝ) + 1))⁻¹ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have he : r * (4 * ((D : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (by simpa only [one_div] using hri)
    nlinarith only [he, hr.le]
  refine ⟨r, hr, hrR, L, fun F u hu hru hF hJF hJI hKf hKi ↦ ?_⟩
  let s := closedBall x r
  let h : E → E := fun y ↦ F y - y
  have hh : ContDiffOn ℝ ∞ h u := hF.sub contDiff_id.contDiffOn
  have hh' : DifferentiableOn ℝ h u := hh.differentiableOn (by simp)
  have hh'' : DifferentiableOn ℝ (fderiv ℝ h) u :=
    fun y hy ↦ by
      have h' : ContDiffAt ℝ ∞ (fderiv ℝ h) y :=
        (hh.contDiffAt (hu.mem_nhds hy)).fderiv_right (by simp)
      exact (h'.differentiableAt (by simp)).differentiableWithinAt
  have hDJ : DifferentiableOn ℝ (firstJet h) u := hh'.prodMk hh''
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x, mem_closedBall_self hr.le⟩ (hDJ.continuousOn.norm.mono hru)
  let A := ‖firstJet h y₀‖
  have hA : 0 ≤ A := norm_nonneg _
  have hb (y : E) (hy : y ∈ s) :
      ‖V (jet F y) - V (jet id y)‖ ≤ (D : ℝ) * A := by
    have heq : jet F y - jet id y = (0, firstJet h y) := by
      rw [firstJet_sub_id ((hF.differentiableOn (by simp) y (hru hy)).differentiableAt
        (hu.mem_nhds (hru hy)))]
      simp [jet]
    calc
      ‖V (jet F y) - V (jet id y)‖ ≤ (D : ℝ) * ‖jet F y - jet id y‖ := by
        simpa only [dist_eq_norm] using hD.dist_le_mul _ (hKf hy) _ (hKi hy)
      _ ≤ (D : ℝ) * A := by rw [heq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; gcongr; exact hmax hy
  have hbound (y : E) (hy : y ∈ s) : ‖fderiv ℝ (firstJet h) y‖ ≤ (D : ℝ) * A := by
    let S := ContinuousLinearMap.snd ℝ E (E × (E →L[ℝ] E))
    have H := S.hasFDerivAt.comp y ((hJF y (hru hy)).sub (hJI y (hru hy)))
    have heq : firstJet h =ᶠ[𝓝 y] S ∘ (fun t ↦ jet F t - jet id t) :=
      (show ∀ᶠ t in 𝓝 y, t ∈ u from hu.mem_nhds (hru hy)).mono fun t ht ↦ firstJet_sub_id
        ((hF.differentiableOn (by simp) t ht).differentiableAt (hu.mem_nhds ht))
    rw [(H.congr_of_eventuallyEq heq).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖((V (jet F y) - V (jet id y)) v).2‖ ≤ _
    exact (norm_snd_le _).trans (((V (jet F y) - V (jet id y)).le_opNorm v).trans (by gcongr; exact hb y hy))
  refine ⟨A, hA, fun y hy ↦ ?_, ?_⟩
  · have hmaps : MapsTo (jet F) (u ∩ jet F ⁻¹' o) o := fun _ hz ↦ hz.2
    have hmaps' : MapsTo (jet id) (u ∩ jet id ⁻¹' o) o := fun _ hz ↦ hz.2
    have hcontF : ContinuousOn (jet F) u := fun t ht ↦ (hJF t ht).continuousAt.continuousWithinAt
    have hcontI : ContinuousOn (jet id) u := fun t ht ↦ (hJI t ht).continuousAt.continuousWithinAt
    rw [iteratedFDeriv_eq_prolong ho (hcontF.isOpen_inter_preimage hu ho) hV hP hmaps
      (fun t ht ↦ hJF t ht.1) j y ⟨hru hy, hKo (hKf hy)⟩]
    have hi := iteratedFDeriv_eq_prolong ho (hcontI.isOpen_inter_preimage hu ho) hV hP hmaps'
      (fun t ht ↦ hJI t ht.1) j y ⟨hru hy, hKo (hKi hy)⟩
    have hzero : P ∘ jet (id : E → E) = (fun _ ↦ 0) := funext hP0
    rw [hzero, iteratedFDeriv_fun_zero, Pi.zero_apply] at hi
    have heq : jet F y - jet id y = (0, firstJet h y) := by
      rw [firstJet_sub_id ((hF.differentiableOn (by simp) y (hru hy)).differentiableAt
        (hu.mem_nhds (hru hy)))]
      simp [jet]
    have hL' := hL.dist_le_mul _ (hKf hy) _ (hKi hy)
    rw [dist_eq_norm, dist_eq_norm, ← hi, sub_zero, heq, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _)] at hL'
    exact hL'.trans (mul_le_mul_of_nonneg_left (hmax hy) L.coe_nonneg)
  · exact exists_ball_large_displacement hA hr hr₁ D.coe_nonneg hDr
      (fun y hy ↦ (hh' y (hru hy)).differentiableAt (hu.mem_nhds (hru hy)))
      (fun y hy ↦ (hDJ y (hru hy)).differentiableAt (hu.mem_nhds (hru hy)))
      (fun _ hy ↦ hmax hy) ⟨y₀, hy₀, le_rfl⟩ hbound

end LocalEstimate

section MeasureBounds

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem uniform_measure_eball (μ : Measure X) [μ.IsOpenPosMeasure]
    {K : Set X} (hK : IsCompact K) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x ∈ K, c ≤ μ (Metric.eball x r) := by
  classical
  have hr₂ : 0 < r / 2 := ENNReal.div_pos hr.ne' (by norm_num)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x ↦ Metric.eball x (r / 2))
    (fun _ ↦ Metric.isOpen_eball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_eball_self hr₂⟩)
  refine ⟨s.inf (fun x ↦ μ (Metric.eball x (r / 2))), (Finset.lt_inf_iff (by simp : (0 : ℝ≥0∞) < ⊤)).mpr ?_, ?_⟩
  · exact fun x _ ↦ Metric.measure_eball_pos μ x hr₂.ne'
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    refine (Finset.inf_le hy).trans (measure_mono fun z hz ↦ ?_)
    calc
      edist z x ≤ edist z y + edist x y := by rw [edist_comm x y]; exact edist_triangle z y x
      _ < r / 2 + r / 2 := ENNReal.add_lt_add hz hxy
      _ = r := ENNReal.add_halves r

private theorem eventually_rate_lt {c : ℝ≥0∞} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, 1 / ((m + 1 : ℕ) : ℝ≥0∞) < c := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hc.ne')
  refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
  rw [one_div, ← inv_inv c, ENNReal.inv_lt_inv]
  exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)

private theorem lower_lintegral_of_ball (μ : Measure X) {x : X} {r c b : ℝ≥0∞}
    {u : X → ℝ≥0∞} (hm : c ≤ μ (Metric.eball x r))
    (hu : ∀ y ∈ Metric.eball x r, b ≤ u y) :
    b * c ≤ ∫⁻ y, u y ∂μ := by
  have hl : (Metric.eball x r).indicator (fun _ ↦ b) ≤ u := by
    intro y
    by_cases hy : y ∈ Metric.eball x r
    · simpa [indicator_of_mem hy] using hu y hy
    · simp [indicator_of_notMem hy]
  calc
    b * c ≤ b * μ (Metric.eball x r) := by gcongr
    _ = ∫⁻ y, (Metric.eball x r).indicator (fun _ ↦ b) y ∂μ :=
      (lintegral_indicator_const Metric.isOpen_eball.measurableSet b).symm
    _ ≤ _ := lintegral_mono hl

private theorem eventually_uniform_displacement (μ : Measure X) [μ.IsOpenPosMeasure]
    [CompactSpace X] (f : ℕ → X → X) (hf : ∀ m, LipschitzWith 1 (f m))
    (h : ∀ m, (∫⁻ x, edist (f m x) x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) ≤
      1 / ((m + 1 : ℕ) : ℝ≥0∞)) (ε : ℝ≥0) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x, edist (f m x) x < (ε : ℝ≥0∞) := by
  let a : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
  let r : ℝ≥0∞ := a / 2
  have ha : 0 < a := ENNReal.div_pos (by simpa using hε.ne') (by norm_num)
  obtain ⟨c, hc, hcball⟩ := uniform_measure_eball μ (K := univ) isCompact_univ
    (show 0 < r from ENNReal.div_pos ha.ne' (by norm_num))
  have hα : 0 < (a ^ (2 : ℕ) * c) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_pos_of_nonneg (ENNReal.mul_pos (pow_ne_zero _ ha.ne') hc.ne') (by norm_num)
  filter_upwards [eventually_rate_lt hα] with m hm x
  by_contra! hx
  have hal : ∀ y ∈ Metric.eball x r, a ≤ edist (f m y) y := by
    intro y hy
    by_contra! hn
    have hlip := hf m x y
    simp only [ENNReal.coe_one, one_mul] at hlip
    have ht₁ := edist_triangle (f m x) (f m y) x
    have ht₂ := edist_triangle (f m y) y x
    have hy' : edist y x < r := hy
    rw [edist_comm x y] at hlip
    have hr₂ : r + r = a := ENNReal.add_halves a
    have hsum : r + (a + r) = (ε : ℝ≥0∞) := by
      rw [add_left_comm, hr₂, ENNReal.add_halves]
    have hlt : edist y x + (edist (f m y) y + edist y x) < r + (a + r) :=
      ENNReal.add_lt_add hy' (ENNReal.add_lt_add hn hy')
    exact hx.not_gt ((ht₁.trans (add_le_add hlip ht₂)).trans_lt (hlt.trans_eq hsum))
  have hb := lower_lintegral_of_ball μ (hcball x (mem_univ x))
    (fun y hy ↦ pow_le_pow_left' (hal y hy) 2)
  exact ((ENNReal.rpow_le_rpow hb (by norm_num)).trans (h m)).not_gt hm

end MeasureBounds

section Manifold

open scoped Bundle

variable {d p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold 𝓘(ℝ, Model d) ∞ M]

private noncomputable abbrev I (d : ℕ) := 𝓘(ℝ, Model d)

private theorem riemannianEDist_preserved_le (g : SmoothMetric d M)
    (f : M ≃ₘ⟮I d, I d⟯ M) (hf : PreservesMetric g f) (x y : M) :
    letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
    riemannianEDist (I d) (f x) (f y) ≤ riemannianEDist (I d) x y := by
  letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist (I d) (f x) (f y) ≤ riemannianEDist (I d) x y
  apply le_of_not_gt
  intro h
  obtain ⟨γ, hx, hy, hγ, hlt, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt h (show (0 : ℝ) < 1 by norm_num)
  have hf₁ : ContMDiff (I d) (I d) 1 f := f.contMDiff.of_le (by simp)
  have hcomp := riemannianEDist_le_pathELength (hf₁.comp hγ).contMDiffOn
    (congrArg f hx) (congrArg f hy) zero_le_one
  have heq : pathELength (I d) (f ∘ γ) 0 1 = pathELength (I d) γ 0 1 := by
    simp only [pathELength_eq_lintegral_mfderiv_Icc]
    apply lintegral_congr fun t ↦ ?_
    rw [mfderiv_comp t (hf₁.mdifferentiableAt one_ne_zero) (hγ.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ofReal_norm,
      norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg (ENNReal.ofReal ∘ Real.sqrt) (hf (γ t) _ _)
  exact (hcomp.trans_lt (heq.symm ▸ hlt)).false

private theorem chart_ext_target (a : M) :
    (extChartAt (I d) a).target = (chartAt (Model d) a).target := by
  simp [extChartAt_target]

private theorem chart_mfderiv_comp_symm (a : M) {y : Model d}
    (hy : y ∈ (chartAt (Model d) a).target) :
    (mfderiv (I d) (I d) (chartAt (Model d) a) ((chartAt (Model d) a).symm y)).comp
      (mfderiv (I d) (I d) (chartAt (Model d) a).symm y) = ContinuousLinearMap.id ℝ (Model d) := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    (I := I d) (x := a) (y := y) (chart_ext_target (d := d) a ▸ hy)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h

private noncomputable def chartMetric (g : SmoothMetric d M) (a : M) (y : Model d) :
    Model d →L[ℝ] Model d →L[ℝ] ℝ :=
  letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let φ := chartAt (Model d) a
  let D := mfderiv (I d) (I d) φ.symm y
  ((ContinuousLinearMap.compL ℝ (Model d) (TangentSpace (I d) (φ.symm y)) ℝ).flip D).comp
    ((g.inner (φ.symm y)).comp D)

private theorem chartMetric_apply (g : SmoothMetric d M) (a : M) (y v w : Model d) :
    chartMetric g a y v w =
      g.inner ((chartAt (Model d) a).symm y)
        (mfderiv (I d) (I d) (chartAt (Model d) a).symm y v)
        (mfderiv (I d) (I d) (chartAt (Model d) a).symm y w) := rfl

private theorem chartMetric_pos (g : SmoothMetric d M) (a : M) {y : Model d}
    (hy : y ∈ (chartAt (Model d) a).target) (v : Model d) (hv : v ≠ 0) :
    0 < chartMetric g a y v v := by
  rw [chartMetric_apply]
  apply g.pos
  intro hg
  have h := congrArg (fun L : Model d →L[ℝ] Model d ↦ L v) (chart_mfderiv_comp_symm a hy)
  change (mfderiv (I d) (I d) (chartAt (Model d) a) ((chartAt (Model d) a).symm y))
    (mfderiv (I d) (I d) (chartAt (Model d) a).symm y v) = v at h
  rw [hg, map_zero] at h
  exact hv h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem contDiffOn_chartMetric (g : SmoothMetric d M) (a : M) :
    ContDiffOn ℝ ∞ (chartMetric g a) (chartAt (Model d) a).target := by
  let F := Model d
  let T : M → Type _ := TangentSpace (I d)
  let G := F →L[ℝ] F →L[ℝ] ℝ
  let τ := trivializationAt G (fun x ↦ T x →L[ℝ] T x →L[ℝ] ℝ) a
  let φ := chartAt F a
  have hbase : τ.baseSet = φ.source := by
    simp [τ, G, T, φ, F, TangentBundle.trivializationAt_baseSet]
  have hG := (τ.contMDiffOn_section_baseSet_iff (s := g.inner)).mp g.contMDiff.contMDiffOn
  have hMs : MapsTo φ.symm φ.target τ.baseSet := hbase ▸ φ.mapsTo_symm
  have h := contMDiffOn_iff_contDiffOn.mp
    (hG.comp (contMDiffOn_chart_symm (I := I d) (x := a)) hMs)
  apply h.congr
  intro y hy
  have hy' : φ.symm y ∈ φ.source := φ.map_target hy
  have hD := TangentBundle.symmL_trivializationAt (I := I d) (x₀ := a) hy'
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hD
  change _ = mfderiv (I d) (I d) φ.symm (φ (φ.symm y)) at hD
  rw [φ.right_inv hy] at hD
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change chartMetric g a y v w = (τ ⟨φ.symm y, g.inner (φ.symm y)⟩).2 v w
  have ht : φ.symm y ∈ (trivializationAt F T a).baseSet := by
    simpa only [F, T, TangentBundle.trivializationAt_baseSet] using hy'
  change chartMetric g a y v w =
    (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x ↦ T x →L[ℝ] T x →L[ℝ] ℝ) a
      ⟨φ.symm y, g.inner (φ.symm y)⟩).2 v w
  rw [hom_trivializationAt_apply]
  change chartMetric g a y v w =
    ContinuousLinearMap.inCoordinates F T (F →L[ℝ] ℝ) (fun x ↦ T x →L[ℝ] ℝ)
      a (φ.symm y) a (φ.symm y) (g.inner (φ.symm y)) v w
  rw [inCoordinates_apply_eq₂ ht ht (Set.mem_univ _)]
  have hDv (u : F) : (trivializationAt F T a).symm (φ.symm y) u =
      mfderiv (I d) (I d) φ.symm y u := by
    rw [← Trivialization.symmL_apply (R := ℝ) (e := trivializationAt F T a) ht, hD]
    rfl
  rw [hDv, hDv]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rfl

private theorem chart_mfderiv_symm_comp (a x : M)
    (hx : x ∈ (chartAt (Model d) a).source) :
    (mfderiv (I d) (I d) (chartAt (Model d) a).symm (chartAt (Model d) a x)).comp
      (mfderiv (I d) (I d) (chartAt (Model d) a) x) =
        ContinuousLinearMap.id ℝ (TangentSpace (I d) x) := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I d)
    (x := a) (y := x) (by simpa only [extChartAt_source] using hx)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h

private theorem chartMetric_preserved (g : SmoothMetric d M) (a : M)
    (f : M ≃ₘ⟮I d, I d⟯ M) (hf : PreservesMetric g f) {y : Model d}
    (hy : y ∈ (chartAt (Model d) a).target)
    (hfy : f ((chartAt (Model d) a).symm y) ∈ (chartAt (Model d) a).source)
    (v w : Model d) :
    let φ := chartAt (Model d) a
    let F := φ ∘ f ∘ φ.symm
    chartMetric g a (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) = chartMetric g a y v w := by
  let φ := chartAt (Model d) a
  let F := φ ∘ f ∘ φ.symm
  let x := φ.symm y
  have hs : MDifferentiableAt (I d) (I d) φ.symm y :=
    ((contMDiffOn_chart_symm (I := I d) (x := a)).contMDiffAt (φ.open_target.mem_nhds hy)).mdifferentiableAt (n := ∞) (by simp)
  have hφ : MDifferentiableAt (I d) (I d) φ (f x) :=
    ((contMDiffOn_chart (I := I d) (x := a)).contMDiffAt (φ.open_source.mem_nhds hfy)).mdifferentiableAt (n := ∞) (by simp)
  let D (z : Model d) : Model d →L[ℝ] Model d := mfderiv (I d) (I d) φ.symm z
  let C (z : M) : Model d →L[ℝ] Model d := mfderiv (I d) (I d) φ z
  let P (z : M) : Model d →L[ℝ] Model d := mfderiv (I d) (I d) f z
  let B (z : M) : Model d →L[ℝ] Model d →L[ℝ] ℝ := g.inner z
  have hF : fderiv ℝ F y = (C (f x)).comp ((P x).comp (D y)) := by
    rw [← mfderiv_eq_fderiv]
    exact (mfderiv_comp y hφ ((f.contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp y hs)).trans
      (by rw [mfderiv_comp y (f.contMDiff.mdifferentiableAt (n := ∞) (by simp)) hs]; rfl)
  have hDf (u : Model d) : D (F y) (fderiv ℝ F y u) = P x (D y u) := by
    have hh : (D (F y)).comp (C (f x)) = ContinuousLinearMap.id ℝ (Model d) :=
      chart_mfderiv_symm_comp (d := d) a (f x) hfy
    rw [hF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact congrArg (fun L : Model d →L[ℝ] Model d ↦ L (P x (D y u))) hh
  change B (φ.symm (F y)) (D (F y) (fderiv ℝ F y v)) (D (F y) (fderiv ℝ F y w)) =
    B x (D y v) (D y w)
  have hfx : φ.symm (F y) = f x := φ.left_inv hfy
  rw [hDf, hDf, hfx]
  exact hf x _ _


private theorem volumeDensity_eq (g : SmoothMetric d M) (a : M) (y : Model d) :
    volumeDensity g a y = ENNReal.ofReal (Real.sqrt
      (Matrix.of (fun i j : Fin d ↦ chartMetric g a y
        (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j))).det) := rfl

private theorem continuousOn_volumeDensity (g : SmoothMetric d M) (a : M) :
    ContinuousOn (volumeDensity g a) (chartAt (Model d) a).target := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  change ContinuousOn (fun y ↦ ENNReal.ofReal (Real.sqrt
    (Matrix.of (fun i j : Fin d ↦ chartMetric g a y (b i) (b j))).det))
      (chartAt (Model d) a).target
  refine ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn ?_)
  apply continuous_id.matrix_det.comp_continuousOn
  apply (Continuous.matrixOf continuous_id).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (((contDiffOn_chartMetric g a).continuousOn.clm_apply continuousOn_const).clm_apply
    continuousOn_const)

private theorem chartMetric_symm (g : SmoothMetric d M) (a : M) (y v w : Model d) :
    chartMetric g a y v w = chartMetric g a y w v := g.symm _ _ _

private theorem volumeDensity_pos (g : SmoothMetric d M) (a : M) {y : Model d}
    (hy : y ∈ (chartAt (Model d) a).target) : 0 < volumeDensity g a y := by
  classical
  rw [volumeDensity_eq, ENNReal.ofReal_pos, Real.sqrt_pos]
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let B := chartMetric g a y
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j ↦ B (b i) (b j))
  change 0 < G.det
  apply Matrix.PosDef.det_pos
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    exact chartMetric_symm g a y (b j) (b i)
  · intro v hv
    let w := b.equivFun.symm v
    have hw : w ≠ 0 := by
      intro h
      apply hv
      calc
        v = b.equivFun w := (b.equivFun.apply_symm_apply v).symm
        _ = 0 := h ▸ map_zero b.equivFun
    let Q : LinearMap.BilinForm ℝ (Model d) :=
      (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap
    have he : LinearMap.BilinForm.toMatrix b Q = G := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    rw [← he, star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact chartMetric_pos g a hy w hw

private theorem openPosMeasure_of_metricVolume [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric d M) (μ : Measure M) (hμ : IsMetricVolume g μ) :
    μ.IsOpenPosMeasure := by
  constructor
  intro U hU hne hzero
  obtain ⟨a, ha⟩ := hne
  let φ := chartAt (Model d) a
  let V := φ '' (U ∩ φ.source)
  have hV : IsOpen V := φ.isOpen_image_of_subset_source (hU.inter φ.open_source) inter_subset_right
  have ha' : a ∈ U ∩ φ.source := ⟨ha, mem_chart_source (Model d) a⟩
  have hVne : V.Nonempty := ⟨φ a, mem_image_of_mem φ ha'⟩
  have hVt : V ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source hx.2
  have hm : AEMeasurable φ (μ.restrict φ.source) :=
    φ.continuousOn.aemeasurable φ.open_source.measurableSet
  have hpre : φ ⁻¹' V ∩ φ.source ⊆ U := by
    rintro x ⟨⟨y, hy, hxy⟩, hx⟩
    have h := φ.injOn hy.2 hx hxy
    exact h ▸ hy.1
  have hz : Measure.map φ (μ.restrict φ.source) V = 0 := by
    rw [Measure.map_apply_of_aemeasurable hm hV.measurableSet,
      Measure.restrict_apply' φ.open_source.measurableSet]
    exact measure_mono_null hpre hzero
  rw [hμ a, withDensity_apply_eq_zero'
    ((continuousOn_volumeDensity g a).aemeasurable φ.open_target.measurableSet)] at hz
  have heq : {x | volumeDensity g a x ≠ 0} ∩ V = V := inter_eq_right.mpr
    (fun y hy ↦ (volumeDensity_pos g a (hVt hy)).ne')
  rw [heq, Measure.restrict_apply hV.measurableSet, inter_eq_left.mpr hVt] at hz
  exact hV.measure_ne_zero volume hVne hz

private theorem smooth_chart_displacement {e : M → Model p}
    (he : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model p) ∞ e)
    (f : M ≃ₘ⟮𝓘(ℝ, Model d), 𝓘(ℝ, Model d)⟯ M) (a : M) :
    ContDiffOn ℝ ∞
      (fun y ↦ e (f ((chartAt (Model d) a).symm y)) - e ((chartAt (Model d) a).symm y))
      (chartAt (Model d) a).target := by
  have h₁ := (he.comp f.contMDiff).comp_contMDiffOn
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Model d)) (x := a))
  have h₂ := he.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, Model d)) (x := a))
  exact (contMDiffOn_iff_contDiffOn.mp h₁).sub (contMDiffOn_iff_contDiffOn.mp h₂)

private theorem ckDisplacement_lt_top (A : ChartCover d M) {e : M → Model p}
    (he : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model p) ∞ e)
    (f : M ≃ₘ⟮𝓘(ℝ, Model d), 𝓘(ℝ, Model d)⟯ M) (k : ℕ) :
    ckDisplacement A e k f < ⊤ := by
  classical
  have hb (i : Fin A.size) (j : Fin (k + 1)) :
      ∃ C : ℝ≥0, ∀ x : A.patch i,
        let φ := chartAt (Model d) (A.center i)
        ‖iteratedFDeriv ℝ (j : ℕ) (fun y ↦ e (f (φ.symm y)) - e (φ.symm y)) (φ x)‖₊ ≤ C := by
    let φ := chartAt (Model d) (A.center i)
    let u : Model d → Model p := fun y ↦ e (f (φ.symm y)) - e (φ.symm y)
    have hK := (A.compact i).image_of_continuousOn (φ.continuousOn.mono (A.subset_source i))
    have hs : φ '' A.patch i ⊆ φ.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact φ.map_source (A.subset_source i hx)
    have hj : ((j : ℕ) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
    have hcont : ContinuousOn (iteratedFDeriv ℝ (j : ℕ) u) φ.target :=
      ContinuousOn.continuousOn_iteratedFDeriv
        (smooth_chart_displacement he f (A.center i)) φ.open_target hj
    obtain ⟨C, hC⟩ := hK.bddAbove_image (hcont.mono hs).nnnorm
    exact ⟨C, fun x ↦ hC ⟨φ x, ⟨x, x.property, rfl⟩, rfl⟩⟩
  choose C hC using hb
  let K := (Finset.univ : Finset (Fin A.size × Fin (k + 1))).sup (fun ij ↦ C ij.1 ij.2)
  apply lt_of_le_of_lt _ (ENNReal.coe_lt_top (r := K))
  unfold ckDisplacement
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun x ↦ ?_
  rw [enorm_eq_nnnorm, ENNReal.coe_le_coe]
  exact (hC i j x).trans (Finset.le_sup (f := fun ij ↦ C ij.1 ij.2) (Finset.mem_univ (i, j)))

private theorem rate_of_eventually {a : ℕ → ℝ≥0∞} (ha : ∀ m, a m < ⊤)
    {C : ℝ≥0} (hC : ∀ᶠ m in atTop, a m ≤ (C : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞)) :
    ∃ D : ℝ≥0, ∀ m, a m ≤ (D : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let b : ℕ → ℝ≥0∞ := fun m ↦ a m * ((m + 1 : ℕ) : ℝ≥0∞)
  let D := C + (Finset.range N).sup (fun m ↦ (b m).toNNReal)
  refine ⟨D, fun m ↦ ?_⟩
  by_cases hm : N ≤ m
  · exact (hN m hm).trans (by gcongr; exact le_self_add)
  · have hmem : m ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hm)
    have hbound : (b m).toNNReal ≤ D :=
      (Finset.le_sup (f := fun m ↦ (b m).toNNReal) hmem).trans le_add_self
    have hfinite : b m ≠ ⊤ := ENNReal.mul_ne_top (ha m).ne (ENNReal.natCast_ne_top _)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    simpa only [b, ENNReal.coe_toNNReal hfinite] using ENNReal.coe_le_coe.mpr hbound


private theorem compact_bilinear_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hK : IsCompact K) (hB : ContinuousOn B K) (hp : ∀ x ∈ K, ∀ v ≠ 0, 0 < B x v v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x ∈ K, ∀ v, c * ‖v‖ ≤ Real.sqrt (B x v v) ∧ Real.sqrt (B x v v) ≤ C * ‖v‖ := by
  let U := K ×ˢ Metric.sphere (0 : E) 1
  let H : E × E → ℝ := fun z ↦ Real.sqrt (B z.1 z.2 z.2)
  have hU : IsCompact U := hK.prod (isCompact_sphere _ _)
  have hH : ContinuousOn H U :=
    Real.continuous_sqrt.comp_continuousOn
      (((hB.comp continuous_fst.continuousOn (fun z hz ↦ hz.1)).clm_apply
        continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)
  have hn (z : E × E) (hz : z ∈ U) : ‖z.2‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz.2
  have hpos (z : E × E) (hz : z ∈ U) : 0 < H z := by
    apply Real.sqrt_pos.2 (hp z.1 hz.1 z.2 ?_)
    intro h
    simpa [h] using hn z hz
  suffices H' : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ U, c ≤ H z ∧ H z ≤ C by
    obtain ⟨c, C, hc, hC, hb⟩ := H'
    refine ⟨c, C, hc, hC, fun x hx v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    let w := ‖v‖⁻¹ • v
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, Real.norm_eq_abs, abs_of_pos hnv, hnv.ne']
    have hw' : ‖v‖ • w = v := by simp [w, smul_smul, hnv.ne']
    have hmem : (x, w) ∈ U := ⟨hx, by simpa [Metric.mem_sphere, dist_zero_right] using hw⟩
    obtain ⟨hl, hu⟩ := hb _ hmem
    have hm : Real.sqrt (B x v v) = ‖v‖ * H (x, w) := by
      conv_lhs => rw [← hw']
      simp only [H, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [hm]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hl hnv.le,
      mul_le_mul_of_nonneg_left hu hnv.le]
  by_cases hne : U.Nonempty
  · obtain ⟨u, hu, hlu⟩ := hU.exists_isMinOn hne hH
    obtain ⟨v, hv, huv⟩ := hU.exists_isMaxOn hne hH
    exact ⟨H u, H v, hpos u hu, hpos v hv, fun z hz ↦ ⟨hlu hz, huv hz⟩⟩
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩

private theorem uniform_eball_subset {X : Type*} [PseudoEMetricSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x ∈ K, Metric.eball x δ ⊆ U := by
  obtain ⟨s, hs, _, hsub⟩ := lebesgue_number_of_compact_open hK hU hKU
  obtain ⟨δ, hδ, hss⟩ := uniformity_basis_edist_nnreal.mem_iff.mp hs
  refine ⟨δ, hδ, fun x hx y hy ↦ hsub x hx (hss ?_)⟩
  change edist x y < (δ : ℝ≥0∞)
  exact edist_comm y x ▸ hy

private theorem metric_continuous_bundle (g : SmoothMetric d M) :
    letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsContinuousRiemannianBundle (Model d) (TangentSpace (I d) : M → Type _) := by
  letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩

private theorem chart_edist_le [T2Space M] [CompactSpace M]
    (g : SmoothMetric d M) (a : M) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUs : U ⊆ (chartAt (Model d) a).source)
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ U, ∀ v : Model d,
      c * ‖v‖ ≤ Real.sqrt (chartMetric g a (chartAt (Model d) a x) v v)) :
    letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x ∈ K, ∀ y : M, riemannianEDist (I d) x y < δ →
      edist (chartAt (Model d) a x) (chartAt (Model d) a y) ≤
        ENNReal.ofReal c⁻¹ * riemannianEDist (I d) x y := by
  letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI := metric_continuous_bundle g
  letI : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (I d) M
  let φ := chartAt (Model d) a
  obtain ⟨δ, hδ, hδU⟩ := uniform_eball_subset hK hU hKU
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  let C := ENNReal.ofReal c⁻¹
  have hC₀ : C ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
  have hCfin : C ≠ ⊤ := ENNReal.ofReal_ne_top
  change edist (φ x) (φ y) ≤ C * riemannianEDist (I d) x y
  by_contra! hn
  rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl hC₀) (Or.inl hCfin)] at hn
  obtain ⟨γ, hγx, hγy, hγ, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt (lt_min hy hn) zero_lt_one
  have hγU : MapsTo γ (Icc 0 1) U := by
    intro t ht
    apply hδU x hx
    change riemannianEDist (I d) (γ t) x < δ
    rw [riemannianEDist_comm]
    exact (riemannianEDist_le_pathELength hγ.contMDiffOn hγx rfl ht.1).trans_lt
      ((pathELength_mono (a := (0 : ℝ)) (γ := γ) le_rfl ht.2).trans_lt
        (hlen.trans_le (min_le_left _ _)))
  have hder (z : M) (hz : z ∈ U) (v : TangentSpace (I d) z) :
      ‖mfderiv (I d) (I d) φ z v‖ₑ ≤ C * ‖v‖ₑ := by
    let w := mfderiv (I d) (I d) φ z v
    have hv := congrArg (fun L : Model d →L[ℝ] Model d ↦ L v)
      (chart_mfderiv_symm_comp (d := d) a z (hUs hz))
    change mfderiv (I d) (I d) φ.symm (φ z) w = v at hv
    have he : chartMetric g a (φ z) w w = g.inner z v v := by
      refine (chartMetric_apply g a (φ z) w w).trans ?_
      let B (z : M) : Model d →L[ℝ] Model d →L[ℝ] ℝ := g.inner z
      change B (φ.symm (φ z)) (mfderiv (I d) (I d) φ.symm (φ z) w)
        (mfderiv (I d) (I d) φ.symm (φ z) w) = B z v v
      rw [hv, φ.left_inv (hUs hz)]
    have h := hb z hz w
    rw [he] at h
    have hn : Real.sqrt (g.inner z v v) = ‖v‖ := (norm_eq_sqrt_real_inner v).symm
    rw [hn] at h
    let w₀ : Model d := w
    calc
      ‖w‖ₑ = ‖w₀‖ₑ := enorm_tangentSpace_vectorSpace
      _ = ENNReal.ofReal ‖w₀‖ := (ofReal_norm w₀).symm
      _ ≤ ENNReal.ofReal (c⁻¹ * ‖v‖) := by
        apply ENNReal.ofReal_le_ofReal
        rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm ‖w₀‖ c]
        exact h
      _ = C * ‖v‖ₑ := by
        change ENNReal.ofReal (c⁻¹ * ‖v‖) = ENNReal.ofReal c⁻¹ * ‖v‖ₑ
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ofReal_norm]
  let γ' := φ ∘ γ
  have hφ₀ : ContMDiffOn (I d) (I d) ∞ φ φ.source := contMDiffOn_chart
  have hφ : ContMDiffOn (I d) (I d) 1 φ φ.source := hφ₀.of_le (by simp)
  have hγ' : ContMDiffOn 𝓘(ℝ, ℝ) (I d) 1 γ' (Icc 0 1) :=
    hφ.comp hγ.contMDiffOn (fun t ht ↦ hUs (hγU ht))
  have hdist : edist (φ x) (φ y) ≤ pathELength (I d) γ' 0 1 := by
    rw [IsRiemannianManifold.out (I := I d)]
    exact riemannianEDist_le_pathELength hγ' (congrArg φ hγx) (congrArg φ hγy) zero_le_one
  have hp : pathELength (I d) γ' 0 1 ≤ C * pathELength (I d) γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
      ← lintegral_const_mul' _ _ hCfin]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    rw [show mfderiv 𝓘(ℝ, ℝ) (I d) γ' t =
        (mfderiv (I d) (I d) φ (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (I d) γ t) from
      mfderiv_comp t ((hφ.contMDiffAt (φ.open_source.mem_nhds (hUs (hγU ht)))).mdifferentiableAt
        one_ne_zero) (hγ.mdifferentiableAt one_ne_zero), ContinuousLinearMap.comp_apply]
    exact hder _ (hγU ht) _
  have hbad := (hdist.trans hp).trans_lt
    (ENNReal.mul_lt_mul_right hC₀ hCfin (hlen.trans_le (min_le_right _ _)))
  exact (lt_irrefl _ (hbad.trans_le ENNReal.mul_div_le))

private theorem chart_ball_mass [MeasurableSpace M] (μ : Measure M) [μ.IsOpenPosMeasure]
    (a : M) {K : Set (Model d)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (ht : ∀ z ∈ K, Metric.ball z r ⊆ (chartAt (Model d) a).target) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ z ∈ K, (c : ℝ≥0∞) ≤
      μ ((chartAt (Model d) a).symm '' Metric.ball z r) := by
  classical
  let φ := chartAt (Model d) a
  have hr' : 0 < r / 2 := by positivity
  let V := fun z : Model d ↦ Metric.ball z (r / 2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K ↦ V z)
    (fun _ ↦ Metric.isOpen_ball)
    (show K ⊆ ⋃ z : K, V z from fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hr'⟩)
  let m := fun z : Model d ↦ μ (φ.symm '' V z)
  have hm (z : Model d) (hz : z ∈ K) : 0 < m z := by
    have hV : V z ⊆ φ.target := (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans (ht z hz)
    apply (φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hV).measure_pos (μ := μ)
    exact (Set.nonempty_of_mem (Metric.mem_ball_self hr' : z ∈ V z)).image _
  let c := min 1 (s.inf fun z ↦ m z)
  have hc : 0 < c := lt_min zero_lt_one ((Finset.lt_inf_iff (by simp)).mpr
    (fun z _ ↦ hm z z.property))
  have hc' : c ≠ ⊤ := (min_le_left _ _).trans_lt ENNReal.one_lt_top |>.ne
  refine ⟨c.toNNReal, ?_, fun z hz ↦ ?_⟩
  · exact ENNReal.coe_pos.mp (by rwa [ENNReal.coe_toNNReal hc'])
  rw [ENNReal.coe_toNNReal hc']
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hs hz)
  refine (min_le_right _ _).trans ((Finset.inf_le hw).trans (measure_mono (image_mono ?_)))
  intro y hy
  change dist y z < r
  have h₁ : dist y w < r / 2 := hy
  have h₂ : dist z w < r / 2 := hzw
  linarith [dist_triangle_right y z w]

private theorem lintegral_rate_of_region {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s)
    {u : X → ℝ≥0∞} {b mass : ℝ≥0} (hm : (mass : ℝ≥0∞) ≤ μ s)
    (hbound : ∀ x ∈ s, (b : ℝ≥0∞) ≤ u x) {q : ℝ≥0∞}
    (hq : (∫⁻ x, u x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) ≤ q) :
    (b : ℝ≥0∞) * ((mass ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) ≤ q := by
  have hlow : (b : ℝ≥0∞) ^ (2 : ℕ) * (mass : ℝ≥0∞) ≤
      ∫⁻ x, u x ^ (2 : ℕ) ∂μ := by
    have hi : s.indicator (fun _ ↦ (b : ℝ≥0∞) ^ (2 : ℕ)) ≤ fun x ↦ u x ^ (2 : ℕ) := by
      intro x
      by_cases hx : x ∈ s
      · simpa [indicator_of_mem hx] using pow_le_pow_left' (hbound x hx) 2
      · simp [indicator_of_notMem hx]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (b : ℝ≥0∞) ^ (2 : ℕ))).trans
      ((lintegral_indicator_const hs _).symm.trans_le (lintegral_mono hi))
  have h := (ENNReal.rpow_le_rpow hlow (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans hq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul,
    show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ← ENNReal.coe_rpow_of_nonneg _ (by norm_num : 0 ≤ (1 / 2 : ℝ))] at h
  exact h

private noncomputable def chartIsometryDomain (a : M)
    (f : M ≃ₘ⟮I d, I d⟯ M) : Set (Model d) :=
  let φ := chartAt (Model d) a
  φ.target ∩ φ.symm ⁻¹' (f ⁻¹' φ.source)

private theorem isOpen_chartIsometryDomain (a : M) (f : M ≃ₘ⟮I d, I d⟯ M) :
    IsOpen (chartIsometryDomain a f) :=
  (chartAt (Model d) a).isOpen_inter_preimage_symm
    ((chartAt (Model d) a).open_source.preimage f.contMDiff.continuous)

private theorem contDiffOn_chartIsometry (a : M) (f : M ≃ₘ⟮I d, I d⟯ M) :
    let φ := chartAt (Model d) a
    ContDiffOn ℝ ∞ (φ ∘ f ∘ φ.symm) (chartIsometryDomain a f) := by
  let φ := chartAt (Model d) a
  let u := chartIsometryDomain a f
  have h₁ : ContMDiffOn (I d) (I d) ∞ (f ∘ φ.symm) u :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := I d) (x := a))).mono inter_subset_left
  exact contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_chart (I := I d) (x := a)).comp h₁ (fun _ h ↦ h.2))

private theorem hasFDerivAt_chart_jet (g : SmoothMetric d M) (a : M)
    (f : M ≃ₘ⟮I d, I d⟯ M) (hf : PreservesMetric g f) :
    let φ := chartAt (Model d) a
    let F := φ ∘ f ∘ φ.symm
    ∀ y ∈ chartIsometryDomain a f,
      HasFDerivAt (jet F) (jetField (chartMetric g a) (chartMetric g a) (jet F y)) y := by
  let φ := chartAt (Model d) a
  let F := φ ∘ f ∘ φ.symm
  let u := chartIsometryDomain a f
  let B := chartMetric g a
  change ∀ y ∈ u, HasFDerivAt (jet F) (jetField B B (jet F y)) y
  intro y hy
  have hny : u ∈ 𝓝 y := (isOpen_chartIsometryDomain a f).mem_nhds hy
  have hyt : y ∈ φ.target := hy.1
  have hFyt : F y ∈ φ.target := φ.map_source hy.2
  have hB := (contDiffOn_chartMetric g a).contDiffAt (φ.open_target.mem_nhds hyt)
  have hQ := (contDiffOn_chartMetric g a).contDiffAt (φ.open_target.mem_nhds hFyt)
  refine hasFDerivAt_jet (hB.differentiableAt (by simp)) (hQ.differentiableAt (by simp))
    ((contDiffOn_chartIsometry a f).contDiffAt hny) ?_
    (chartMetric_symm g a _) (chartMetric_pos g a hyt) (chartMetric_pos g a hFyt)
  exact (show ∀ᶠ z in 𝓝 y, z ∈ u from hny).mono
    fun z hz v w ↦ chartMetric_preserved g a f hf hz.1 hz.2 v w

private theorem hasFDerivAt_chart_jet_id (g : SmoothMetric d M) (a : M) {y : Model d}
    (hy : y ∈ (chartAt (Model d) a).target) :
    HasFDerivAt (jet (id : Model d → Model d))
      (jetField (chartMetric g a) (chartMetric g a) (jet id y)) y := by
  have h := ((contDiffOn_chartMetric g a).contDiffAt
    ((chartAt (Model d) a).open_target.mem_nhds hy)).differentiableAt (by simp)
  refine hasFDerivAt_jet h h contDiff_id.contDiffAt ?_ (chartMetric_symm g a y)
    (chartMetric_pos g a hy) (chartMetric_pos g a hy)
  exact Eventually.of_forall (fun _ _ _ ↦ by simp)

private theorem norm_fderiv_chartIsometry (g : SmoothMetric d M) (a : M)
    {S : Set (Model d)} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ y ∈ S, ∀ v : Model d,
      c * ‖v‖ ≤ Real.sqrt (chartMetric g a y v v) ∧
      Real.sqrt (chartMetric g a y v v) ≤ C * ‖v‖)
    (f : M ≃ₘ⟮I d, I d⟯ M) (hf : PreservesMetric g f)
    {y : Model d} (hy : y ∈ chartIsometryDomain a f) (hys : y ∈ S)
    (hfys : ((chartAt (Model d) a) ∘ f ∘ (chartAt (Model d) a).symm) y ∈ S) :
    ‖fderiv ℝ ((chartAt (Model d) a) ∘ f ∘ (chartAt (Model d) a).symm) y‖ ≤ C / c := by
  let F := ((chartAt (Model d) a) ∘ f ∘ (chartAt (Model d) a).symm)
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC hc.le)
  intro v
  have h := (hb (F y) hfys (fderiv ℝ F y v)).1
  rw [show chartMetric g a (F y) (fderiv ℝ F y v) (fderiv ℝ F y v) =
    chartMetric g a y v v from chartMetric_preserved g a f hf hy.1 hy.2 v v] at h
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using h.trans (hb y hys v).2)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
private theorem eventual_local_rate [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric d M) (μ : Measure M) [μ.IsOpenPosMeasure]
    (f : ℕ → (M ≃ₘ⟮I d, I d⟯ M)) (hf : ∀ m, PreservesMetric g (f m))
    (h₂ : ∀ m, l2Displacement g μ (f m) ≤ 1 / ((m + 1 : ℕ) : ℝ≥0∞))
    (hsmall : letI : RiemannianBundle (TangentSpace (I d) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ m in atTop, ∀ z, riemannianEDist (I d) (f m z) z < ε)
    (a : M) {e : M → Model p} (he : ContMDiff (I d) (I p) ∞ e) (j : ℕ)
    {x : Model d} (hx : x ∈ (chartAt (Model d) a).target) :
    let φ := chartAt (Model d) a
    ∃ r > (0 : ℝ), ∃ C : ℝ≥0, ∀ᶠ m in atTop, ∀ y ∈ Metric.ball x r,
      ‖iteratedFDeriv ℝ j (fun t ↦ e (f m (φ.symm t)) - e (φ.symm t)) y‖ₑ ≤
        (C : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) := by
  letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI := metric_continuous_bundle g
  letI : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (I d) M
  let φ := chartAt (Model d) a
  obtain ⟨R₀, hR₀, hR₀t⟩ := Metric.mem_nhds_iff.mp (φ.open_target.mem_nhds hx)
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let S := Metric.closedBall x R
  let S₀ := Metric.closedBall x (R / 2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSt : S ⊆ φ.target := (Metric.closedBall_subset_ball (by dsimp [R]; linarith)).trans hR₀t
  have hSS : S₀ ⊆ Metric.ball x R := Metric.closedBall_subset_ball (by linarith)
  let K := φ.symm '' S₀
  let U := φ.symm '' Metric.ball x R
  have hS₀t : S₀ ⊆ φ.target := hSS.trans (Metric.ball_subset_closedBall.trans hSt)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (φ.symm.continuousOn.mono hS₀t)
  have hUt : Metric.ball x R ⊆ φ.target := Metric.ball_subset_closedBall.trans hSt
  have hU : IsOpen U := φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hUt
  have hKU : K ⊆ U := image_mono hSS
  have hUs : U ⊆ φ.source := by
    rintro z ⟨y, hy, rfl⟩
    exact φ.map_target (hUt hy)
  have hUS : MapsTo φ U S := by
    rintro z ⟨y, hy, rfl⟩
    rw [φ.right_inv (hUt hy)]
    exact Metric.ball_subset_closedBall hy
  let B := chartMetric g a
  obtain ⟨c, D, hc, hD, hB⟩ := compact_bilinear_bounds hS
    ((contDiffOn_chartMetric g a).continuousOn.mono hSt)
    (fun _ hy ↦ chartMetric_pos g a (hSt hy))
  obtain ⟨δ, hδ, hchart⟩ := chart_edist_le g a hK hU hKU hUs hc
    (fun z hz v ↦ (hB (φ z) (hUS hz) v).1)
  obtain ⟨ε, hε, hballU⟩ := uniform_eball_subset hK hU hKU
  let O : Set (State (Model d)) := φ.target ×ˢ (φ.target ×ˢ univ)
  have hO : IsOpen O := φ.open_target.prod (φ.open_target.prod isOpen_univ)
  let J : Set (State (Model d)) :=
    S ×ˢ (S ×ˢ Metric.closedBall (0 : Model d →L[ℝ] Model d) (max 1 (D / c)))
  have hJ : IsCompact J := hS.prod (hS.prod (isCompact_closedBall _ _))
  have hJO : J ⊆ O := fun _ hz ↦ ⟨hSt hz.1, hSt hz.2.1, mem_univ _⟩
  let V := jetField B B
  have hV : ContDiffOn ℝ ∞ V O := by
    intro z hz
    exact (contDiffAt_jetField
      ((contDiffOn_chartMetric g a).contDiffAt (φ.open_target.mem_nhds hz.1))
      ((contDiffOn_chartMetric g a).contDiffAt (φ.open_target.mem_nhds hz.2.1))
      (chartMetric_pos g a hz.1) (chartMetric_pos g a hz.2.1)).contDiffWithinAt
  let E := e ∘ φ.symm
  have hE : ContDiffOn ℝ ∞ E φ.target :=
    contMDiffOn_iff_contDiffOn.mp
      (he.comp_contMDiffOn (contMDiffOn_chart_symm (I := I d) (x := a)))
  let P : State (Model d) → Model p := fun z ↦ E z.2.1 - E z.1
  have hP : ContDiffOn ℝ ∞ P O := (hE.comp (by fun_prop) (fun _ hz ↦ hz.2.1)).sub
    (hE.comp (by fun_prop) (fun _ hz ↦ hz.1))
  obtain ⟨r, hr, hrR, L, hlocal⟩ := local_jet_estimate hO hJ hJO hV hP
    (fun y ↦ sub_self (E y)) j x (show 0 < R / 2 by positivity)
  have hrS : Metric.closedBall x r ⊆ S₀ := Metric.closedBall_subset_closedBall hrR
  have hreg {z : Model d} (hz : z ∈ Metric.closedBall x (r / 2)) :
      Metric.ball z (r / 32) ⊆ Metric.closedBall x r := by
    intro y hy
    have h₁ : dist y z < r / 32 := hy
    have h₂ : dist z x ≤ r / 2 := hz
    change dist y x ≤ r
    linarith [dist_triangle y z x]
  obtain ⟨mass, hmass, hmeasure⟩ := chart_ball_mass μ a (isCompact_closedBall x (r / 2))
    (show 0 < r / 32 by positivity) (fun _ hz ↦ (hreg hz).trans (hrS.trans hS₀t))
  let β : ℝ≥0 := ⟨c * r / 32, by positivity⟩
  let b : ℝ≥0 := β * mass ^ (1 / 2 : ℝ)
  have hb : 0 < b := by
    apply mul_pos
    · exact NNReal.coe_pos.mp (show 0 < c * r / 32 by positivity)
    · exact NNReal.rpow_pos hmass
  refine ⟨r, hr, L / b, ?_⟩
  filter_upwards [hsmall ε hε, hsmall δ hδ] with m hmε hmδ y hy
  let F := φ ∘ f m ∘ φ.symm
  let u := chartIsometryDomain a (f m)
  have hmaps (t : Model d) (ht : t ∈ Metric.closedBall x r) : f m (φ.symm t) ∈ U := by
    apply hballU (φ.symm t) ⟨t, hrS ht, rfl⟩
    exact hmε (φ.symm t)
  have hru : Metric.closedBall x r ⊆ u := fun t ht ↦ ⟨hS₀t (hrS ht), hUs (hmaps t ht)⟩
  have hy' : y ∈ Metric.closedBall x r := Metric.ball_subset_closedBall hy
  have hJf : MapsTo (jet F) (Metric.closedBall x r) J := by
    intro t ht
    have htS : t ∈ S := Metric.ball_subset_closedBall (hSS (hrS ht))
    have hFtS : F t ∈ S := hUS (hmaps t ht)
    refine ⟨htS, hFtS, ?_⟩
    change dist (fderiv ℝ F t) 0 ≤ max 1 (D / c)
    rw [dist_zero_right]
    exact (norm_fderiv_chartIsometry g a hc hD.le hB (f m) (hf m) (hru ht) htS hFtS).trans
      (le_max_right _ _)
  have hJi : MapsTo (jet id) (Metric.closedBall x r) J := by
    intro t ht
    have htS : t ∈ S := Metric.ball_subset_closedBall (hSS (hrS ht))
    refine ⟨htS, htS, ?_⟩
    change dist (fderiv ℝ (id : Model d → Model d) t) 0 ≤ max 1 (D / c)
    rw [dist_zero_right, fderiv_id]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
  obtain ⟨A, hA, hCk, z, hz, hlarge⟩ := hlocal F u (isOpen_chartIsometryDomain a (f m)) hru
    (contDiffOn_chartIsometry a (f m)) (hasFDerivAt_chart_jet g a (f m) (hf m))
    (fun t ht ↦ hasFDerivAt_chart_jet_id g a ht.1) hJf hJi
  lift A to ℝ≥0 using hA
  let W := φ.symm '' Metric.ball z (r / 32)
  have hWt : Metric.ball z (r / 32) ⊆ φ.target := (hreg hz).trans (hrS.trans hS₀t)
  have hW : MeasurableSet W := (φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hWt).measurableSet
  let Cdist := ENNReal.ofReal c⁻¹
  have hCdist₀ : Cdist ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
  have hCdistfin : Cdist ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwlarge (w : M) (hw : w ∈ W) :
      ((β * A : ℝ≥0) : ℝ≥0∞) ≤ riemannianEDist (I d) (f m w) w := by
    obtain ⟨t, ht, rfl⟩ := hw
    have ht' : t ∈ Metric.closedBall x r := hreg hz ht
    have htK : φ.symm t ∈ K := ⟨t, hrS ht', rfl⟩
    have hlt := hmδ (φ.symm t)
    rw [riemannianEDist_comm] at hlt
    have hd := hchart (φ.symm t) htK (f m (φ.symm t)) hlt
    rw [φ.right_inv (hWt ht), edist_comm, edist_eq_enorm_sub, riemannianEDist_comm] at hd
    change ‖F t - t‖ₑ ≤ Cdist * riemannianEDist (I d) (f m (φ.symm t)) (φ.symm t) at hd
    apply (ENNReal.mul_le_mul_iff_right hCdist₀ hCdistfin).mp
    refine le_trans ?_ hd
    have heq : Cdist * ((β * A : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (r * (A : ℝ) / 32) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      congr 1
      change c⁻¹ * (c * r / 32 * (A : ℝ)) = r * (A : ℝ) / 32
      field_simp [hc.ne'] <;> ring
    rw [heq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
    exact hlarge t ht
  have hrate := lintegral_rate_of_region μ hW (hmeasure z hz) hwlarge (h₂ m)
  have hrate' : ((A * b : ℝ≥0) : ℝ≥0∞) ≤ 1 / ((m + 1 : ℕ) : ℝ≥0∞) := by
    convert hrate using 1
    rw [← ENNReal.coe_mul]
    congr 1
    dsimp [b]
    ac_rfl
  have hEeq : P ∘ jet F =ᶠ[𝓝 y] fun t ↦ e (f m (φ.symm t)) - e (φ.symm t) := by
    filter_upwards [show ∀ᶠ t in 𝓝 y, t ∈ u from
      (isOpen_chartIsometryDomain a (f m)).mem_nhds (hru hy')] with t ht
    change e (φ.symm (φ (f m (φ.symm t)))) - e (φ.symm t) = _
    rw [φ.left_inv ht.2]
  rw [← (hEeq.iteratedFDeriv ℝ j).eq_of_nhds]
  calc
    ‖iteratedFDeriv ℝ j (P ∘ jet F) y‖ₑ ≤ ((L * A : ℝ≥0) : ℝ≥0∞) := by
      simpa only [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul] using
        ENNReal.ofReal_le_ofReal (hCk y hy')
    _ = ((L / b : ℝ≥0) : ℝ≥0∞) * ((A * b : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_mul]
      congr 1
      rw [mul_comm A b, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
    _ ≤ ((L / b : ℝ≥0) : ℝ≥0∞) * (1 / ((m + 1 : ℕ) : ℝ≥0∞)) :=
      mul_le_mul_of_nonneg_left hrate' (by positivity)
    _ = _ := by
      rw [one_div]
      exact (div_eq_mul_inv _ _).symm

private theorem eventual_rate_on_compact {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : IsCompact K) {u : ℕ → E → ℝ≥0∞}
    (h : ∀ x ∈ K, ∃ r > (0 : ℝ), ∃ C : ℝ≥0, ∀ᶠ m in atTop, ∀ y ∈ Metric.ball x r,
      u m y ≤ (C : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ᶠ m in atTop, ∀ y ∈ K,
      u m y ≤ (C : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) := by
  classical
  choose r hr C hC using fun x : K ↦ h x x.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x (r x))
    (fun _ ↦ Metric.isOpen_ball)
    (show K ⊆ ⋃ x : K, Metric.ball x (r x) from
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  refine ⟨s.sup C, ?_⟩
  filter_upwards [Filter.eventually_all_finset s |>.2 fun x _ ↦ hC x] with m hm y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hs hy)
  exact (hm x hx y hxy).trans (by gcongr; exact Finset.le_sup hx)

private theorem eventually_small_riemannianEDist [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    (g : SmoothMetric d M) (μ : Measure M) [μ.IsOpenPosMeasure]
    (f : ℕ → (M ≃ₘ⟮I d, I d⟯ M)) (hf : ∀ m, PreservesMetric g (f m))
    (h₂ : ∀ m, l2Displacement g μ (f m) ≤ 1 / ((m + 1 : ℕ) : ℝ≥0∞)) :
    letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ m in atTop, ∀ z, riemannianEDist (I d) (f m z) z < ε := by
  letI : RiemannianBundle (TangentSpace (I d) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI := metric_continuous_bundle g
  letI : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (I d) M
  have hlip (m : ℕ) : LipschitzWith 1 (f m : M → M) := by
    intro x y
    simp only [ENNReal.coe_one, one_mul]
    change riemannianEDist (I d) (f m x) (f m y) ≤ riemannianEDist (I d) x y
    exact riemannianEDist_preserved_le g (f m) (hf m) x y
  exact eventually_uniform_displacement μ (fun m ↦ f m) hlip h₂

end Manifold

end OMA.MO461957

open OMA.MO461957 OMA.S_mo_461957 MeasureTheory Filter Set Manifold in
open scoped Manifold ContDiff ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_461957.main := by
  intro d M _ _ _ _ _ _ _ g μ hμ A p e he _ _ f hf h₂ k
  classical
  letI : μ.IsOpenPosMeasure := openPosMeasure_of_metricVolume g μ hμ
  have hsmall := eventually_small_riemannianEDist g μ f hf h₂
  have h (ij : Fin A.size × Fin (k + 1)) :
      ∃ C : ℝ≥0, ∀ᶠ m in atTop, ∀ x : A.patch ij.1,
        let φ := chartAt (Model d) (A.center ij.1)
        ‖iteratedFDeriv ℝ (ij.2 : ℕ) (fun y ↦ e (f m (φ.symm y)) - e (φ.symm y)) (φ x)‖ₑ ≤
          (C : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) := by
    let φ := chartAt (Model d) (A.center ij.1)
    let K := φ '' A.patch ij.1
    have hK : IsCompact K :=
      (A.compact ij.1).image_of_continuousOn (φ.continuousOn.mono (A.subset_source ij.1))
    have hKt : K ⊆ φ.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact φ.map_source (A.subset_source ij.1 hx)
    obtain ⟨C, hC⟩ := eventual_rate_on_compact hK
      (fun y hy ↦ eventual_local_rate g μ f hf h₂ hsmall (A.center ij.1) he ij.2 (hKt hy))
    exact ⟨C, hC.mono fun m hm x ↦ hm (φ x) ⟨x, x.property, rfl⟩⟩
  choose C hC using h
  let D := (Finset.univ : Finset (Fin A.size × Fin (k + 1))).sup C
  apply rate_of_eventually (fun m ↦ ckDisplacement_lt_top A he (f m) k) (C := D)
  filter_upwards [Filter.eventually_all.2 hC] with m hm
  unfold ckDisplacement
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun x ↦ (hm (i, j) x).trans ?_
  gcongr
  exact Finset.le_sup (Finset.mem_univ (i, j))
