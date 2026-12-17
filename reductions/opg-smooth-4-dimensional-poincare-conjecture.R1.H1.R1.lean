import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1
import Mathlib

namespace OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1

open Metric Set Topology Function
open scoped Manifold ContDiff ContinuousMap

/-!
A compactness criterion from top integral homology and a disk recognition
reduction. Removing the interior of one embedded disk leaves a contractible
piece. The recognition step only specifies the image of its boundary.
We extend the change of boundary coordinates by coning and identify the
resulting quotient with the unit sphere using its two coordinate hemispheres.
-/

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev D := ↥(closedBall (0 : E) 1)
private abbrev S := ↥(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

private lemma bound (x : D) : ‖x.val‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using x.property

/-- Two continuous surjections from a compact space with the same fibers
give homeomorphic Hausdorff quotients. -/
private theorem matchFibers {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [TopologicalSpace Z] [T2Space Z]
    (f : X → Y) (g : X → Z) (hf : Continuous f) (hg : Continuous g)
    (sf : Surjective f) (sg : Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  let F : C(X, Y) := ⟨f, hf⟩
  let G : C(X, Z) := ⟨g, hg⟩
  have q : IsQuotientMap F := hf.isClosedMap.isQuotientMap hf sf
  have fact : FactorsThrough G F := fun x y => (h x y).mp
  let u := q.lift G fact
  have hu (x : X) : u (f x) = g x :=
    DFunLike.congr_fun (q.lift_comp G fact) x
  have bij : Bijective u := by
    constructor
    · intro a b
      obtain ⟨x, rfl⟩ := sf a
      obtain ⟨y, rfl⟩ := sf b
      rw [hu, hu]
      exact (h x y).mpr
    · intro z
      obtain ⟨x, rfl⟩ := sg z
      exact ⟨f x, hu x⟩
  let e := Equiv.ofBijective u bij
  have he : Continuous e := u.continuous
  exact ⟨he.homeoOfEquivCompactToT2, hu⟩

private noncomputable def cap (s : ℝ) (x : D) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (s * Real.sqrt (1 - ‖x.val‖ ^ 2)) x.val.ofLp)

private lemma cap_zero (s : ℝ) (x : D) :
    cap s x 0 = s * Real.sqrt (1 - ‖x.val‖ ^ 2) := by
  simp [cap]

private lemma cap_succ (s : ℝ) (x : D) (i : Fin 4) :
    cap s x i.succ = x.val i := by
  simp [cap]

private lemma square_split (v : EuclideanSpace ℝ (Fin 5)) (x : E)
    (h : ∀ i : Fin 4, v i.succ = x i) : ‖v‖ ^ 2 = (v 0) ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp only [h, Real.norm_eq_abs, sq_abs]

private noncomputable def hemi (s : ℝ) (hs : s ^ 2 = 1) (x : D) : S :=
  ⟨cap s x, by
    rw [mem_sphere, dist_zero_right]
    have he := square_split (cap s x) x.val (cap_succ s x)
    rw [cap_zero, mul_pow, hs, Real.sq_sqrt (by nlinarith [bound x, norm_nonneg x.val])] at he
    nlinarith [norm_nonneg (cap s x)]⟩

private lemma hemi_cont (s : ℝ) (hs : s ^ 2 = 1) : Continuous (hemi s hs) := by
  apply Continuous.subtype_mk
  unfold cap
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ j => simp only [Fin.cons_succ]; fun_prop

private lemma hemi_tail {s t : ℝ} {hs : s ^ 2 = 1} {ht : t ^ 2 = 1} {x y : D}
    (h : hemi s hs x = hemi t ht y) : x = y := by
  apply Subtype.ext
  ext i
  have he := congrArg (fun z : S => z.val i.succ) h
  exact (cap_succ s x i).symm.trans (he.trans (cap_succ t y i))

private noncomputable def north := hemi 1 (by norm_num)
private noncomputable def south := hemi (-1) (by norm_num)

private lemma seam (x y : D) : north x = south y ↔ x = y ∧ ‖x.val‖ = 1 := by
  constructor
  · intro h
    have he : x = y := hemi_tail h
    subst y
    refine ⟨rfl, ?_⟩
    have hz : cap 1 x 0 = cap (-1) x 0 := congrArg (fun z : S => z.val 0) h
    rw [cap_zero, cap_zero] at hz
    have h0 : Real.sqrt (1 - ‖x.val‖ ^ 2) = 0 := by linarith
    have hsq := (Real.sqrt_eq_zero (by nlinarith [bound x, norm_nonneg x.val])).mp h0
    nlinarith [norm_nonneg x.val]
  · rintro ⟨rfl, hx⟩
    apply Subtype.ext
    change cap 1 x = cap (-1) x
    ext i
    cases i using Fin.cases with
    | zero => simp [cap_zero, hx]
    | succ j => simp only [cap_succ]

private lemma cover : Surjective (Sum.elim north south) := by
  intro z
  let x : E := WithLp.toLp 2 (fun i : Fin 4 => z.val i.succ)
  have hz : ‖z.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using z.property
  have he := square_split z.val x (fun _ => rfl)
  rw [hz] at he
  let d : D := ⟨x, by rw [mem_closedBall, dist_zero_right]; nlinarith [sq_nonneg (z.val 0)]⟩
  have hs : Real.sqrt (1 - ‖d.val‖ ^ 2) = |z.val 0| := by
    change Real.sqrt (1 - ‖x‖ ^ 2) = _
    rw [show 1 - ‖x‖ ^ 2 = (z.val 0) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (z.val 0) with h | h
  · refine ⟨Sum.inl d, Subtype.ext ?_⟩
    change cap 1 d = z.val
    ext i
    cases i using Fin.cases with
    | zero => rw [cap_zero, hs, abs_of_nonneg h, one_mul]
    | succ j => exact cap_succ 1 d j
  · refine ⟨Sum.inr d, Subtype.ext ?_⟩
    change cap (-1) d = z.val
    ext i
    cases i using Fin.cases with
    | zero => rw [cap_zero, hs, abs_of_nonpos h]; ring
    | succ j => exact cap_succ (-1) d j

private abbrev B := ↥{x : D | ‖x.val‖ = 1}
private abbrev I := ↥(Icc (0 : ℝ) 1)

private noncomputable def ray (p : I × B) : D :=
  ⟨p.1.val • p.2.val.val, by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg p.1.property.1, show ‖p.2.val.val‖ = 1 from p.2.property, mul_one]
    exact p.1.property.2⟩

private lemma ray_norm (p : I × B) : ‖(ray p).val‖ = p.1.val := by
  change ‖p.1.val • p.2.val.val‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1,
    show ‖p.2.val.val‖ = 1 from p.2.property, mul_one]

private lemma ray_fibers (p q : I × B) :
    ray p = ray q ↔ p.1 = q.1 ∧ (p.1.val = 0 ∨ p.2 = q.2) := by
  rcases p with ⟨r, x⟩
  rcases q with ⟨s, y⟩
  constructor
  · intro h
    have hrs : r = s := Subtype.ext
      ((ray_norm (r, x)).symm.trans ((congrArg (fun d : D => ‖d.val‖) h).trans (ray_norm (s, y))))
    subst s
    refine ⟨rfl, or_iff_not_imp_left.mpr fun hr => ?_⟩
    exact Subtype.ext (Subtype.ext (smul_right_injective E hr (congrArg Subtype.val h)))
  · rintro ⟨hrs, h⟩
    change r = s at hrs
    subst s
    rcases h with hr | hxy
    · change r.val = 0 at hr
      apply Subtype.ext
      change r.val • x.val.val = r.val • y.val.val
      rw [hr, zero_smul, zero_smul]
    · change x = y at hxy
      rw [hxy]

private lemma ray_onto : Surjective ray := by
  intro x
  by_cases h : x.val = 0
  · let v : E := EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by simp [v]
    let y : B := ⟨⟨v, by rw [mem_closedBall, dist_zero_right, hv]⟩, hv⟩
    exact ⟨(⟨0, le_rfl, zero_le_one⟩, y), Subtype.ext ((zero_smul ℝ v).trans h.symm)⟩
  · have hp := norm_pos_iff.mpr h
    let v := ‖x.val‖⁻¹ • x.val
    have hv : ‖v‖ = 1 := by
      unfold v
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne']
    let y : B := ⟨⟨v, by rw [mem_closedBall, dist_zero_right, hv]⟩, hv⟩
    refine ⟨(⟨‖x.val‖, hp.le, bound x⟩, y), Subtype.ext ?_⟩
    change ‖x.val‖ • ‖x.val‖⁻¹ • x.val = x.val
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

/-- Coning needs no regularity of the angular change at the center. -/
private lemma extendBoundary (u : B ≃ₜ B) :
    ∃ e : D ≃ₜ D, ∀ x : B, e x.val = (u x).val := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_subtype_val.norm) continuous_const).isCompact
  let w := (Homeomorph.refl I).prodCongr u
  have hc : Continuous ray := by unfold ray; fun_prop
  obtain ⟨e, he⟩ := matchFibers ray (ray ∘ w) hc (hc.comp w.continuous)
    ray_onto (ray_onto.comp w.surjective) (by
      intro p q
      rw [Function.comp_apply, Function.comp_apply, ray_fibers, ray_fibers]
      change _ ↔ p.1 = q.1 ∧ (p.1.val = 0 ∨ u p.2 = u q.2)
      rw [u.injective.eq_iff])
  let one : I := ⟨1, zero_le_one, le_rfl⟩
  have hr (x : B) : ray (one, x) = x.val := Subtype.ext (one_smul ℝ x.val.val)
  refine ⟨e, fun x => ?_⟩
  have hx : e (ray (one, x)) = ray (one, u x) := he (one, x)
  rwa [hr, hr] at hx

private lemma glue {M : Type} [TopologicalSpace M] [T2Space M]
    (a b : D → M) (ha : Continuous a) (hb : Continuous b)
    (ia : Injective a) (ib : Injective b)
    (hs : ∀ z, z ∈ range a ∨ z ∈ range b)
    (hc : ∀ x y, a x = b y ↔ x = y ∧ ‖x.val‖ = 1) : Nonempty (M ≃ₜ S) := by
  have onto : Surjective (Sum.elim a b) := by
    intro z
    rcases hs z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  have ni : Injective north := fun _ _ h => hemi_tail h
  have si : Injective south := fun _ _ h => hemi_tail h
  obtain ⟨e, _⟩ := matchFibers (Sum.elim north south) (Sum.elim a b)
    ((hemi_cont _ _).sumElim (hemi_cont _ _)) (ha.sumElim hb) cover onto (by
      rintro (x | x) (y | y)
      · exact ni.eq_iff.trans ia.eq_iff.symm
      · exact (seam x y).trans (hc x y).symm
      · exact eq_comm.trans (((seam y x).trans (hc y x).symm).trans eq_comm)
      · exact si.eq_iff.trans ib.eq_iff.symm)
  exact ⟨e.symm⟩

private lemma boundaryChange {M : Type} [TopologicalSpace M] [T2Space M]
    (a b : B → M) (ha : Continuous a) (hb : Continuous b)
    (ia : Injective a) (ib : Injective b) (hr : range a = range b) :
    ∃ u : B ≃ₜ B, ∀ x, b (u x) = a x := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_subtype_val.norm) continuous_const).isCompact
  have ex (x : B) : ∃ y, b y = a x := by
    change a x ∈ range b
    rw [← hr]
    exact mem_range_self x
  choose f hf using ex
  have cf : Continuous f := (hb.isClosedEmbedding ib).isEmbedding.continuous_iff.mpr
    (show Continuous (b ∘ f) from (show b ∘ f = a from funext hf).symm ▸ ha)
  have bij : Bijective f := by
    constructor
    · intro x y h
      exact ia ((hf x).symm.trans ((congrArg b h).trans (hf y)))
    · intro y
      have hy : b y ∈ range a := hr.symm ▸ (mem_range_self y : b y ∈ range b)
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, ib ((hf x).trans hx)⟩
  have he : Continuous (Equiv.ofBijective f bij) := cf
  exact ⟨he.homeoOfEquivCompactToT2, hf⟩

/-- A disk and a second disk filling the complementary closed set suffice.
Only the boundary images are prescribed, with no pointwise matching. -/
private theorem recognize {M : Type} [TopologicalSpace M] [T2Space M]
    (a b : D → M) (ha : Continuous a) (hb : Continuous b)
    (ia : Injective a) (ib : Injective b)
    (hr : range b = (a '' {x : D | ‖x.val‖ < 1})ᶜ)
    (hd : range (fun x : B => a x.val) = range (fun x : B => b x.val)) :
    Nonempty (M ≃ₜ S) := by
  obtain ⟨u, hu⟩ := boundaryChange (fun x : B => a x.val) (fun x : B => b x.val)
    (ha.comp continuous_subtype_val) (hb.comp continuous_subtype_val)
    (ia.comp Subtype.val_injective) (ib.comp Subtype.val_injective) hd
  obtain ⟨e, he⟩ := extendBoundary u
  have eq (x : D) (hx : ‖x.val‖ = 1) : b (e x) = a x :=
    (congrArg b (he ⟨x, hx⟩)).trans (hu ⟨x, hx⟩)
  refine glue a (b ∘ e) ha (hb.comp e.continuous) ia (ib.comp e.injective) ?_ ?_
  · intro z
    by_cases hz : z ∈ range b
    · obtain ⟨x, rfl⟩ := hz
      exact Or.inr ⟨e.symm x, congrArg b (e.apply_symm_apply x)⟩
    · rw [hr, Set.mem_compl_iff, not_not] at hz
      obtain ⟨x, _, hx⟩ := hz
      exact Or.inl ⟨x, hx⟩
  · intro x y
    constructor
    · intro h
      have hx : ‖x.val‖ = 1 := by
        apply le_antisymm (bound x)
        apply le_of_not_gt
        intro lt
        have hm : a x ∈ range b := ⟨e y, h.symm⟩
        rw [hr] at hm
        exact hm ⟨x, lt, rfl⟩
      exact ⟨e.injective (ib ((eq x hx).trans h)), hx⟩
    · rintro ⟨rfl, hx⟩
      exact (eq x hx).symm

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

/-- Top integral homology vanishes for a connected noncompact four-manifold. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [ConnectedSpace M],
    ¬ CompactSpace M →
    IsZero (((singularHomologyFunctor (ModuleCat ℤ) 4).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M))

/-- The top integral homology of the standard sphere is nonzero. -/
def H2 : Prop :=
  ¬ IsZero (((singularHomologyFunctor (ModuleCat ℤ) 4).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)))

/-- Excise an open coordinate ball from a compact homotopy sphere.
The desired conclusion is contractibility of the remainder. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    [ConnectedSpace M] [CompactSpace M],
    Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    ∃ f : EuclideanSpace ℝ (Fin 4) → M, IsOpenEmbedding f ∧
      ContractibleSpace ↥((f '' ball 0 1)ᶜ)

/-- Disk recognition with a collared boundary. The ambient chart extends
past the unit sphere. The filling only needs to match the boundary as a set. -/
def H4 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    [ConnectedSpace M] [CompactSpace M],
    ∀ f : EuclideanSpace ℝ (Fin 4) → M, IsOpenEmbedding f →
    ContractibleSpace ↥((f '' ball 0 1)ᶜ) →
    ∃ b : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) → M,
      Continuous b ∧ Injective b ∧ range b = (f '' ball 0 1)ᶜ ∧
      b '' {x | ‖x.val‖ = 1} = f '' sphere 0 1

lemma compact_of_domination (h₁ : H1) (h₂ : H2)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [ConnectedSpace M]
    (a : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1), M))
    (b : C(M, ↥(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)))
    (h : (b.comp a).Homotopic (ContinuousMap.id ↥(sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))) :
    CompactSpace M := by
  by_contra hnc
  let F := (singularHomologyFunctor (ModuleCat ℤ) 4).obj (ModuleCat.of ℤ ℤ)
  let f := TopCat.ofHom a
  let g := TopCat.ofHom b
  have hz : IsZero (F.obj (TopCat.of M)) := h₁ M hnc
  apply h₂
  change IsZero (F.obj (TopCat.of S))
  rw [IsZero.iff_id_eq_zero, ← F.map_id]
  have eq : F.map (f ≫ g) = F.map (𝟙 (TopCat.of S)) := by
    obtain ⟨H⟩ := h
    exact (show TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of S)) from H
      ).congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) 4
  rw [← eq, F.map_comp, hz.eq_of_tgt (F.map f) 0, zero_comp]

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1.H1 := by
  intro h₁ h₂ h₃ h₄ M _ _ _ _ _ _ he
  obtain ⟨e⟩ := he
  have hc : CompactSpace M := compact_of_domination h₁ h₂ e.invFun e.toFun e.right_inv
  obtain ⟨f, hf, hK⟩ := h₃ M ⟨e⟩
  obtain ⟨b, hb, ib, hr, hd⟩ := h₄ M f hf hK
  let a : D → M := fun x => f x.val
  refine ⟨hc, recognize a b (hf.continuous.comp continuous_subtype_val) hb
    (hf.injective.comp Subtype.val_injective) ib ?_ ?_⟩
  · rw [hr]
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball, dist_zero_right] at hx
      exact ⟨⟨x, by rw [mem_closedBall, dist_zero_right]; exact hx.le⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, by rw [mem_ball, dist_zero_right]; exact hx, rfl⟩
  · have ha : range (fun x : B => a x.val) = f '' sphere 0 1 := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val.val, by rw [mem_sphere, dist_zero_right]; exact x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rw [mem_sphere, dist_zero_right] at hx
        exact ⟨⟨⟨x, by rw [mem_closedBall, dist_zero_right]; exact hx.le⟩, hx⟩, rfl⟩
    rw [ha, ← hd]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩

end OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1
