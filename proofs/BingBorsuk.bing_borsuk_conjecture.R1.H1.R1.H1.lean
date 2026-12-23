import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1
import Mathlib

/-!
For a homogeneous metrizable ANR of dimension one or two, take a small null
neighborhood and a minimal compact carrier for an extension obstruction.
A controlled homotopy transfers the obstruction to nearby images. The Baire
category argument for the homeomorphism action then gives interior to the
carrier. The proof treats an odd circle map and a two-point sign map as
the two possible obstructions.
-/

section

open Set Topology Metric

namespace BingBorsukCircleCarrier

variable {X : Type*} [TopologicalSpace X]

def inclusion {A B : Set X} (h : A ⊆ B) : C(A, B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- A circle-valued map on a closed set extends over an open neighborhood. -/
theorem circle_neighborhood_extension [NormalSpace X] {A : Set X}
    (hA : IsClosed A) (f : C(A, Circle)) :
    ∃ (U : Set X) (_ : IsOpen U) (hAU : A ⊆ U) (F : C(U, Circle)),
      F.comp (inclusion hAU) = f := by
  let f' : C(A, ℂ) := ⟨fun x => (f x : ℂ), continuous_subtype_val.comp f.continuous⟩
  obtain ⟨g, hg⟩ := f'.exists_restrict_eq hA
  have hgA (x : A) : g x = (f x : ℂ) := congrArg (fun m : C(A, ℂ) => m x) hg
  let U : Set X := {x | g x ≠ 0}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage g.continuous
  have hAU : A ⊆ U := by
    intro x hx hzero
    have h := hgA ⟨x, hx⟩
    change g x = (f ⟨x, hx⟩ : ℂ) at h
    rw [hzero] at h
    simpa [← h] using Circle.norm_coe (f ⟨x, hx⟩)
  let gU : C(U, ℂ) := g.restrict U
  have hnorm (x : U) : ‖gU x‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hcont : Continuous (fun x : U => ‖gU x‖⁻¹ • gU x) :=
    (gU.continuous.norm.inv₀ hnorm).smul gU.continuous
  have hunit (x : U) : ‖gU x‖⁻¹ • gU x ∈ Submonoid.unitSphere ℂ := by
    change ‖gU x‖⁻¹ • gU x ∈ sphere (0 : ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hnorm x)]
  let F : C(U, Circle) := ⟨fun x => ⟨‖gU x‖⁻¹ • gU x, hunit x⟩,
    hcont.subtype_mk hunit⟩
  refine ⟨U, hU, hAU, F, ?_⟩
  ext x
  change ‖g x‖⁻¹ • g x = (f x : ℂ)
  simp [hgA, Circle.norm_coe]

/-- A property of the map on a fixed compact subset realized by a circle-valued extension. -/
def HasCircleExtension (A D : Set X) (P : C(A, Circle) → Prop) : Prop :=
  ∃ (hAD : A ⊆ D) (f : C(D, Circle)), P (f.comp (inclusion hAD))

/-- Any compact obstruction to an extension property on a circle-valued map has a minimal
compact obstruction. In particular one can take `P` to be odd winding number. -/
theorem exists_minimal_circle_carrier [T2Space X] [NormalSpace X]
    {A K : Set X} (hK : IsCompact K) (hAK : A ⊆ K) (P : C(A, Circle) → Prop)
    (hobs : ¬ HasCircleExtension A K P) :
    ∃ D, IsCompact D ∧ A ⊆ D ∧ D ⊆ K ∧ ¬ HasCircleExtension A D P ∧
      ∀ E, IsCompact E → A ⊆ E → E ⊂ D → HasCircleExtension A E P := by
  let S : Set (Set X) := {D | IsCompact D ∧ A ⊆ D ∧ D ⊆ K ∧ ¬ HasCircleExtension A D P}
  have hKS : K ∈ S := ⟨hK, hAK, Subset.rfl, hobs⟩
  have hlower : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ I ∈ S, ∀ E ∈ c, I ⊆ E := by
    intro c hcS hc hcn
    obtain ⟨B, hB⟩ := hcn
    let : Nonempty c := ⟨⟨B, hB⟩⟩
    let I : Set X := ⋂ E : c, (E : Set X)
    have hclosed (E : c) : IsClosed (E : Set X) := (hcS E.property).1.isClosed
    have hIclosed : IsClosed I := isClosed_iInter hclosed
    have hIK : I ⊆ K := (iInter_subset (fun E : c => (E : Set X)) ⟨B, hB⟩).trans
      (hcS hB).2.2.1
    have hAI : A ⊆ I := subset_iInter (fun E => (hcS E.property).2.1)
    refine ⟨I, ⟨hK.of_isClosed_subset hIclosed hIK, hAI, hIK, ?_⟩,
      fun E hE => iInter_subset (fun F : c => (F : Set X)) ⟨E, hE⟩⟩
    rintro ⟨hAI', f, hf⟩
    obtain ⟨U, hU, hIU, F, hF⟩ := circle_neighborhood_extension hIclosed f
    have hdirected : Directed (· ⊇ ·) (fun E : c => (E : Set X)) := by
      intro E E'
      rcases hc.total E.property E'.property with hEE' | hE'E
      · exact ⟨E, Subset.rfl, hEE'⟩
      · exact ⟨E', hE'E, Subset.rfl⟩
    have hKU : IsCompact (K \ U) := hK.diff hU
    have hempty : ((K \ U) ∩ ⋂ E : c, (E : Set X)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨-, hxU⟩, hxI⟩
      exact hxU (hIU hxI)
    obtain ⟨E, hE⟩ := hKU.elim_directed_family_closed _ hclosed hempty hdirected
    have hEU : (E : Set X) ⊆ U := by
      intro x hxE
      by_contra! hxU
      have hx : x ∈ (K \ U) ∩ (E : Set X) := ⟨⟨(hcS E.property).2.2.1 hxE, hxU⟩, hxE⟩
      simp only [hE, notMem_empty] at hx
    let hAE : A ⊆ (E : Set X) := (hcS E.property).2.1
    apply (hcS E.property).2.2.2
    refine ⟨hAE, F.comp (inclusion hEU), ?_⟩
    convert hf using 1
    rw [← hF]
    ext x
    rfl
  obtain ⟨D, -, hD⟩ := zorn_superset_nonempty S hlower K hKS
  have hd := hD.prop
  refine ⟨D, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, ?_⟩
  intro E hE hAE hED
  by_contra! hnot
  have hm : E ∈ S := ⟨hE, hAE, hED.subset.trans hd.2.2.1, hnot⟩
  exact hED.not_ge (hD.le_of_le hm hED.subset)


end BingBorsukCircleCarrier

end

section

open Set Topology Metric

namespace BingBorsukCircleParity

/-- The squaring map on the unit circle is the restriction of the complex squaring cover. -/
theorem isCoveringMap_square : IsCoveringMap (fun z : Circle => z ^ 2) := by
  let S : Set ℂ := sphere 0 1
  let p (z : ℂ) := z ^ 2
  have hS : S ⊆ ({0} : Set ℂ)ᶜ := by
    intro z hz
    change z ≠ 0
    intro heq
    simp [S, heq] at hz
  have he : S = p ⁻¹' S := by
    ext z
    change z ∈ sphere (0 : ℂ) 1 ↔ z ^ 2 ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_pow]
    simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg z) zero_le_one).symm
  let e : Circle ≃ₜ (p ⁻¹' S : Set ℂ) := Homeomorph.setCongr he
  have hcov : IsCoveringMapOn p S := (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).mono hS
  have heq : S.restrictPreimage p ∘ e = (fun z : Circle => z ^ 2) := by
    funext z
    rfl
  rw [← heq]
  exact hcov.isCoveringMap_restrictPreimage.comp_homeomorph e

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A circle-valued map lies in the even parity class if it has a continuous square root. -/
def HasSquareRoot (f : C(X, Circle)) : Prop :=
  ∃ g : C(X, Circle), ∀ x, g x ^ 2 = f x

theorem HasSquareRoot.comp {f : C(Y, Circle)} (h : HasSquareRoot f) (g : C(X, Y)) :
    HasSquareRoot (f.comp g) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u.comp g, fun x => hu (g x)⟩

theorem HasSquareRoot.div {f g : C(X, Circle)} (hf : HasSquareRoot f) (hg : HasSquareRoot g) :
    HasSquareRoot (f / g) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u / v, fun x => ?_⟩
  change (u x / v x) ^ 2 = f x / g x
  rw [div_pow, hu, hv]

theorem HasSquareRoot.of_transition {a b f : C(X, Circle)}
    (ha : HasSquareRoot a) (hb : HasSquareRoot b) (h : ∀ x, b x = f x * a x) :
    HasSquareRoot f := by
  have he : b / a = f := by
    apply ContinuousMap.ext
    intro x
    change b x / a x = f x
    rw [h, mul_div_cancel_right]
  rw [← he]
  exact hb.div ha

theorem HasSquareRoot.const (z : Circle) : HasSquareRoot (ContinuousMap.const X z) := by
  refine ⟨ContinuousMap.const X (Circle.exp (Complex.arg z / 2)), fun _ => ?_⟩
  change (Circle.exp (Complex.arg z / 2)) ^ 2 = z
  rw [pow_two, ← Circle.exp_add, show Complex.arg z / 2 + Complex.arg z / 2 = Complex.arg z by ring,
    Circle.exp_arg]

/-- Parity is invariant under homotopy, by the covering-map homotopy lifting property. -/
theorem HasSquareRoot.of_homotopy {f g : C(X, Circle)}
    (hf : HasSquareRoot f) (H : f.Homotopy g) : HasSquareRoot g := by
  obtain ⟨q, hq⟩ := hf
  have h₀ (x : X) : H (0, x) = q x ^ 2 := (H.apply_zero x).trans (hq x).symm
  let G := isCoveringMap_square.liftHomotopy H.toContinuousMap q h₀
  refine ⟨⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => ?_⟩
  change G (1, x) ^ 2 = g x
  exact (congrFun (isCoveringMap_square.liftHomotopy_lifts H.toContinuousMap q h₀) (1, x)).trans
    (H.apply_one x)

theorem hasSquareRoot_iff_of_homotopic {f g : C(X, Circle)} (h : f.Homotopic g) :
    HasSquareRoot f ↔ HasSquareRoot g := by
  obtain ⟨H⟩ := h
  exact ⟨fun hf => hf.of_homotopy H, fun hg => hg.of_homotopy H.symm⟩

/-- The identity has odd parity. Uniqueness of lifts would make a square root composed
with squaring equal to the identity, but that composition identifies antipodal points. -/
theorem not_hasSquareRoot_id : ¬ HasSquareRoot (ContinuousMap.id Circle) := by
  rintro ⟨f, hf⟩
  have hf' (z : Circle) : f z ^ 2 = z := hf z
  let F (z : Circle) := f (z ^ 2)
  have he : F = id := isCoveringMap_square.eq_of_comp_eq
    (f.continuous.comp (continuous_id.pow 2)) continuous_id
    (funext fun z => hf' (z ^ 2)) (f 1) (by simp [F, hf'])
  have hsame : F (-(1 : Circle)) = F 1 := by
    dsimp [F]
    congr 1
    apply Circle.ext
    norm_num
  rw [he] at hsame
  exact Circle.neg_ne_self 1 hsame

/-- Bundle a homeomorphism as a continuous map. -/
def asContinuousMap (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

theorem hasSquareRoot_comp_homeomorph_iff (e : X ≃ₜ Y) {f : C(Y, Circle)} :
    HasSquareRoot (f.comp (asContinuousMap e)) ↔ HasSquareRoot f := by
  refine ⟨fun h => ?_, fun h => h.comp (asContinuousMap e)⟩
  convert h.comp (asContinuousMap e.symm) using 1
  apply ContinuousMap.ext
  intro x
  change f x = f (e (e.symm x))
  rw [e.apply_symm_apply]

theorem not_hasSquareRoot_homeomorph (e : X ≃ₜ Circle) :
    ¬ HasSquareRoot (asContinuousMap e) := by
  intro h
  apply not_hasSquareRoot_id
  convert h.comp (asContinuousMap e.symm) using 1
  apply ContinuousMap.ext
  exact fun z => (e.apply_symm_apply z).symm

open BingBorsukCircleCarrier hiding inclusion


/-- Existence of a circle-valued map on `D` with an odd restriction to `A`. -/
abbrev OddExtends (A D : Set X) : Prop :=
  HasCircleExtension A D (fun f => ¬ HasSquareRoot f)

/-- An odd circle-valued map on an anchor which contracts inside a compact set has a
minimal compact carrier. Along the contraction every extending map has even parity. -/
theorem exists_minimal_carrier_of_null_anchor [T2Space X] [NormalSpace X]
    {A K : Set X} (hK : IsCompact K) (hAK : A ⊆ K) (f₀ : C(A, Circle))
    (hf₀ : ¬ HasSquareRoot f₀) (k : K)
    (hnull : (_root_.BingBorsukCircleCarrier.inclusion hAK).Homotopic (ContinuousMap.const A k)) :
    ∃ D, IsCompact D ∧ A ⊂ D ∧ D ⊆ K ∧ ¬ OddExtends A D ∧
      ∀ E, IsCompact E → A ⊆ E → E ⊂ D → OddExtends A E := by
  have hno : ¬ OddExtends A K := by
    rintro ⟨hAK', f, hf⟩
    apply hf
    obtain ⟨H⟩ := hnull
    have H' : (ContinuousMap.const A (f k)).Homotopy (f.comp (_root_.BingBorsukCircleCarrier.inclusion hAK')) :=
      (ContinuousMap.Homotopy.refl f).comp H.symm
    exact (HasSquareRoot.const (f k)).of_homotopy H'
  obtain ⟨D, hD, hAD, hDK, hDno, hmin⟩ :=
    exists_minimal_circle_carrier hK hAK (fun f => ¬ HasSquareRoot f) hno
  refine ⟨D, hD, ssubset_of_subset_not_subset hAD ?_, hDK, hDno, hmin⟩
  intro hDA
  apply hDno
  refine ⟨hAD, f₀.comp (_root_.BingBorsukCircleCarrier.inclusion hDA), ?_⟩
  have hcomp : (f₀.comp (_root_.BingBorsukCircleCarrier.inclusion hDA)).comp (_root_.BingBorsukCircleCarrier.inclusion hAD) = f₀ := by
    apply ContinuousMap.ext
    intro a
    rfl
  rw [hcomp]
  exact hf₀

theorem exists_minimal_carrier_of_null_circle [T2Space X] [NormalSpace X]
    {A K : Set X} (hK : IsCompact K) (hAK : A ⊆ K) (e : A ≃ₜ Circle) (k : K)
    (hnull : (_root_.BingBorsukCircleCarrier.inclusion hAK).Homotopic (ContinuousMap.const A k)) :
    ∃ D, IsCompact D ∧ A ⊂ D ∧ D ⊆ K ∧ ¬ OddExtends A D ∧
      ∀ E, IsCompact E → A ⊆ E → E ⊂ D → OddExtends A E :=
  exists_minimal_carrier_of_null_anchor hK hAK (asContinuousMap e)
    (not_hasSquareRoot_homeomorph e) k hnull

/-- The image of a contraction is a compact initial carrier for a compact anchor. -/
theorem exists_minimal_carrier_in_open_set [T2Space X] [NormalSpace X]
    {A W : Set X} (hA : IsCompact A) (hne : A.Nonempty) (hAW : A ⊆ W)
    (f₀ : C(A, Circle)) (hf₀ : ¬ HasSquareRoot f₀) (hnull : (_root_.BingBorsukCircleCarrier.inclusion hAW).Nullhomotopic) :
    ∃ D, IsCompact D ∧ A ⊂ D ∧ D ⊆ W ∧ ¬ OddExtends A D ∧
      ∀ E, IsCompact E → A ⊆ E → E ⊂ D → OddExtends A E := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  obtain ⟨k, ⟨H⟩⟩ := hnull
  let H' (tx : unitInterval × A) : X := (H tx).val
  have hcont : Continuous H' := continuous_subtype_val.comp H.continuous
  let K : Set X := range H'
  have hK : IsCompact K := isCompact_range hcont
  have hAK : A ⊆ K := by
    intro x hx
    exact ⟨(0, ⟨x, hx⟩), congrArg Subtype.val (H.apply_zero ⟨x, hx⟩)⟩
  have hKW : K ⊆ W := by
    rintro _ ⟨tx, rfl⟩
    exact (H tx).property
  obtain ⟨a, ha⟩ := hne
  have hk : k.val ∈ K := ⟨(1, ⟨a, ha⟩), congrArg Subtype.val (H.apply_one ⟨a, ha⟩)⟩
  let G : (_root_.BingBorsukCircleCarrier.inclusion hAK).Homotopy (ContinuousMap.const A ⟨k.val, hk⟩) :=
    { toFun := fun tx => ⟨H' tx, mem_range_self tx⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun x => Subtype.ext (congrArg (fun w : W => w.val) (H.apply_zero x))
      map_one_left := fun x => Subtype.ext (congrArg (fun w : W => w.val) (H.apply_one x)) }
  obtain ⟨D, hD, hAD, hDK, hDno, hmin⟩ :=
    exists_minimal_carrier_of_null_anchor hK hAK f₀ hf₀ ⟨k.val, hk⟩ ⟨G⟩
  exact ⟨D, hD, hAD, hDK.trans hKW, hDno, hmin⟩

/-- A minimal odd-extension carrier is contained in any other obstructing compact set
when every circle-valued map on the intersection factors as a transition on the anchor. -/
theorem carrier_rigidity [T2Space X] {A D L : Set X}
    (hAD : A ⊆ D) (hAL : A ⊆ L) (hD : IsCompact D) (hL : IsCompact L)
    (hnD : ¬ OddExtends A D) (hnL : ¬ OddExtends A L)
    (hmin : ∀ E, IsCompact E → A ⊆ E → E ⊂ D → OddExtends A E)
    (hfactor : ∀ f : C(↥(D ∩ L), Circle), ∃ a : C(D, Circle), ∃ b : C(L, Circle),
      ∀ x : A, b ⟨x.val, hAL x.property⟩ =
        f ⟨x.val, hAD x.property, hAL x.property⟩ * a ⟨x.val, hAD x.property⟩) :
    D ⊆ L := by
  by_contra! hcontra
  have hproper : D ∩ L ⊂ D := ssubset_of_subset_not_subset inter_subset_left
    (fun h => hcontra (h.trans inter_subset_right))
  obtain ⟨hAi, f, hf⟩ := hmin _ (hD.inter_right hL.isClosed) (subset_inter hAD hAL) hproper
  obtain ⟨a, b, hab⟩ := hfactor f
  have ha : HasSquareRoot (a.comp (_root_.BingBorsukCircleCarrier.inclusion hAD)) := by
    by_contra hn
    exact hnD ⟨hAD, a, hn⟩
  have hb : HasSquareRoot (b.comp (_root_.BingBorsukCircleCarrier.inclusion hAL)) := by
    by_contra hn
    exact hnL ⟨hAL, b, hn⟩
  exact hf (ha.of_transition hb hab)

/-- If two anchor inclusions are homotopic within a containing set, an extension with odd
restriction along one anchor yields an extension with odd restriction along the other. -/
theorem no_oddExtension_along_trace {A B D M : Set X} (e : A ≃ₜ B)
    (hAD : A ⊆ D) (hDM : D ⊆ M) (hBM : B ⊆ M)
    (H : (_root_.BingBorsukCircleCarrier.inclusion (hAD.trans hDM)).Homotopic ((_root_.BingBorsukCircleCarrier.inclusion hBM).comp (asContinuousMap e)))
    (hD : ¬ OddExtends A D) : ¬ OddExtends B M := by
  rintro ⟨hBM', f, hf⟩
  apply hf
  apply (hasSquareRoot_comp_homeomorph_iff e).mp
  obtain ⟨H⟩ := H
  have H' : (f.comp (_root_.BingBorsukCircleCarrier.inclusion (hAD.trans hDM))).Homotopy
      ((f.comp (_root_.BingBorsukCircleCarrier.inclusion hBM')).comp (asContinuousMap e)) :=
    (ContinuousMap.Homotopy.refl f).comp H
  apply HasSquareRoot.of_homotopy _ H'
  by_contra hn
  exact hD ⟨hAD, f.comp (_root_.BingBorsukCircleCarrier.inclusion hDM), hn⟩

/-- Odd extensions pull back along an ambient homeomorphism. -/
theorem OddExtends.of_image (g : X ≃ₜ Y) {A D : Set X}
    (h : OddExtends (g '' A) (g '' D)) : OddExtends A D := by
  obtain ⟨hi, f, hf⟩ := h
  have hAD : A ⊆ D := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hi (mem_image_of_mem g hx)
    rwa [← g.injective heq]
  refine ⟨hAD, f.comp (asContinuousMap (g.image D)), fun hroot => hf ?_⟩
  apply (hasSquareRoot_comp_homeomorph_iff (g.image A)).mp
  have heq : (f.comp (asContinuousMap (g.image D))).comp (_root_.BingBorsukCircleCarrier.inclusion hAD) =
      (f.comp (_root_.BingBorsukCircleCarrier.inclusion hi)).comp (asContinuousMap (g.image A)) := by
    apply ContinuousMap.ext
    intro x
    rfl
  exact heq ▸ hroot

theorem oddExtends_image_iff (g : X ≃ₜ Y) {A D : Set X} :
    OddExtends (g '' A) (g '' D) ↔ OddExtends A D := by
  refine ⟨OddExtends.of_image g, fun h => ?_⟩
  apply OddExtends.of_image g.symm
  simpa only [image_image, Homeomorph.symm_apply_apply, image_id']

/-- The minimality of an odd-extension carrier survives an ambient homeomorphism. -/
theorem image_carrier_minimal (g : X ≃ₜ Y) {A D : Set X}
    (hmin : ∀ E, IsCompact E → A ⊆ E → E ⊂ D → OddExtends A E) :
    ∀ E, IsCompact E → g '' A ⊆ E → E ⊂ g '' D → OddExtends (g '' A) E := by
  intro E hE hAE hED
  have hpreA : A ⊆ g.symm '' E := by
    intro x hx
    exact ⟨g x, hAE (mem_image_of_mem g hx), g.symm_apply_apply x⟩
  have hpreD : g.symm '' E ⊂ D := by
    apply ssubset_of_subset_not_subset
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hED.subset hx
      simpa only [Homeomorph.symm_apply_apply]
    · intro h
      apply hED.not_ge
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, heq⟩ := h hx
      rwa [← heq, g.apply_symm_apply]
  have h := (oddExtends_image_iff g).mpr (hmin _ (hE.image g.symm.continuous) hpreA hpreD)
  simpa only [image_image, Homeomorph.apply_symm_apply, image_id'] using h


end BingBorsukCircleParity

end

section

open Set Topology

namespace BingBorsukCompactOrbit

variable {X : Type*} [TopologicalSpace X]

/-- The restriction of an ambient homeomorphism to a fixed compact set. -/
def restrictHomeomorph (D : Set X) (h : X ≃ₜ X) : C(D, X) :=
  ⟨fun x => h x.1, h.continuous.comp continuous_subtype_val⟩

/-- An orbitwise small-motion condition on a compact set makes it a compact neighborhood
somewhere. The topology on restrictions alone supplies the countable covering. -/
theorem interior_nonempty_of_orbit_locally_stable
    [T2Space X] [SecondCountableTopology X] [BaireSpace X]
    {D : Set X} (hD : IsCompact D) {p : X}
    (htrans : ∀ x : X, ∃ h : X ≃ₜ X, h p = x)
    (U : Set C(D, X)) (hU : IsOpen U)
    (hid : restrictHomeomorph D (Homeomorph.refl X) ∈ U)
    (hs : ∀ g : X ≃ₜ X, restrictHomeomorph D g ∈ U → g p ∈ D) :
    (interior D).Nonempty := by
  let : Nonempty X := ⟨p⟩
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let post (q : X ≃ₜ X) : C(X, X) := ⟨q.symm, q.symm.continuous⟩
  let V (q : X ≃ₜ X) : Set C(D, X) :=
    (post q).comp ⁻¹' U
  have hV (q : X ≃ₜ X) : IsOpen (V q) :=
    hU.preimage (post q).continuous_postcomp
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  let : Countable T := hT.to_subtype
  have hcoverX : (⋃ q : T, (q.1 : X → X) '' D) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨h, hh⟩ := htrans x
    have hself : restrictHomeomorph D h ∈ V h := by
      change (post h).comp (restrictHomeomorph D h) ∈ U
      have heq : (post h).comp (restrictHomeomorph D h) =
          restrictHomeomorph D (Homeomorph.refl X) := by
        ext y
        exact h.symm_apply_apply y.1
      rwa [heq]
    have hhV : restrictHomeomorph D h ∈ ⋃ q ∈ T, V q := by
      rw [hcover]
      exact mem_iUnion.mpr ⟨h, hself⟩
    obtain ⟨q, hq, hhq⟩ := mem_iUnion₂.mp hhV
    have hgp : q.symm (h p) ∈ D := hs (h.trans q.symm) hhq
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, q.symm (h p), hgp, ?_⟩
    change q (q.symm (h p)) = x
    rw [q.apply_symm_apply, hh]
  obtain ⟨q, hq⟩ := nonempty_interior_of_iUnion_of_closed
    (fun q : T => (hD.image q.1.continuous).isClosed) hcoverX
  rw [← q.1.image_interior] at hq
  exact hq.of_image


end BingBorsukCompactOrbit

end

section

open Set Topology Metric

namespace BingBorsukControlledHomotopy

/-- Near the inclusion of a compact subset, every map can be joined to the
inclusion by a homotopy with compact trace inside a prescribed open set.
The hypothesis is the convex neighborhood retraction available for a metric ANR. -/
theorem exists_controlled_trace {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) (e : C(X, C)) (r : C → X)
    {U : Set C} (hU : IsOpen U) (hr : ContinuousOn r U)
    (heU : ∀ x, e x ∈ U) (hret : ∀ x, r (e x) = x)
    {A O : Set X} (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ V : Set C(A, X), IsOpen V ∧ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ∈ V ∧
      ∀ f ∈ V, ∃ H : C(unitInterval × A, X),
        (∀ a, H (0, a) = a.val) ∧ (∀ a, H (1, a) = f a) ∧ range H ⊆ O := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let idA : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let W : Set C := U ∩ r ⁻¹' O
  have hW : IsOpen W := hr.isOpen_inter_preimage hU hO
  have hKW : range (e.comp idA) ⊆ W := by
    rintro _ ⟨a, rfl⟩
    change e a.val ∈ U ∧ r (e a.val) ∈ O
    refine ⟨heU a, ?_⟩
    rw [hret]
    exact hAO a.property
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_range (e.comp idA).continuous).exists_thickening_subset_open
    hW hKW
  let V : Set C(A, X) := e.comp ⁻¹' ball (e.comp idA) δ
  refine ⟨V, isOpen_ball.preimage e.continuous_postcomp, mem_ball_self hδ, ?_⟩
  intro f hf
  have hclose (a : A) : dist (e (f a)) (e a) < δ :=
    (ContinuousMap.dist_lt_iff hδ).mp hf a
  let seg (ta : unitInterval × A) : C :=
    ⟨AffineMap.lineMap (e ta.2).val (e (f ta.2)).val (ta.1 : ℝ),
      hC.lineMap_mem (e ta.2).property (e (f ta.2)).property ta.1.property⟩
  have hseg (ta : unitInterval × A) : seg ta ∈ W := by
    apply hthick
    apply mem_thickening_iff.mpr
    refine ⟨e ta.2, ⟨ta.2, rfl⟩, ?_⟩
    change dist (AffineMap.lineMap (e ta.2).val (e (f ta.2)).val (ta.1 : ℝ)) (e ta.2).val < δ
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ta.1.property.1, ← dist_eq_norm]
    have hle : (ta.1 : ℝ) * dist (e (f ta.2)).val (e ta.2).val ≤
        dist (e (f ta.2)).val (e ta.2).val := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ta.1.property.2
        (show 0 ≤ dist (e (f ta.2)).val (e ta.2).val from dist_nonneg)
    exact hle.trans_lt (hclose ta.2)
  have hcont : Continuous seg := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  let H : C(unitInterval × A, X) :=
    ⟨r ∘ seg, continuousOn_univ.mp (hr.comp hcont.continuousOn (fun ta _ => (hseg ta).1))⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro a
    change r (seg (0, a)) = a.val
    rw [show seg (0, a) = e a from Subtype.ext (AffineMap.lineMap_apply_zero _ _), hret]
  · intro a
    change r (seg (1, a)) = f a
    rw [show seg (1, a) = e (f a) from Subtype.ext (AffineMap.lineMap_apply_one _ _), hret]
  · rintro _ ⟨ta, rfl⟩
    exact (hseg ta).2

end BingBorsukControlledHomotopy

end

section

open Set Metric Topology
open scoped BigOperators

namespace BingBorsukCoverDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem dense_compl_of_direction_ne_top (S : AffineSubspace ℝ E)
    (hS : (S : Set E).Nonempty) (hproper : S.direction ≠ ⊤) : Dense (S : Set E)ᶜ := by
  obtain ⟨q, hq⟩ := hS
  have hd : Dense (S.direction : Set E)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
    exact fun h => hproper (S.direction.eq_top_of_nonempty_interior' h)
  let e : E ≃ₜ E := Homeomorph.addRight (-q)
  have he := e.isOpenQuotientMap.dense_preimage_iff.mpr hd
  convert he using 1
  ext x
  change (x ∉ (S : Set E)) ↔ x + -q ∉ (S.direction : Set E)
  rw [← sub_eq_add_neg]
  apply not_congr
  change x ∈ S ↔ x - q ∈ S.direction
  have hback : (x - q) +ᵥ q = x := by simp [vadd_eq_add]
  rw [← S.vadd_mem_iff_mem_direction (x - q) hq, hback]

/-- A single sufficiently small translation avoids all affine combinations
supported on at most the dimension of the ambient vector space. -/
private theorem exists_small_avoiding {ι : Type*} [Fintype ι] (v : ι → E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E, ‖a‖ < ε ∧ ∀ (t : Finset ι), t.Nonempty →
      t.card ≤ Module.finrank ℝ E → a ∉ affineSpan ℝ (v '' (t : Set ι)) := by
  classical
  let J := {t : Finset ι // t.Nonempty ∧ t.card ≤ Module.finrank ℝ E}
  let S (t : J) : AffineSubspace ℝ E := affineSpan ℝ (v '' (t.1 : Set ι))
  have hS (t : J) : (S t : Set E).Nonempty :=
    ((show (t.1 : Set ι).Nonempty from t.2.1).image v).mono (subset_affineSpan ℝ _)
  have hdirection (t : J) : (S t).direction ≠ ⊤ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero t.2.1.card_ne_zero
    have hle : Module.finrank ℝ (S t).direction ≤ k := by
      change Module.finrank ℝ (affineSpan ℝ (v '' (t.1 : Set ι))).direction ≤ k
      rw [direction_affineSpan, ← Finset.coe_image]
      exact finrank_vectorSpan_image_finset_le ℝ v t.1 hk
    intro htop
    rw [htop, finrank_top] at hle
    have hcard := t.2.2
    omega
  have hopen (t : J) : IsOpen (S t : Set E)ᶜ := (S t).closed_of_finiteDimensional.isOpen_compl
  have hdense (t : J) : Dense (S t : Set E)ᶜ :=
    dense_compl_of_direction_ne_top (S t) (hS t) (hdirection t)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨a, hball, ha⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty
    (ball 0 ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  refine ⟨a, by simpa [dist_zero_right] using hball, fun t ht hcard => ?_⟩
  exact mem_iInter.mp ha (⟨t, ht, hcard⟩ : J)

omit [FiniteDimensional ℝ E] in
private theorem sum_mem_affineSpan {ι : Type*} [Fintype ι] (v : ι → E)
    (b : ι → ℝ) (hb : ∑ i, b i = 1) (t : Finset ι) (ht : ∀ i ∉ t, b i = 0) :
    (∑ i, b i • v i) ∈ affineSpan ℝ (v '' (t : Set ι)) := by
  have h := affineCombination_mem_affineSpan_image (s := Finset.univ) (s' := (t : Set ι))
    hb (fun i _ hi => ht i hi) v
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hb (0 : E),
    Finset.weightedVSubOfPoint_apply] at h
  simpa only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] using h

/-- A continuous map from a compact subset can be uniformly approximated by a
nowhere-zero map defined on the whole space, when the target vector space has
dimension strictly greater than the finite-cover dimension of the source. -/
theorem exists_nonzero_approximation {X : Type*} [MetricSpace X] {n : ℕ}
    (hdim : HasLebesgueCoveringDimensionLE X n) (hrank : n + 1 ≤ Module.finrank ℝ E)
    {K : Set X} (hK : IsCompact K) (f : C(K, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, E), (∀ x, g x ≠ 0) ∧ ∀ x : K, ‖g x - f x‖ < ε := by
  classical
  have hhalf : 0 < ε / 2 := half_pos hε
  have hrelative (p : K) : IsOpen (f ⁻¹' ball (f p) (ε / 2)) :=
    isOpen_ball.preimage f.continuous
  choose U hUo hUeq using fun p => isOpen_induced_iff.mp (hrelative p)
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro x hx
    let p : K := ⟨x, hx⟩
    apply mem_iUnion.mpr
    refine ⟨p, ?_⟩
    change p ∈ Subtype.val ⁻¹' U p
    rw [hUeq p]
    exact mem_ball_self hhalf
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUo hcover
  let C : Set (Set X) := insert Kᶜ (U '' (s : Set K))
  have hCf : C.Finite := ((s.finite_toSet).image U).insert _
  have hCo : ∀ A ∈ C, IsOpen A := by
    intro A hA
    rcases hA with rfl | ⟨p, _, rfl⟩
    · exact hK.isClosed.isOpen_compl
    · exact hUo p
  have hCu : ⋃₀ C = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨p, hp⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨hps, hpx⟩ := mem_iUnion.mp hp
      exact mem_sUnion.mpr ⟨U p, Or.inr ⟨p, hps, rfl⟩, hpx⟩
    · exact mem_sUnion.mpr ⟨Kᶜ, Or.inl rfl, hx⟩
  obtain ⟨V, hVf, hVo, hVu, href, hmult⟩ := hdim C hCf hCo hCu
  have hchoice (i : V) : ∃ a : E, ∀ x : K, x.val ∈ i.val → ‖a - f x‖ ≤ ε / 2 := by
    obtain ⟨A, hA, hi⟩ := href i i.property
    rcases hA with rfl | ⟨p, _, rfl⟩
    · exact ⟨0, fun x hx => (hi hx x.property).elim⟩
    · refine ⟨f p, fun x hx => ?_⟩
      have hm : x ∈ Subtype.val ⁻¹' U p := hi hx
      rw [hUeq p] at hm
      simpa [← dist_eq_norm, dist_comm (f p)] using (mem_ball.mp hm).le
  choose v hv using hchoice
  let : Fintype V := hVf.fintype
  have hVic : (univ : Set X) ⊆ ⋃ i : V, (i : Set X) := by
    rw [← hVu]
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨A, hA⟩, hxA⟩
  obtain ⟨b, hb⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : V => (i : Set X)) (fun i => hVo i i.property) hVic
  have hsum (x : X) : ∑ i : V, b i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using b.sum_eq_one (mem_univ x)
  have hsupp (x : X) (i : V) (hi : b i x ≠ 0) : x ∈ (i : Set X) :=
    hb i (subset_tsupport _ hi)
  let F : C(X, E) := ⟨fun x => ∑ i : V, b i x • v i,
    continuous_finsetSum _ (fun i _ => (b i).continuous.smul continuous_const)⟩
  obtain ⟨a, ha, hav⟩ := exists_small_avoiding v hhalf
  refine ⟨F - ContinuousMap.const X a, ?_, ?_⟩
  · intro x hzero
    let t : Finset V := Finset.univ.filter (fun i => b i x ≠ 0)
    have ht : ∀ i ∉ t, b i x = 0 := by simp [t]
    have htne : t.Nonempty := by
      by_contra h
      have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hz (i : V) : b i x = 0 := ht i (by simp [he])
      have hsumx := hsum x
      simp [hz] at hsumx
    have hcard : (t.card : ℕ∞) ≤ (n + 1 : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      refine (Set.encard_le_encard_of_injOn (f := Subtype.val) ?_
        Subtype.val_injective.injOn).trans (hmult x)
      intro i hi
      exact ⟨i.property, hsupp x i ((Finset.mem_filter.mp hi).2)⟩
    have hsmall : t.card ≤ Module.finrank ℝ E := (by exact_mod_cast hcard : t.card ≤ n + 1).trans hrank
    apply hav t htne hsmall
    have hFa : F x = a := sub_eq_zero.mp hzero
    rw [← hFa]
    exact sum_mem_affineSpan v (fun i => b i x) (hsum x) t ht
  · intro x
    have hclose : ‖F x - f x‖ ≤ ε / 2 := by
      have heq : F x - f x = ∑ i : V, b i x • (v i - f x) := by
        simp only [F, ContinuousMap.coe_mk, smul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_smul, hsum, one_smul]
      rw [heq]
      calc
        _ ≤ ∑ i : V, ‖b i x • (v i - f x)‖ := norm_sum_le _ _
        _ ≤ ∑ i : V, b i x * (ε / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : b i x = 0
          · simp [hi]
          · rw [norm_smul, Real.norm_of_nonneg (b.nonneg i x)]
            exact mul_le_mul_of_nonneg_left (hv i x (hsupp x i hi)) (b.nonneg i x)
        _ = ε / 2 := by rw [← Finset.sum_mul, hsum, one_mul]
    change ‖F x - a - f x‖ < ε
    rw [sub_right_comm]
    have hb := norm_sub_le (F x - f x) a
    linarith

/-- If a target retracts from a punctured normed space of the indicated
dimension, every map on a nonempty compact subset is homotopic to the
restriction of some map defined on the whole source. -/
theorem homotopic_to_restriction {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {n : ℕ} (hdim : HasLebesgueCoveringDimensionLE X n)
    (hrank : n + 1 ≤ Module.finrank ℝ E)
    (j : C(Y, E)) (hj : ∀ y, j y ≠ 0)
    (r : C({a : E // a ≠ 0}, Y)) (hret : ∀ y, r ⟨j y, hj y⟩ = y)
    {K : Set X} (hK : IsCompact K) (hnK : K.Nonempty) (f : C(K, Y)) :
    ∃ G : C(X, Y), f.Homotopic
      (G.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  let h : C(K, E) := j.comp f
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set K).Nonempty from ⟨⟨hnK.choose, hnK.choose_spec⟩, mem_univ _⟩)
    h.continuous.norm.continuousOn
  obtain ⟨g, hg, hnear⟩ := exists_nonzero_approximation hdim hrank hK h
    (norm_pos_iff.mpr (hj (f p)))
  let G : C(X, Y) := r.comp ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩
  let segment (tx : unitInterval × K) : E :=
    h tx.2 + (tx.1 : ℝ) • (g tx.2 - h tx.2)
  have hseg (tx : unitInterval × K) : segment tx ≠ 0 := by
    intro hz
    have hadd : h tx.2 + (tx.1 : ℝ) • (g tx.2 - h tx.2) = 0 := hz
    have heq : (tx.1 : ℝ) • (g tx.2 - h tx.2) = -h tx.2 :=
      eq_neg_of_add_eq_zero_right hadd
    have hn : ‖h tx.2‖ ≤ ‖g tx.2 - h tx.2‖ := by
      calc
        _ = ‖(tx.1 : ℝ) • (g tx.2 - h tx.2)‖ := by rw [heq, norm_neg]
        _ = (tx.1 : ℝ) * ‖g tx.2 - h tx.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg tx.1.property.1]
        _ ≤ _ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right tx.1.property.2 (norm_nonneg _)
    exact (not_lt_of_ge ((hp (mem_univ tx.2)).trans hn)) (hnear tx.2)
  have hcont : Continuous segment :=
    (h.continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((g.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
          (h.continuous.comp continuous_snd)))
  refine ⟨G, ⟨{
    toFun := fun tx => r ⟨segment tx, hseg tx⟩
    continuous_toFun := r.continuous.comp (hcont.subtype_mk _)
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩⟩
  · have heq : segment (0, x) = j (f x) := by simp [segment, h]
    exact (congrArg r (Subtype.ext heq)).trans (hret (f x))
  · apply congrArg r
    apply Subtype.ext
    change segment (1, x) = g x
    simp [segment, add_sub_cancel]

end BingBorsukCoverDimension

end

section

namespace BingBorsukHopfProjection

abbrev Sphere := {s : ℂ × ℝ // Complex.normSq s.1 + s.2 ^ 2 = 1}
abbrev Fibre := ℂ × ℂ

def horizontal (s : Sphere) : ℂ := s.val.1
def height (s : Sphere) : ℝ := s.val.2

private theorem sphere_identity (s : Sphere) :
    star (horizontal s) * horizontal s + (height s : ℂ) ^ 2 = 1 := by
  have h : Complex.normSq (horizontal s) + height s ^ 2 = 1 := s.property
  change (starRingEnd ℂ) (horizontal s) * horizontal s + (height s : ℂ) ^ 2 = 1
  rw [← Complex.normSq_eq_conj_mul_self]
  exact_mod_cast h

noncomputable def projector (s : Sphere) : Fibre →L[ℝ] Fibre :=
  ((1 + (height s : ℂ)) / 2) • ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod 0) +
  (star (horizontal s) / 2) • ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod 0) +
  (horizontal s / 2) • ((0 : Fibre →L[ℝ] ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
  ((1 - (height s : ℂ)) / 2) • ((0 : Fibre →L[ℝ] ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ))

@[simp] theorem projector_apply (s : Sphere) (v : Fibre) :
    projector s v =
      (((1 + (height s : ℂ)) / 2) * v.1 + (star (horizontal s) / 2) * v.2,
       (horizontal s / 2) * v.1 + ((1 - (height s : ℂ)) / 2) * v.2) := by
  simp [projector, smul_eq_mul]

theorem continuous_projector : Continuous projector := by
  have hw : Continuous horizontal := continuous_fst.comp continuous_subtype_val
  have ht : Continuous (fun s : Sphere => (height s : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)
  have hstar : Continuous (fun s : Sphere => star (horizontal s)) := continuous_star.comp hw
  unfold projector
  fun_prop

theorem projector_idempotent (s : Sphere) (v : Fibre) :
    projector s (projector s v) = projector s v := by
  have h := sphere_identity s
  simp only [projector_apply, Prod.mk.injEq]
  constructor
  · linear_combination (v.1 / 4) * h
  · linear_combination (v.2 / 4) * h

def north (s : Sphere) : Fibre := (1 + (height s : ℂ), horizontal s)
def south (s : Sphere) : Fibre := (star (horizontal s), 1 - (height s : ℂ))

theorem continuous_north : Continuous north := by
  have hw : Continuous horizontal := continuous_fst.comp continuous_subtype_val
  have ht : Continuous (fun s : Sphere => (height s : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)
  unfold north
  fun_prop

theorem continuous_south : Continuous south := by
  have hw : Continuous horizontal := continuous_fst.comp continuous_subtype_val
  have ht : Continuous (fun s : Sphere => (height s : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)
  have hstar : Continuous (fun s : Sphere => star (horizontal s)) := continuous_star.comp hw
  unfold south
  fun_prop

theorem north_fixed (s : Sphere) : projector s (north s) = north s := by
  have h := sphere_identity s
  simp only [north, projector_apply, Prod.mk.injEq]
  constructor
  · linear_combination h / 2
  · ring

theorem south_fixed (s : Sphere) : projector s (south s) = south s := by
  have h := sphere_identity s
  simp only [south, projector_apply, Prod.mk.injEq]
  constructor
  · ring
  · linear_combination h / 2

theorem north_ne_zero (s : Sphere) (hs : -1 < height s) : north s ≠ 0 := by
  intro h
  have hfirst := congrArg Prod.fst h
  change (1 + (height s : ℂ) : ℂ) = 0 at hfirst
  have hr : 0 < 1 + height s := by linarith
  exact hr.ne' (by exact_mod_cast hfirst)

theorem south_ne_zero (s : Sphere) (hs : height s < 1) : south s ≠ 0 := by
  intro h
  have hsecond := congrArg Prod.snd h
  change (1 - (height s : ℂ) : ℂ) = 0 at hsecond
  have hr : 0 < 1 - height s := by linarith
  exact hr.ne' (by exact_mod_cast hsecond)

theorem north_transition (s : Sphere) (hs : height s = 0) :
    north s = horizontal s • south s := by
  have h := sphere_identity s
  rw [hs, Complex.ofReal_zero, zero_pow (by decide), add_zero] at h
  apply Prod.ext
  · change 1 + (height s : ℂ) = horizontal s * star (horizontal s)
    rw [hs, Complex.ofReal_zero, add_zero, mul_comm (horizontal s), h]
  · change horizontal s = horizontal s * (1 - (height s : ℂ))
    simp [hs]

theorem north_coordinate (s : Sphere) (v : Fibre)
    (hv : projector s v = v) (hs : -1 < height s) :
    v = (v.1 / (1 + (height s : ℂ))) • north s := by
  have hden : (1 + (height s : ℂ) : ℂ) ≠ 0 := by
    intro h
    have hpos : 0 < 1 + height s := by linarith
    exact hpos.ne' (by exact_mod_cast h)
  have h := congrArg Prod.snd hv
  simp only [projector_apply] at h
  apply Prod.ext
  · change v.1 = v.1 / (1 + (height s : ℂ)) * (1 + (height s : ℂ))
    rw [div_mul_cancel₀ _ hden]
  · change v.2 = v.1 / (1 + (height s : ℂ)) * horizontal s
    field_simp [hden]
    linear_combination -2 * h

theorem south_coordinate (s : Sphere) (v : Fibre)
    (hv : projector s v = v) (hs : height s < 1) :
    v = (v.2 / (1 - (height s : ℂ))) • south s := by
  have hden : (1 - (height s : ℂ) : ℂ) ≠ 0 := by
    intro h
    have hpos : 0 < 1 - height s := by linarith
    exact hpos.ne' (by exact_mod_cast h)
  have h := congrArg Prod.fst hv
  simp only [projector_apply] at h
  apply Prod.ext
  · change v.1 = v.2 / (1 - (height s : ℂ)) * star (horizontal s)
    field_simp [hden]
    linear_combination -2 * h
  · change v.2 = v.2 / (1 - (height s : ℂ)) * (1 - (height s : ℂ))
    rw [div_mul_cancel₀ _ hden]

theorem equator_coordinate (s : Sphere) (v : Fibre)
    (hv : projector s v = v) (hs : height s = 0) :
    v.2 = horizontal s * v.1 := by
  have hn := north_coordinate s v hv (by rw [hs]; norm_num)
  have h := congrArg Prod.snd hn
  change v.2 = v.1 / (1 + (height s : ℂ)) * horizontal s at h
  simpa [hs, mul_comm] using h

end BingBorsukHopfProjection

end

section

open Topology

namespace BingBorsukProjectionSection

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous unit section of a family of projections. -/
def HasUnitSection (P : C(X, E →L[ℝ] E)) : Prop :=
  ∃ s : C(X, E), ∀ x, ‖s x‖ = 1 ∧ P x (s x) = s x

/-- Projection and normalization transport a section across an operator-norm step smaller
than one. This works for arbitrary normed fibres. -/
theorem HasUnitSection.advance {P Q : C(X, E →L[ℝ] E)} (hP : HasUnitSection P)
    (hQ : ∀ x v, Q x (Q x v) = Q x v) (hclose : ∀ x, ‖Q x - P x‖ < 1) :
    HasUnitSection Q := by
  obtain ⟨s, hs⟩ := hP
  let t : C(X, E) := ⟨fun x => Q x (s x), Q.continuous.clm_apply s.continuous⟩
  have ht (x : X) : ‖t x‖ ≠ 0 := by
    intro hz
    have hzero : Q x (s x) = 0 := norm_eq_zero.mp hz
    have hle := (Q x - P x).le_opNorm (s x)
    rw [sub_apply, hzero, (hs x).2, zero_sub, norm_neg, (hs x).1,
      mul_one] at hle
    exact (not_lt_of_ge hle) (hclose x)
  let q : C(X, E) := ⟨fun x => ‖t x‖⁻¹ • t x,
    (t.continuous.norm.inv₀ ht).smul t.continuous⟩
  refine ⟨q, fun x => ⟨?_, ?_⟩⟩
  · change ‖‖t x‖⁻¹ • t x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (ht x)]
  · change Q x (‖t x‖⁻¹ • Q x (s x)) = ‖t x‖⁻¹ • Q x (s x)
    rw [map_smul, hQ]

/-- Iterating projection and normalization along a finite chain preserves existence of a
unit section. -/
theorem HasUnitSection.along_chain (P : ℕ → C(X, E →L[ℝ] E)) (N : ℕ)
    (hP : HasUnitSection (P 0)) (hproj : ∀ j ≤ N, ∀ x v, P j x (P j x v) = P j x v)
    (hclose : ∀ j < N, ∀ x, ‖P (j + 1) x - P j x‖ < 1) : HasUnitSection (P N) := by
  have h (j : ℕ) : j ≤ N → HasUnitSection (P j) := by
    induction j with
    | zero => exact fun _ => hP
    | succ j ih =>
      intro hj
      exact (ih (Nat.le_of_succ_le hj)).advance (hproj (j + 1) hj) (hclose j hj)
  exact h N le_rfl

/-- A continuous homotopy through projections over a compact metric base transports a unit
section between its endpoints. -/
theorem HasUnitSection.along_homotopy {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    {P Q : C(Y, E →L[ℝ] E)} (hP : HasUnitSection P)
    (H : P.Homotopy Q) (hproj : ∀ t y v, H (t, y) (H (t, y) v) = H (t, y) v) :
    HasUnitSection Q := by
  obtain ⟨δ, hδ, huniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < (N : ℝ) := (div_pos zero_lt_one hδ).trans hN
  have hmesh : 1 / (N : ℝ) < δ := by
    apply (div_lt_iff₀ hNpos).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hN
  let t (j : ℕ) : unitInterval := ⟨(min j N : ℕ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg _) hNpos.le,
    (div_le_one hNpos).mpr (Nat.cast_le.mpr (min_le_right _ _))⟩
  have ht0 : t 0 = 0 := by
    apply Subtype.ext
    simp [t]
  have htN : t N = 1 := by
    apply Subtype.ext
    simp [t, hNpos.ne']
  let curve (j : ℕ) : C(Y, E →L[ℝ] E) :=
    ⟨fun y => H (t j, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hcurve0 : curve 0 = P := by
    ext y v
    change H (t 0, y) v = P y v
    rw [ht0, H.apply_zero]
  have hcurveN : curve N = Q := by
    ext y v
    change H (t N, y) v = Q y v
    rw [htN, H.apply_one]
  have hstart : HasUnitSection (curve 0) := by
    rwa [hcurve0]
  rw [← hcurveN]
  apply HasUnitSection.along_chain curve N hstart (fun j _ => hproj (t j))
  intro j hj y
  rw [show ‖curve (j + 1) y - curve j y‖ = dist (H (t (j + 1), y)) (H (t j, y)) from
    (dist_eq_norm _ _).symm]
  apply huniform
  rw [dist_prod_same_right, Subtype.dist_eq, Real.dist_eq]
  change |(min (j + 1) N : ℕ) / (N : ℝ) - (min j N : ℕ) / (N : ℝ)| < δ
  rw [min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le, ← sub_div, Nat.cast_succ]
  have hsub : (j : ℝ) + 1 - j = 1 := by ring
  rwa [hsub, abs_of_nonneg (div_nonneg zero_le_one hNpos.le)]


end BingBorsukProjectionSection

end

section

open BingBorsukHopfProjection BingBorsukProjectionSection

namespace BingBorsukHopfSection

open Metric

variable {X : Type*} [TopologicalSpace X]

noncomputable def family (F : C(X, Sphere)) : C(X, Fibre →L[ℝ] Fibre) :=
  ⟨fun x => projector (F x), continuous_projector.comp F.continuous⟩

private theorem constant_has_section (s : Sphere) :
    HasUnitSection (family (ContinuousMap.const X s)) := by
  have hexists : ∃ v : Fibre, v ≠ 0 ∧ projector s v = v := by
    by_cases hl : -1 < height s
    · exact ⟨north s, north_ne_zero s hl, north_fixed s⟩
    · have hr : height s < 1 := (not_lt.mp hl).trans_lt (by norm_num)
      exact ⟨south s, south_ne_zero s hr, south_fixed s⟩
  obtain ⟨v, hv, hfixed⟩ := hexists
  refine ⟨ContinuousMap.const X (‖v‖⁻¹ • v), fun _ => ⟨?_, ?_⟩⟩
  · change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · change projector s (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v
    rw [map_smul, hfixed]

/-- Pulling the Hopf line back along a null-homotopic map on a compact metric
space yields a continuous unit section. -/
theorem has_section_of_null_homotopy {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    {F : C(Y, Sphere)} {s : Sphere} (H : (ContinuousMap.const Y s).Homotopy F) :
    HasUnitSection (family F) := by
  let K : (family (ContinuousMap.const Y s)).Homotopy (family F) :=
    { toFun := fun tx => projector (H tx)
      continuous_toFun := continuous_projector.comp H.continuous
      map_zero_left := fun x => congrArg projector (H.apply_zero x)
      map_one_left := fun x => congrArg projector (H.apply_one x) }
  exact (constant_has_section s).along_homotopy K (fun t x v =>
    projector_idempotent (H (t, x)) v)

private noncomputable def phase {Z : Type*} [TopologicalSpace Z]
    (f : C(Z, ℂ)) (hne : ∀ z, f z ≠ 0) : C(Z, Circle) := by
  have hn : ∀ z, ‖f z‖ ≠ 0 := fun z => norm_ne_zero_iff.mpr (hne z)
  refine ⟨fun z => ⟨‖f z‖⁻¹ • f z, ?_⟩, ?_⟩
  · apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hn z)]
  · exact ((f.continuous.norm.inv₀ hn).smul f.continuous).subtype_mk _

variable (F : C(X, Sphere)) (v : C(X, Fibre))
  (hfixed : ∀ x, projector (F x) (v x) = v x) (hne : ∀ x, v x ≠ 0)

/-- The first component gives the north chart phase on the complement of the south pole. -/
noncomputable def northPhase : C({x : X // -1 < height (F x)}, Circle) :=
  phase ⟨fun x => (v x).1, continuous_fst.comp (v.continuous.comp continuous_subtype_val)⟩
    (fun x hz => hne x ((north_coordinate (F x) (v x) (hfixed x) x.property).trans
      (by
        change (v x).1 = 0 at hz
        simp [hz])))

/-- The second component gives the south chart phase on the complement of the north pole. -/
noncomputable def southPhase : C({x : X // height (F x) < 1}, Circle) :=
  phase ⟨fun x => (v x).2, continuous_snd.comp (v.continuous.comp continuous_subtype_val)⟩
    (fun x hz => hne x ((south_coordinate (F x) (v x) (hfixed x) x.property).trans
      (by
        change (v x).2 = 0 at hz
        simp [hz])))

/-- The two phases differ on the equator by the circle coordinate of the sphere map. -/
theorem equator_phase (x : X) (hx : height (F x) = 0) :
    (southPhase F v hfixed hne ⟨x, by rw [hx]; norm_num⟩ : ℂ) =
      horizontal (F x) * (northPhase F v hfixed hne ⟨x, by rw [hx]; norm_num⟩ : ℂ) := by
  have hs : Complex.normSq (horizontal (F x)) + height (F x) ^ 2 = 1 := (F x).property
  have hsq : Complex.normSq (horizontal (F x)) = 1 := by simpa [hx] using hs
  have hunit : ‖horizontal (F x)‖ = 1 := by
    rw [Complex.norm_def, hsq, Real.sqrt_one]
  have heq := equator_coordinate (F x) (v x) (hfixed x) hx
  have hnorm : ‖(v x).2‖ = ‖(v x).1‖ := by
    rw [heq, norm_mul, hunit, one_mul]
  change ‖(v x).2‖⁻¹ • (v x).2 =
    horizontal (F x) * (‖(v x).1‖⁻¹ • (v x).1)
  rw [hnorm, heq, mul_smul_comm]

end BingBorsukHopfSection

end

section

open Set Topology Metric
open BingBorsukCoverDimension BingBorsukHopfProjection BingBorsukHopfSection

namespace BingBorsukCoverSphere

private def quadratic (v : ℂ × ℝ) : ℝ := Complex.normSq v.1 + v.2 ^ 2

private theorem continuous_quadratic : Continuous quadratic := by
  unfold quadratic
  exact (Complex.continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2)

private theorem quadratic_pos {v : ℂ × ℝ} (hv : v ≠ 0) : 0 < quadratic v := by
  by_contra! h
  change Complex.normSq v.1 + v.2 ^ 2 ≤ 0 at h
  have hn := Complex.normSq_nonneg v.1
  have h₁ : v.1 = 0 := Complex.normSq_eq_zero.mp (le_antisymm
    (by linarith [sq_nonneg v.2]) hn)
  have h₂ : v.2 = 0 := by
    by_contra hne
    linarith [sq_pos_of_ne_zero hne]
  exact hv (Prod.ext h₁ h₂)

private theorem quadratic_smul (c : ℝ) (v : ℂ × ℝ) :
    quadratic (c • v) = c ^ 2 * quadratic v := by
  change Complex.normSq ((c : ℂ) * v.1) + (c * v.2) ^ 2 =
    c ^ 2 * (Complex.normSq v.1 + v.2 ^ 2)
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

private abbrev Punctured := {v : ℂ × ℝ // v ≠ 0}

private noncomputable def radial : C(Punctured, Sphere) := by
  have hpos (v : Punctured) : 0 < quadratic v := quadratic_pos v.property
  have hn (v : Punctured) : Real.sqrt (quadratic v) ≠ 0 := (Real.sqrt_pos.2 (hpos v)).ne'
  have hc : Continuous (fun v : Punctured => Real.sqrt (quadratic v)) :=
    Real.continuous_sqrt.comp (continuous_quadratic.comp continuous_subtype_val)
  refine ⟨fun v => ⟨(Real.sqrt (quadratic v))⁻¹ • v.val, ?_⟩, ?_⟩
  · change quadratic ((Real.sqrt (quadratic v))⁻¹ • v.val) = 1
    rw [quadratic_smul, inv_pow, Real.sq_sqrt (hpos v).le, inv_mul_cancel₀ (hpos v).ne']
  · exact ((hc.inv₀ hn).smul continuous_subtype_val).subtype_mk _

private theorem sphere_ne_zero (s : Sphere) : s.val ≠ 0 := by
  intro hz
  have h := s.property
  rw [hz] at h
  norm_num at h

private theorem radial_retract (s : Sphere) : radial ⟨s.val, sphere_ne_zero s⟩ = s := by
  apply Subtype.ext
  change (Real.sqrt (quadratic s.val))⁻¹ • s.val = s.val
  have hs : quadratic s.val = 1 := s.property
  rw [hs, Real.sqrt_one, inv_one, one_smul]

private theorem nullhomotopic_on_compact {X Y E : Type*}
    [MetricSpace X] [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hdim : HasLebesgueCoveringDimensionLE X n)
    (hrank : n + 1 ≤ Module.finrank ℝ E)
    (j : C(Y, E)) (hj : ∀ y, j y ≠ 0)
    (r : C({a : E // a ≠ 0}, Y)) (hret : ∀ y, r ⟨j y, hj y⟩ = y)
    {W K : Set X} (hW : (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).Nullhomotopic)
    (hKW : K ⊆ W) (hK : IsCompact K) (hn : K.Nonempty) (f : C(K, Y)) :
    f.Nullhomotopic := by
  obtain ⟨G, hG⟩ := homotopic_to_restriction hdim hrank j hj r hret hK hn f
  obtain ⟨a, ha⟩ := (hW.comp_right G).comp_left (ContinuousMap.inclusion hKW)
  exact ⟨a, hG.trans ha⟩

/-- On every nonempty compact subset of a set whose inclusion is
null-homotopic, every sphere-valued map is null-homotopic when the
ambient space has finite-cover dimension at most two. -/
theorem sphere_nullhomotopic {X : Type*} [MetricSpace X]
    (hdim : HasLebesgueCoveringDimensionLE X 2) {W K : Set X}
    (hW : (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).Nullhomotopic)
    (hKW : K ⊆ W) (hK : IsCompact K) (hn : K.Nonempty) (f : C(K, Sphere)) :
    f.Nullhomotopic := by
  have hrank : 2 + 1 ≤ Module.finrank ℝ (ℂ × ℝ) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  exact nullhomotopic_on_compact hdim hrank ⟨Subtype.val, continuous_subtype_val⟩
    sphere_ne_zero radial radial_retract hW hKW hK hn f

/-- The Hopf projection pulled back to such a compact subset has a unit section. -/
theorem compact_has_hopf_section {X : Type*} [MetricSpace X]
    (hdim : HasLebesgueCoveringDimensionLE X 2) {W K : Set X}
    (hW : (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).Nullhomotopic)
    (hKW : K ⊆ W) (hK : IsCompact K) (hn : K.Nonempty) (f : C(K, Sphere)) :
    BingBorsukProjectionSection.HasUnitSection (family f) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨s, ⟨H⟩⟩ := sphere_nullhomotopic hdim hW hKW hK hn f
  exact has_section_of_null_homotopy (s := s) H.symm

private noncomputable def radialCircle : C({z : ℂ // z ≠ 0}, Circle) := by
  have hn (z : {z : ℂ // z ≠ 0}) : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.mpr z.property
  refine ⟨fun z => ⟨‖z.val‖⁻¹ • z.val, ?_⟩, ?_⟩
  · apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hn z)]
  · exact (((continuous_norm.comp continuous_subtype_val).inv₀ hn).smul
      continuous_subtype_val).subtype_mk _

/-- The corresponding circle-valued assertion in source dimension one. -/
theorem circle_nullhomotopic {X : Type*} [MetricSpace X]
    (hdim : HasLebesgueCoveringDimensionLE X 1) {W K : Set X}
    (hW : (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).Nullhomotopic)
    (hKW : K ⊆ W) (hK : IsCompact K) (hn : K.Nonempty) (f : C(K, Circle)) :
    f.Nullhomotopic := by
  have hrank : 1 + 1 ≤ Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]
  let j : C(Circle, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj (z : Circle) : j z ≠ 0 := by
    intro hz
    have h := Circle.norm_coe z
    change (z : ℂ) = 0 at hz
    simp [hz] at h
  have hret (z : Circle) : radialCircle ⟨j z, hj z⟩ = z := by
    apply Subtype.ext
    change ‖(z : ℂ)‖⁻¹ • (z : ℂ) = z
    rw [Circle.norm_coe, inv_one, one_smul]
  exact nullhomotopic_on_compact hdim hrank j hj radialCircle hret hW hKW hK hn f

/-- In dimension one a subset with null-homotopic inclusion contains no
embedded circle. Compactness follows from the homeomorphism itself. -/
theorem no_circle_in_null_neighborhood {X : Type*} [MetricSpace X]
    (hdim : HasLebesgueCoveringDimensionLE X 1) {W K : Set X}
    (hW : (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).Nullhomotopic)
    (hKW : K ⊆ W) : ¬ Nonempty (K ≃ₜ Circle) := by
  rintro ⟨e⟩
  have : CompactSpace K := e.symm.compactSpace
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hne : K.Nonempty := ⟨(e.symm 1).val, (e.symm 1).property⟩
  obtain ⟨c, hc⟩ := circle_nullhomotopic hdim hW hKW hK hne
    (BingBorsukCircleParity.asContinuousMap e)
  exact BingBorsukCircleParity.not_hasSquareRoot_homeomorph e
    ((BingBorsukCircleParity.hasSquareRoot_iff_of_homotopic hc).mpr
      (BingBorsukCircleParity.HasSquareRoot.const c))

end BingBorsukCoverSphere

end

section

open Set Topology Metric
open BingBorsukHopfProjection BingBorsukHopfSection BingBorsukProjectionSection

namespace BingBorsukClutchingSphere

variable {X : Type*} [MetricSpace X]

/-- Extend the equatorial data by Tietze and use signed distance to put the two closed
sets in opposite hemispheres. The pair can be normalized because its two coordinates
cannot vanish simultaneously. -/
theorem exists_clutching_sphere {D L : Set X} (hD : IsClosed D) (hL : IsClosed L)
    (hI : (D ∩ L).Nonempty) (f : C(↥(D ∩ L), Circle)) :
    ∃ F : C(↥(D ∪ L), Sphere),
      (∀ x : D, 0 ≤ height (F ⟨x.val, Or.inl x.property⟩)) ∧
      (∀ x : L, height (F ⟨x.val, Or.inr x.property⟩) ≤ 0) ∧
      ∀ x : ↥(D ∩ L), height (F ⟨x.val, Or.inl x.property.1⟩) = 0 ∧
        horizontal (F ⟨x.val, Or.inl x.property.1⟩) = (f x : ℂ) := by
  let K : Set X := D ∪ L
  let f' : C(↥(D ∩ L), ℂ) := ⟨fun x => f x, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨g, hg⟩ := f'.exists_restrict_eq (hD.inter hL)
  have hgI (x : ↥(D ∩ L)) : g x = (f x : ℂ) :=
    congrArg (fun F : C(↥(D ∩ L), ℂ) => F x) hg
  let t (x : K) : ℝ := infDist x.val L - infDist x.val D
  have ht : Continuous t := ((continuous_infDist_pt L).comp continuous_subtype_val).sub
    ((continuous_infDist_pt D).comp continuous_subtype_val)
  have htz (x : K) (hx : x.val ∈ D ∩ L) : t x = 0 := by
    rw [show t x = infDist x.val L - infDist x.val D from rfl,
      infDist_zero_of_mem hx.1, infDist_zero_of_mem hx.2, sub_zero]
  let q (x : K) : ℝ := Complex.normSq (g x.val) + t x ^ 2
  have hq (x : K) : 0 < q x := by
    by_cases hx : t x = 0
    · have hEq : infDist x.val L = infDist x.val D := sub_eq_zero.mp hx
      have hxI : x.val ∈ D ∩ L := by
        rcases x.property with hxD | hxL
        · exact ⟨hxD, (hL.mem_iff_infDist_zero (hI.mono inter_subset_right)).mpr
            (hEq.trans (infDist_zero_of_mem hxD))⟩
        · exact ⟨(hD.mem_iff_infDist_zero (hI.mono inter_subset_left)).mpr
            (hEq.symm.trans (infDist_zero_of_mem hxL)), hxL⟩
      change 0 < Complex.normSq (g x.val) + t x ^ 2
      rw [hgI ⟨x.val, hxI⟩, Circle.normSq_coe, hx]
      norm_num
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_ne_zero hx)
  let s (x : K) : ℝ := Real.sqrt (q x)
  have hs (x : K) : 0 < s x := Real.sqrt_pos.mpr (hq x)
  have hs₂ (x : K) : s x ^ 2 = q x := Real.sq_sqrt (hq x).le
  have hcontS : Continuous s := Real.continuous_sqrt.comp
    ((Complex.continuous_normSq.comp (g.continuous.comp continuous_subtype_val)).add (ht.pow 2))
  let F₀ (x : K) : ℂ × ℝ := (g x.val / (s x : ℂ), t x / s x)
  have hF₀ : Continuous F₀ := ((g.continuous.comp continuous_subtype_val).div
    (Complex.continuous_ofReal.comp hcontS) (fun x => Complex.ofReal_ne_zero.mpr (hs x).ne')).prodMk
    (ht.div hcontS (fun x => (hs x).ne'))
  have hunit (x : K) : Complex.normSq (F₀ x).1 + (F₀ x).2 ^ 2 = 1 := by
    change Complex.normSq (g x.val / (s x : ℂ)) + (t x / s x) ^ 2 = 1
    rw [Complex.normSq_div, Complex.normSq_ofReal, ← pow_two, div_pow, ← add_div,
      hs₂, div_self (hq x).ne']
  let F : C(K, Sphere) := ⟨fun x => ⟨F₀ x, hunit x⟩, hF₀.subtype_mk hunit⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    let z : K := ⟨x.val, Or.inl x.property⟩
    change 0 ≤ t z / s z
    apply div_nonneg _ (hs z).le
    change 0 ≤ infDist x.val L - infDist x.val D
    rw [infDist_zero_of_mem x.property, sub_zero]
    exact infDist_nonneg
  · intro x
    let z : K := ⟨x.val, Or.inr x.property⟩
    change t z / s z ≤ 0
    apply div_nonpos_of_nonpos_of_nonneg _ (hs z).le
    change infDist x.val L - infDist x.val D ≤ 0
    rw [infDist_zero_of_mem x.property, zero_sub]
    exact neg_nonpos.mpr infDist_nonneg
  · intro x
    let z : K := ⟨x.val, Or.inl x.property.1⟩
    have hz0 : t z = 0 := htz z x.property
    have hs1 : s z = 1 := by
      change Real.sqrt (Complex.normSq (g x.val) + t z ^ 2) = 1
      rw [hgI x, Circle.normSq_coe, hz0]
      norm_num
    constructor
    · change t z / s z = 0
      rw [hz0, zero_div]
    · change g x.val / (s z : ℂ) = (f x : ℂ)
      rw [hgI x, hs1, Complex.ofReal_one, div_one]

/-- A Hopf section for each sphere map on the union supplies the transition factorization
for every circle-valued map on the intersection. -/
theorem clutching_factorization {D L : Set X} (hD : IsClosed D) (hL : IsClosed L)
    (hI : (D ∩ L).Nonempty)
    (hsection : ∀ F : C(↥(D ∪ L), Sphere), HasUnitSection (family F))
    (f : C(↥(D ∩ L), Circle)) :
    ∃ a : C(D, Circle), ∃ b : C(L, Circle), ∀ x : ↥(D ∩ L),
      b ⟨x.val, x.property.2⟩ = f x * a ⟨x.val, x.property.1⟩ := by
  obtain ⟨F, hFD, hFL, hFI⟩ := exists_clutching_sphere hD hL hI f
  obtain ⟨v, hv⟩ := hsection F
  have hfixed (x : ↥(D ∪ L)) : projector (F x) (v x) = v x := (hv x).2
  have hne (x : ↥(D ∪ L)) : v x ≠ 0 := by
    intro hzero
    have hn := (hv x).1
    rw [hzero, norm_zero] at hn
    exact zero_ne_one hn
  let toNorth : C(D, {x : ↥(D ∪ L) // -1 < height (F x)}) :=
    ⟨fun x => ⟨⟨x.val, Or.inl x.property⟩, (by norm_num : (-1 : ℝ) < 0).trans_le (hFD x)⟩,
      (continuous_inclusion (show D ⊆ D ∪ L from subset_union_left)).subtype_mk _⟩
  let toSouth : C(L, {x : ↥(D ∪ L) // height (F x) < 1}) :=
    ⟨fun x => ⟨⟨x.val, Or.inr x.property⟩, (hFL x).trans_lt (by norm_num)⟩,
      (continuous_inclusion (show L ⊆ D ∪ L from subset_union_right)).subtype_mk _⟩
  refine ⟨(northPhase F v hfixed hne).comp toNorth,
    (southPhase F v hfixed hne).comp toSouth, fun x => Circle.ext ?_⟩
  have h := equator_phase F v hfixed hne ⟨x.val, Or.inl x.property.1⟩ (hFI x).1
  exact h.trans (congrArg (fun w : ℂ =>
    w * (northPhase F v hfixed hne (toNorth ⟨x.val, x.property.1⟩) : ℂ)) (hFI x).2)

/-- Rigidity of the carrier follows from existence of Hopf sections on the union. -/
theorem carrier_rigidity_of_hopf {A D L : Set X} (hA : A.Nonempty)
    (hAD : A ⊆ D) (hAL : A ⊆ L) (hD : IsCompact D) (hL : IsCompact L)
    (hnD : ¬ BingBorsukCircleParity.OddExtends A D) (hnL : ¬ BingBorsukCircleParity.OddExtends A L)
    (hmin : ∀ E, IsCompact E → A ⊆ E → E ⊂ D → BingBorsukCircleParity.OddExtends A E)
    (hsection : ∀ F : C(↥(D ∪ L), Sphere), HasUnitSection (family F)) : D ⊆ L := by
  apply BingBorsukCircleParity.carrier_rigidity hAD hAL hD hL hnD hnL hmin
  intro f
  obtain ⟨a, b, h⟩ := clutching_factorization hD.isClosed hL.isClosed
    (hA.mono (subset_inter hAD hAL)) hsection f
  exact ⟨a, b, fun x => h ⟨x.val, hAD x.property, hAL x.property⟩⟩


end BingBorsukClutchingSphere

end

section

open Set Topology
open BingBorsukCircleParity BingBorsukCompactOrbit BingBorsukControlledHomotopy

namespace BingBorsukCarrierOrbit


private theorem image_minimal {X : Type*} [TopologicalSpace X]
    {P : Set X → Set X → Prop} (g : X ≃ₜ X)
    (himage : ∀ {A D : Set X}, P (g '' A) (g '' D) ↔ P A D)
    {A D : Set X} (hmin : ∀ E, IsCompact E → A ⊆ E → E ⊂ D → P A E) :
    ∀ E, IsCompact E → g '' A ⊆ E → E ⊂ g '' D → P (g '' A) E := by
  intro E hE hAE hED
  have hpreA : A ⊆ g.symm '' E := by
    intro x hx
    exact ⟨g x, hAE (mem_image_of_mem g hx), g.symm_apply_apply x⟩
  have hpreD : g.symm '' E ⊂ D := by
    apply ssubset_of_subset_not_subset
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hED.subset hx
      simpa only [Homeomorph.symm_apply_apply]
    · intro h
      apply hED.not_ge
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, heq⟩ := h hx
      rwa [← heq, g.apply_symm_apply]
  have h := himage.mpr (hmin _ (hE.image g.symm.continuous) hpreA hpreD)
  simpa only [image_image, Homeomorph.apply_symm_apply, image_id'] using h

/-- The local rigidity of minimal carriers forces one to have nonempty
interior in a homogeneous second-countable Baire space. -/
theorem compact_carrier_has_interior {X E : Type*} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] [SecondCountableTopology X] [BaireSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (e : C(X, C)) (r : C → X)
    {U : Set C} (hU : IsOpen U) (hr : ContinuousOn r U)
    (heU : ∀ x, e x ∈ U) (hret : ∀ x, r (e x) = x)
    (htrans : ∀ p x : X, ∃ h : X ≃ₜ X, h p = x)
    (P : Set X → Set X → Prop)
    (himage : ∀ (g : X ≃ₜ X) {A D : Set X}, P (g '' A) (g '' D) ↔ P A D)
    (htransport : ∀ {A B D M : Set X} (g : A ≃ₜ B)
      (hAD : A ⊆ D) (hDM : D ⊆ M) (hBM : B ⊆ M),
      (_root_.BingBorsukCircleCarrier.inclusion (hAD.trans hDM)).Homotopic ((_root_.BingBorsukCircleCarrier.inclusion hBM).comp (asContinuousMap g)) →
      (¬ P A D) → ¬ P B M)
    {A D W : Set X} (hA : IsCompact A) (hnA : A.Nonempty) (hD : IsCompact D)
    (hAproper : A ⊂ D) (hW : IsOpen W) (hDW : D ⊆ W) (hnD : ¬ P A D)
    (hmin : ∀ S, IsCompact S → A ⊆ S → S ⊂ D → P A S)
    (hrigid : ∀ {B M L : Set X}, B.Nonempty → B ⊆ M → B ⊆ L →
      IsCompact M → IsCompact L → M ⊆ W → L ⊆ W →
      ¬ P B M → ¬ P B L →
      (∀ S, IsCompact S → B ⊆ S → S ⊂ M → P B S) → M ⊆ L) :
    (interior D).Nonempty := by
  obtain ⟨hAD, p, hpD, hpA⟩ := ssubset_iff_exists.mp hAproper
  obtain ⟨O₀, B, hO₀, hB, hAO₀, hpB, hdisj⟩ :=
    normal_separation hA.isClosed isClosed_singleton (disjoint_singleton_right.mpr hpA)
  let O := O₀ ∩ W
  have hAO : A ⊆ O := subset_inter hAO₀ (hAD.trans hDW)
  obtain ⟨V, hV, hVinc, htrace⟩ :=
    exists_controlled_trace hC e r hU hr heU hret hA (hO₀.inter hW) hAO
  let pD : D := ⟨p, hpD⟩
  let j := _root_.BingBorsukCircleCarrier.inclusion hAD
  let S₁ : Set C(D, X) := {f | MapsTo f univ W}
  let S₂ : Set C(D, X) := (fun f : C(D, X) => f pD) ⁻¹' B
  let S₃ : Set C(D, X) := (fun f : C(D, X) => f.comp j) ⁻¹' V
  let S := S₁ ∩ (S₂ ∩ S₃)
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have hS : IsOpen S :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hW).inter
      ((hB.preimage (continuous_eval_const pD)).inter (hV.preimage j.continuous_precomp))
  have hsid : restrictHomeomorph D (Homeomorph.refl X) ∈ S :=
    ⟨fun d _ => hDW d.property, hpB (mem_singleton p), hVinc⟩
  refine interior_nonempty_of_orbit_locally_stable hD (htrans p) S hS hsid ?_
  intro g hg
  have hgDW : g '' D ⊆ W := by
    rintro _ ⟨d, hd, rfl⟩
    exact hg.1 (mem_univ (⟨d, hd⟩ : D))
  have hgpB : g p ∈ B := hg.2.1
  obtain ⟨H, h0, h1, hHO⟩ := htrace ((restrictHomeomorph D g).comp j) hg.2.2
  let L := D ∪ range H
  have hL : IsCompact L := hD.union (isCompact_range H.continuous)
  have hLW : L ⊆ W := union_subset hDW (hHO.trans inter_subset_right)
  have hgAL : g '' A ⊆ L := by
    rintro _ ⟨a, ha, rfl⟩
    exact Or.inr ⟨(1, ⟨a, ha⟩), h1 ⟨a, ha⟩⟩
  have hnoL : ¬ P (g '' A) L := by
    apply htransport (g.image A) hAD subset_union_left hgAL _ hnD
    refine ⟨{
      toFun := fun ta => ⟨H ta, Or.inr (mem_range_self ta)⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun a => Subtype.ext (h0 a)
      map_one_left := fun a => Subtype.ext (h1 a) }⟩
  have hsub : g '' D ⊆ L :=
    hrigid (hnA.image g) (image_mono hAD) hgAL (hD.image g.continuous) hL hgDW hLW
      (fun h => hnD ((himage g).mp h)) hnoL (image_minimal g (himage g) hmin)
  rcases hsub (mem_image_of_mem g hpD) with hDmem | htraceMem
  · exact hDmem
  · exact (Set.disjoint_left.mp hdisj (hHO htraceMem).1 hgpB).elim

/-- The circle-map case of the compact-neighborhood theorem in dimension two. -/
theorem compact_neighborhood_of_odd_anchor {X E : Type*} [MetricSpace X]
    [SecondCountableTopology X] [BaireSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : HasLebesgueCoveringDimensionLE X 2)
    {C : Set E} (hC : Convex ℝ C) (e : C(X, C)) (r : C → X)
    {U : Set C} (hU : IsOpen U) (hr : ContinuousOn r U)
    (heU : ∀ x, e x ∈ U) (hret : ∀ x, r (e x) = x)
    (htrans : ∀ p x : X, ∃ h : X ≃ₜ X, h p = x)
    {A W : Set X} (hA : IsCompact A) (hnA : A.Nonempty)
    (hW : IsOpen W) (hAW : A ⊆ W)
    (hnullW : (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).Nullhomotopic)
    (hnullA : (_root_.BingBorsukCircleCarrier.inclusion hAW).Nullhomotopic)
    (f : C(A, Circle)) (hf : ¬ HasSquareRoot f) :
    ∃ D : Set X, IsCompact D ∧ (interior D).Nonempty := by
  obtain ⟨D, hD, hAD, hDW, hnD, hmin⟩ :=
    exists_minimal_carrier_in_open_set hA hnA hAW f hf hnullA
  refine ⟨D, hD, compact_carrier_has_interior hC e r hU hr heU hret htrans
    OddExtends (fun g => oddExtends_image_iff g) (fun g => no_oddExtension_along_trace g)
    hA hnA hD hAD hW hDW hnD hmin ?_⟩
  intro B M L hnB hBM hBL hM hL hMW hLW hnM hnL hm
  refine BingBorsukClutchingSphere.carrier_rigidity_of_hopf hnB hBM hBL hM hL hnM hnL hm ?_
  intro F
  exact BingBorsukCoverSphere.compact_has_hopf_section hdim hnullW
    (union_subset hMW hLW) (hM.union hL) (hnB.mono (hBM.trans subset_union_left)) F

end BingBorsukCarrierOrbit

end

section

open Set Topology TopologicalSpace Metric

namespace BingBorsukCompleteANR

universe u

/-- The topology coincides with the old one along `A` and makes every other point isolated. -/
structure IsolateComplement {Y : Type*} (A : Set Y) where
  val : Y

namespace IsolateComplement

variable {Y : Type*} {A : Set Y}

instance [TopologicalSpace Y] : TopologicalSpace (IsolateComplement A) where
  IsOpen U := ((IsolateComplement.mk ⁻¹' U) ∩ A) ⊆ interior (IsolateComplement.mk ⁻¹' U)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    rw [preimage_inter, interior_inter]
    rintro x ⟨⟨hxU, hxV⟩, hxA⟩
    exact ⟨hU ⟨hxU, hxA⟩, hV ⟨hxV, hxA⟩⟩
  isOpen_sUnion S hS := by
    rintro x ⟨hx, hxA⟩
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact interior_mono (preimage_mono (subset_sUnion_of_mem hU)) (hS U hU ⟨hxU, hxA⟩)

theorem isOpen_iff [TopologicalSpace Y] (U : Set (IsolateComplement A)) :
    IsOpen U ↔ ((IsolateComplement.mk ⁻¹' U) ∩ A) ⊆ interior (IsolateComplement.mk ⁻¹' U) :=
  Iff.rfl

theorem continuous_val [TopologicalSpace Y] : Continuous (val : IsolateComplement A → Y) := by
  rw [continuous_def]
  intro U hU
  apply (isOpen_iff _).mpr
  change U ∩ A ⊆ interior U
  rw [hU.interior_eq]
  exact inter_subset_left

theorem open_union_isolated [TopologicalSpace Y] {U V : Set Y} (hU : IsOpen U)
    (hV : Disjoint V A) : IsOpen ((val : IsolateComplement A → Y) ⁻¹' (U ∪ V)) := by
  apply (isOpen_iff _).mpr
  rintro x ⟨hxU | hxV, hxA⟩
  · have hxU' : x ∈ interior U := by rwa [hU.interior_eq]
    exact interior_mono (subset_union_left (s := U) (t := V)) hxU'
  · exact (disjoint_left.mp hV hxV hxA).elim

private theorem notMem_closure_of_isClosed [TopologicalSpace Y] {G : Set (IsolateComplement A)}
    (hG : IsClosed G) {x : Y} (hxA : x ∈ A) (hxG : IsolateComplement.mk x ∉ G) :
    x ∉ closure (IsolateComplement.mk ⁻¹' G) := by
  have h := (isOpen_iff _).mp hG.isOpen_compl ⟨hxG, hxA⟩
  rwa [preimage_compl, interior_compl] at h

instance [MetricSpace Y] : NormalSpace (IsolateComplement A) where
  normal F G hF hG hFG := by
    rcases F.eq_empty_or_nonempty with rfl | hFn
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, by simp⟩
    rcases G.eq_empty_or_nonempty with rfl | hGn
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, by simp⟩
    let f : Set Y := IsolateComplement.mk ⁻¹' F
    let g : Set Y := IsolateComplement.mk ⁻¹' G
    have hfn : f.Nonempty := by obtain ⟨⟨x⟩, hx⟩ := hFn; exact ⟨x, hx⟩
    have hgn : g.Nonempty := by obtain ⟨⟨x⟩, hx⟩ := hGn; exact ⟨x, hx⟩
    have hfg : Disjoint f g := hFG.preimage IsolateComplement.mk
    let V (a b : Set Y) : Set Y := {y | infDist y a < infDist y b}
    have hV (a b : Set Y) : IsOpen (V a b) :=
      isOpen_lt (continuous_infDist_pt a) (continuous_infDist_pt b)
    let W (a b : Set Y) : Set Y := V a b ∪ (a \ A)
    have hW (a b : Set Y) : IsOpen ((val : IsolateComplement A → Y) ⁻¹' W a b) :=
      open_union_isolated (hV a b) disjoint_sdiff_left
    have hsub (B C : Set (IsolateComplement A)) (hC : IsClosed C) (hBC : Disjoint B C)
        (hCn : (IsolateComplement.mk ⁻¹' C : Set Y).Nonempty) :
        B ⊆ val ⁻¹' W (IsolateComplement.mk ⁻¹' B) (IsolateComplement.mk ⁻¹' C) := by
      rintro ⟨x⟩ hx
      by_cases hxA : x ∈ A
      · left
        change infDist x (IsolateComplement.mk ⁻¹' B) < infDist x (IsolateComplement.mk ⁻¹' C)
        rw [infDist_zero_of_mem (show x ∈ IsolateComplement.mk ⁻¹' B from hx)]
        exact (infDist_pos_iff_notMem_closure hCn).mp
          (notMem_closure_of_isClosed hC hxA (disjoint_left.mp hBC hx))
      · exact Or.inr ⟨hx, hxA⟩
    refine ⟨val ⁻¹' W f g, val ⁻¹' W g f, hW f g, hW g f,
      hsub F G hG hFG hgn, hsub G F hF hFG.symm hfn, ?_⟩
    apply Disjoint.preimage
    apply disjoint_left.mpr
    rintro x (h₁ | ⟨h₁, -⟩) (h₂ | ⟨h₂, -⟩)
    · exact (lt_asymm (show infDist x f < infDist x g from h₁)) h₂
    · change infDist x f < infDist x g at h₁
      rw [infDist_zero_of_mem h₂] at h₁
      exact (not_lt_of_ge infDist_nonneg) h₁
    · change infDist x g < infDist x f at h₂
      rw [infDist_zero_of_mem h₁] at h₂
      exact (not_lt_of_ge infDist_nonneg) h₂
    · exact disjoint_left.mp hfg h₁ h₂

theorem closedEmbedding_into_modified {X : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : IsEmbedding e) :
    IsClosedEmbedding (fun x => (⟨e x⟩ : IsolateComplement (range e))) := by
  let j : X → IsolateComplement (range e) := fun x => ⟨e x⟩
  have hj : Continuous j := by
    rw [continuous_def]
    intro U hU
    have hpre : j ⁻¹' U = e ⁻¹' interior (IsolateComplement.mk ⁻¹' U) := by
      ext x
      exact ⟨fun hx => (isOpen_iff _).mp hU ⟨hx, mem_range_self x⟩,
        fun hx => interior_subset (s := IsolateComplement.mk ⁻¹' U) hx⟩
    rw [hpre]
    exact isOpen_interior.preimage he.continuous
  refine ⟨⟨IsInducing.of_comp hj continuous_val he.isInducing,
      fun x y h => he.injective (congrArg val h)⟩, ?_⟩
  refine ⟨?_⟩
  change IsOpen (range j)ᶜ
  apply (isOpen_iff _).mpr
  rintro x ⟨hx, ⟨a, rfl⟩⟩
  exact (hx (mem_range_self a)).elim

/-- Isolating the complement of a subset produces a normal space when every subset of the
retained part is cut out by an ambient clopen set. -/
theorem normal_of_clopen_traces [TopologicalSpace Y]
    (htrace : ∀ S : Set Y, S ⊆ A → ∃ U : Set Y, IsClopen U ∧ U ∩ A = S) :
    NormalSpace (IsolateComplement A) := by
  constructor
  intro F G hF hG hd
  let f : Set Y := IsolateComplement.mk ⁻¹' F
  let g : Set Y := IsolateComplement.mk ⁻¹' G
  obtain ⟨C, hC, hCA⟩ := htrace (f ∩ A) inter_subset_right
  let U := (C \ closure g) ∪ (f \ A)
  let V := (Cᶜ \ closure f) ∪ (g \ A)
  have hUf : f ⊆ U := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      have hxC : x ∈ C ∩ A := hCA ▸ (show x ∈ f ∩ A from ⟨hx, hxA⟩)
      exact ⟨hxC.1, notMem_closure_of_isClosed hG hxA (disjoint_left.mp hd hx)⟩
    · exact Or.inr ⟨hx, hxA⟩
  have hVg : g ⊆ V := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      refine ⟨?_, notMem_closure_of_isClosed hF hxA (disjoint_left.mp hd.symm hx)⟩
      intro hxC
      have hxf : x ∈ f ∩ A := hCA ▸ (show x ∈ C ∩ A from ⟨hxC, hxA⟩)
      exact disjoint_left.mp hd hxf.1 hx
    · exact Or.inr ⟨hx, hxA⟩
  refine ⟨val ⁻¹' U, val ⁻¹' V,
    open_union_isolated (hC.2.sdiff isClosed_closure) disjoint_sdiff_left,
    open_union_isolated (hC.1.isOpen_compl.sdiff isClosed_closure) disjoint_sdiff_left,
    fun ⟨_⟩ hx => hUf hx, fun ⟨_⟩ hx => hVg hx, ?_⟩
  apply Disjoint.preimage
  apply disjoint_left.mpr
  rintro x (⟨hxC, hxg⟩ | ⟨hxf, -⟩) (⟨hxC', hxf'⟩ | ⟨hxg', -⟩)
  · exact hxC' hxC
  · exact hxg (subset_closure hxg')
  · exact hxf' (subset_closure hxf)
  · exact disjoint_left.mp hd hxf hxg'

end IsolateComplement

open IsolateComplement

/-- The image of any topological embedding of a normal-ambient ANR into a metric space is a
countable intersection of open sets. This is the necessity argument of Hanner's theorem. -/
theorem open_inter_eq_range {X Y : Type u} [TopologicalSpace X]
    [IsAbsoluteNeighborhoodRetract X] [MetricSpace Y] {e : X → Y} (he : IsEmbedding e) :
    ∃ V : ℕ → Set Y, (∀ n, IsOpen (V n)) ∧ (⋂ n, V n) = range e := by
  let j : X → IsolateComplement (range e) := fun x => ⟨e x⟩
  obtain ⟨U, r, hU, hjU, hr, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract _ j (closedEmbedding_into_modified he)
  let d (y : IsolateComplement (range e)) := dist (e (r y)) y.val
  have hd : ContinuousOn d U := continuous_dist.comp_continuousOn
    ((he.continuous.comp_continuousOn hr).prodMk continuous_val.continuousOn)
  let W (n : ℕ) : Set (IsolateComplement (range e)) := U ∩ {y | d y < 1 / (n + 1 : ℝ)}
  have hW (n : ℕ) : IsOpen (W n) := (continuousOn_open_iff hU).mp hd _ isOpen_Iio
  let V (n : ℕ) : Set Y := interior (IsolateComplement.mk ⁻¹' W n)
  refine ⟨V, fun _ => isOpen_interior, ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hlt (n : ℕ) : d ⟨x⟩ < 1 / (n + 1 : ℝ) :=
      (show IsolateComplement.mk x ∈ W n from
        interior_subset (s := IsolateComplement.mk ⁻¹' W n) (mem_iInter.mp hx n)).2
    have hz : d ⟨x⟩ = 0 := by
      by_contra! hne
      have hpos := lt_of_le_of_ne dist_nonneg hne.symm
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact (not_lt_of_ge hn.le) (hlt n)
    exact ⟨r ⟨x⟩, dist_eq_zero.mp hz⟩
  · rintro x ⟨a, rfl⟩
    refine mem_iInter.mpr fun n => (isOpen_iff _).mp (hW n) ⟨?_, mem_range_self a⟩
    change j a ∈ W n
    refine ⟨hjU (mem_range_self a), ?_⟩
    change d (j a) < 1 / (n + 1 : ℝ)
    simp only [d, hret, j, dist_self]
    positivity


section OpenIntersection

variable {Y : Type*} [MetricSpace Y]

private noncomputable def distanceFromComplement (V : Set Y) (x : Y) : ℝ := by
  classical
  exact if Vᶜ.Nonempty then infDist x Vᶜ else 1

private theorem continuous_distanceFromComplement (V : Set Y) :
    Continuous (distanceFromComplement V) := by
  classical
  unfold distanceFromComplement
  split
  · exact continuous_infDist_pt _
  · exact continuous_const

private theorem distanceFromComplement_ne_zero {V : Set Y} (hV : IsOpen V) (x : Y) :
    distanceFromComplement V x ≠ 0 ↔ x ∈ V := by
  classical
  unfold distanceFromComplement
  split_ifs with h
  · change (¬ infDist x Vᶜ = 0) ↔ x ∈ V
    rw [← mem_closure_iff_infDist_zero h, hV.isClosed_compl.closure_eq]
    simp
  · have heq : V = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact h ⟨y, hy⟩
    simp [heq]

/-- Realize an intersection of open sets as a closed reciprocal-distance graph in a product. -/
theorem completelyMetrizable_open_inter [CompleteSpace Y] (V : ℕ → Set Y)
    (hV : ∀ n, IsOpen (V n)) : IsCompletelyMetrizableSpace (⋂ n, V n : Set Y) := by
  let S : Set Y := ⋂ n, V n
  let d := distanceFromComplement ∘ V
  have hd (n : ℕ) (x : Y) : d n x ≠ 0 ↔ x ∈ V n :=
    distanceFromComplement_ne_zero (hV n) x
  have hnonzero (n : ℕ) (x : S) : d n x ≠ 0 := (hd n x).mpr (mem_iInter.mp x.property n)
  let f (x : S) : Y × (ℕ → ℝ) := (x, fun n => (d n x)⁻¹)
  have hf : Continuous f := continuous_subtype_val.prodMk (continuous_pi fun n =>
    ((continuous_distanceFromComplement (V n)).comp continuous_subtype_val).inv₀ (hnonzero n))
  refine IsClosedEmbedding.IsCompletelyMetrizableSpace (f := f) ⟨⟨?_, ?_⟩, ?_⟩
  · exact IsInducing.of_comp hf continuous_fst IsInducing.subtypeVal
  · exact fun x y h => Subtype.ext (congrArg Prod.fst h)
  · have hEq : range f = ⋂ n, {p : Y × (ℕ → ℝ) | d n p.1 * p.2 n = 1} := by
      apply Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        exact mem_iInter.mpr (fun n => mul_inv_cancel₀ (hnonzero n x))
      · intro p hp
        have hmul (n : ℕ) : d n p.1 * p.2 n = 1 := mem_iInter.mp hp n
        have hmem : p.1 ∈ S := mem_iInter.mpr fun n => (hd n p.1).mp (by
          intro hz
          simpa [hz] using hmul n)
        refine ⟨⟨p.1, hmem⟩, Prod.ext rfl (funext fun n => ?_)⟩
        change (d n p.1)⁻¹ = p.2 n
        calc
          _ = (d n p.1)⁻¹ * (d n p.1 * p.2 n) := by rw [hmul, mul_one]
          _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ ((hd n p.1).mpr (mem_iInter.mp hmem n)), one_mul]
    rw [hEq]
    exact isClosed_iInter fun n => isClosed_eq
      (((continuous_distanceFromComplement (V n)).comp continuous_fst).mul
        ((continuous_apply n).comp continuous_snd)) continuous_const

end OpenIntersection

/-- Complete metrizability follows from the normal-ambient ANR hypothesis. -/
theorem completelyMetrizable_of_anr (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] : IsCompletelyMetrizableSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  let e : X → UniformSpace.Completion X := fun x => x
  have he : IsEmbedding e := (UniformSpace.Completion.isUniformEmbedding_coe X).isEmbedding
  obtain ⟨V, hV, hEq⟩ := open_inter_eq_range he
  let : IsCompletelyMetrizableSpace (range e) := hEq ▸ completelyMetrizable_open_inter V hV
  exact he.toHomeomorph.isClosedEmbedding.IsCompletelyMetrizableSpace


end BingBorsukCompleteANR

end

section

open Set Topology MeasureTheory
open scoped Function

namespace BingBorsukBooleanCube

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

/-- Every nonempty open neighborhood in a Boolean cube contains a cylinder specified by
finitely many coordinate values. -/
theorem finite_cylinder_subset {I : Type*} {U : Set (I → Bool)} (hU : IsOpen U)
    {x : I → Bool} (hx : x ∈ U) :
    ∃ F : Finset I, (F : Set I).pi (fun i => {x i}) ⊆ U := by
  have hnhds := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨F, T, hT, hsub⟩ := hnhds
  refine ⟨F, fun y hy => hsub fun i hi => ?_⟩
  have he : y i = x i := hy i hi
  rw [he]
  exact mem_of_mem_nhds (hT i)

/-- Every disjoint family of nonempty open sets in an arbitrary Boolean cube is countable.
Finite cylinders have positive fair-coin product measure. -/
theorem countable_of_disjoint_opens {I J : Type*} (U : J → Set (I → Bool))
    (hU : ∀ j, IsOpen (U j)) (hne : ∀ j, (U j).Nonempty)
    (hdisj : Pairwise (Disjoint on U)) : Countable J := by
  classical
  choose x hx using hne
  choose F hF using fun j => finite_cylinder_subset (hU j) (hx j)
  let C (j : J) : Set (I → Bool) := (F j : Set I).pi (fun i => {x j i})
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let β : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let : IsProbabilityMeasure β := inferInstanceAs (IsProbabilityMeasure
    (ProbabilityTheory.bernoulliMeasure true false p))
  let μ : Measure (I → Bool) := Measure.infinitePi (fun _ : I => β)
  have hCmeas (j : J) : MeasurableSet (C j) := MeasurableSet.pi
    (F j).countable_toSet (fun _ _ => measurableSet_singleton _)
  have hCdisj : Pairwise (Disjoint on C) := fun j k hjk =>
    (hdisj hjk).mono (hF j) (hF k)
  have hβ (b : Bool) : 0 < β {b} := by
    have hreal : 0 < β.real {b} := by
      rw [show β = ProbabilityTheory.bernoulliMeasure true false p from rfl,
        ProbabilityTheory.bernoulliMeasure_real_apply p (measurableSet_singleton _)]
      cases b <;> norm_num [p, unitInterval.symm]
    by_contra! hb
    have hz : β {b} = 0 := le_antisymm hb bot_le
    simp [measureReal_def, hz] at hreal
  have hpos (j : J) : 0 < μ (C j) := by
    dsimp [μ, C]
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hβ (x j i)).ne')
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hCmeas hCdisj
  have heq : {j : J | 0 < μ (C j)} = univ := eq_univ_of_forall hpos
  rw [heq] at hc
  exact countable_univ_iff.mp hc


end BingBorsukBooleanCube

end

section

open Set Topology TopologicalSpace

namespace BingBorsukNormalGlue

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X} {B : Set Y}

/-- Gluing two spaces along homeomorphic subspaces, with one summand represented by its
complement of the gluing locus. -/
def Glue (_h : B ≃ₜ A) := X ⊕ ↥(Bᶜ)

def left (h : B ≃ₜ A) : X → Glue h := Sum.inl

noncomputable def right (h : B ≃ₜ A) (y : Y) : Glue h := by
  classical
  exact if hy : y ∈ B then Sum.inl (h ⟨y, hy⟩).val else Sum.inr ⟨y, hy⟩

@[simp] theorem right_of_mem (h : B ≃ₜ A) {y : Y} (hy : y ∈ B) :
    right h y = left h (h ⟨y, hy⟩) := by
  classical
  simp [right, hy, left]
  rfl

@[simp] theorem right_of_notMem (h : B ≃ₜ A) {y : Y} (hy : y ∉ B) :
    right h y = (Sum.inr ⟨y, hy⟩ : Glue h) := by
  classical
  simp [right, hy]
  rfl

instance (h : B ≃ₜ A) : TopologicalSpace (Glue h) where
  IsOpen U := IsOpen (left h ⁻¹' U) ∧ IsOpen (right h ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, hU.2.inter hV.2⟩
  isOpen_sUnion S hS := by
    constructor <;> rw [preimage_sUnion] <;> apply isOpen_biUnion
    · exact fun U hU => (hS U hU).1
    · exact fun U hU => (hS U hU).2

theorem continuous_left (h : B ≃ₜ A) : Continuous (left h) :=
  continuous_def.mpr fun _ hU => hU.1

theorem continuous_right (h : B ≃ₜ A) : Continuous (right h) :=
  continuous_def.mpr fun _ hU => hU.2

private def combine (h : B ≃ₜ A) (U : Set X) (V : Set Y) : Set (Glue h) :=
  fun x => Sum.elim (· ∈ U) (fun y : ↥(Bᶜ) => y.val ∈ V) x

private theorem left_preimage_combine (h : B ≃ₜ A) (U : Set X) (V : Set Y) :
    left h ⁻¹' combine h U V = U := rfl

private theorem right_preimage_combine (h : B ≃ₜ A) (U : Set X) (V : Set Y)
    (htrace : ∀ b : B, (h b).val ∈ U ↔ b.val ∈ V) :
    right h ⁻¹' combine h U V = V := by
  ext y
  change right h y ∈ combine h U V ↔ y ∈ V
  by_cases hy : y ∈ B
  · rw [right_of_mem h hy]
    exact htrace ⟨y, hy⟩
  · rw [right_of_notMem h hy]
    rfl

private theorem isOpen_combine (h : B ≃ₜ A) {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (htrace : ∀ b : B, (h b).val ∈ U ↔ b.val ∈ V) :
    IsOpen (combine h U V) := by
  refine ⟨hU, ?_⟩
  rwa [right_preimage_combine h U V htrace]

/-- The left summand embeds as a closed subspace when the right gluing locus is closed. -/
theorem left_closedEmbedding (h : B ≃ₜ A) (hB : IsClosed B) :
    IsClosedEmbedding (left h) := by
  refine ⟨⟨⟨?_⟩, Sum.inl_injective⟩, ?_⟩
  · apply TopologicalSpace.ext
    funext U
    apply propext
    rw [isOpen_induced_iff]
    refine ⟨fun hU => ?_, ?_⟩
    · have htraceOpen : IsOpen ((fun b : B => (h b).val) ⁻¹' U) :=
        hU.preimage (continuous_subtype_val.comp h.continuous)
      obtain ⟨V, hV, htrace⟩ := isOpen_induced_iff.mp htraceOpen
      refine ⟨combine h U V, isOpen_combine h hU hV (fun b => ?_), left_preimage_combine h U V⟩
      exact (congrArg (fun S : Set B => b ∈ S) htrace).symm.to_iff
    · rintro ⟨V, hV, rfl⟩
      exact hV.1
  · refine ⟨⟨?_, ?_⟩⟩
    · have heq : left h ⁻¹' (range (left h))ᶜ = ∅ := by
        ext x
        simp
      rw [heq]
      exact isOpen_empty
    · have heq : right h ⁻¹' (range (left h))ᶜ = Bᶜ := by
        ext y
        change right h y ∉ range (left h) ↔ y ∉ B
        by_cases hy : y ∈ B
        · simp [hy]
        · rw [right_of_notMem h hy]
          refine ⟨fun _ => hy, fun _ ⟨x, he⟩ => ?_⟩
          change (Sum.inl x : X ⊕ ↥(Bᶜ)) = Sum.inr ⟨y, hy⟩ at he
          cases he
      rw [heq]
      exact hB.isOpen_compl

private theorem trim_subset {Z : Type*} {C H O : Set Z} (hs : H ⊆ O) :
    H ⊆ O \ (C \ H) := fun _ hx => ⟨hs hx, fun hx' => hx'.2 hx⟩

private theorem trim_trace {Z : Type*} {C H O : Set Z} (hs : H ⊆ O) {z : Z}
    (hz : z ∈ C) : z ∈ O \ (C \ H) ↔ z ∈ H :=
  ⟨fun hz' => not_not.mp fun hn => hz'.2 ⟨hz, hn⟩, fun hz' => trim_subset (C := C) hs hz'⟩

/-- A gluing of normal spaces along closed discrete subspaces remains normal. The assumptions
on subsets of each gluing locus express exactly the closed discreteness used in the proof. -/
theorem normal (h : B ≃ₜ A) [NormalSpace X] [NormalSpace Y]
    (hA : ∀ S : Set X, S ⊆ A → IsClosed S) (hB : ∀ S : Set Y, S ⊆ B → IsClosed S) :
    NormalSpace (Glue h) := by
  constructor
  intro F G hF hG hd
  let fX := left h ⁻¹' F
  let gX := left h ⁻¹' G
  let fY := right h ⁻¹' F
  let gY := right h ⁻¹' G
  obtain ⟨U₀, V₀, hU₀, hV₀, hfX, hgX, hdX⟩ := normal_separation
    (hF.preimage (continuous_left h)) (hG.preimage (continuous_left h)) (hd.preimage (left h))
  obtain ⟨U₁, V₁, hU₁, hV₁, hfY, hgY, hdY⟩ := normal_separation
    (hF.preimage (continuous_right h)) (hG.preimage (continuous_right h)) (hd.preimage (right h))
  let UX := U₀ \ (A \ fX)
  let VX := V₀ \ (A \ gX)
  let UY := U₁ \ (B \ fY)
  let VY := V₁ \ (B \ gY)
  have htraceF (b : B) : (h b).val ∈ UX ↔ b.val ∈ UY := by
    rw [show UX = U₀ \ (A \ fX) from rfl, show UY = U₁ \ (B \ fY) from rfl,
      trim_trace hfX (h b).property, trim_trace hfY b.property]
    change left h (h b) ∈ F ↔ right h b ∈ F
    rw [right_of_mem h b.property]
  have htraceG (b : B) : (h b).val ∈ VX ↔ b.val ∈ VY := by
    rw [show VX = V₀ \ (A \ gX) from rfl, show VY = V₁ \ (B \ gY) from rfl,
      trim_trace hgX (h b).property, trim_trace hgY b.property]
    change left h (h b) ∈ G ↔ right h b ∈ G
    rw [right_of_mem h b.property]
  refine ⟨combine h UX UY, combine h VX VY,
    isOpen_combine h (hU₀.sdiff (hA _ sdiff_subset)) (hU₁.sdiff (hB _ sdiff_subset)) htraceF,
    isOpen_combine h (hV₀.sdiff (hA _ sdiff_subset)) (hV₁.sdiff (hB _ sdiff_subset)) htraceG,
    ?_, ?_, ?_⟩
  · rintro (x | y) hx
    · exact trim_subset hfX (show left h x ∈ F from hx)
    · change y.val ∈ UY
      apply trim_subset hfY
      change right h y.val ∈ F
      rwa [right_of_notMem h y.property]
  · rintro (x | y) hx
    · exact trim_subset hgX (show left h x ∈ G from hx)
    · change y.val ∈ VY
      apply trim_subset hgY
      change right h y.val ∈ G
      rwa [right_of_notMem h y.property]
  · apply disjoint_left.mpr
    rintro (x | y) hx hy
    · exact disjoint_left.mp hdX hx.1 hy.1
    · exact disjoint_left.mp hdY hx.1 hy.1


end BingBorsukNormalGlue

end

section

open Set Topology TopologicalSpace Metric
open scoped Function

namespace BingBorsukSeparableANR

universe u

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

private noncomputable def point {I : Type*} (a : I) : Set I → Bool := by
  classical
  exact fun S => decide (a ∈ S)

private theorem point_mem_iff {I : Type*} (a : I) (S : Set I) :
    point a S = true ↔ a ∈ S := by
  classical
  simp [point]

private theorem point_embedding {I : Type*} [TopologicalSpace I] [DiscreteTopology I] :
    IsEmbedding (point (I := I)) := by
  have heq (a : I) : (point (I := I)) ⁻¹' {f | f {a} = true} = {a} := by
    ext b
    exact point_mem_iff b {a}
  refine ⟨⟨DiscreteTopology.eq_bot.trans ?_⟩, ?_⟩
  · symm
    apply eq_bot_of_singletons_open
    intro a
    have hopen : IsOpen {f : Set I → Bool | f {a} = true} := by
      change IsOpen ((fun f : Set I → Bool => f {a}) ⁻¹' ({true} : Set Bool))
      let coord : Set I := {a}
      exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply coord)
    exact ⟨_, hopen, heq a⟩
  · intro a b h
    have h' := congrArg (fun f : Set I → Bool => f {a}) h
    rw [(point_mem_iff a {a}).mpr rfl] at h'
    exact ((point_mem_iff b {a}).mp h'.symm).symm

private theorem modified_normal (I : Type*) :
    NormalSpace (BingBorsukCompleteANR.IsolateComplement (range (point (I := I)))) := by
  apply BingBorsukCompleteANR.IsolateComplement.normal_of_clopen_traces
  intro S hS
  let coord : Set I := {a | point a ∈ S}
  let C : Set (Set I → Bool) := {f | f coord = true}
  have hopen : IsOpen C := by
    change IsOpen ((fun f : Set I → Bool => f coord) ⁻¹' ({true} : Set Bool))
    exact (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply coord)
  refine ⟨C, ⟨isClosed_singleton.preimage (continuous_apply coord), hopen⟩, ?_⟩
  apply Subset.antisymm
  · rintro f ⟨hf, ⟨a, rfl⟩⟩
    exact (point_mem_iff a coord).mp hf
  · intro f hf
    obtain ⟨a, rfl⟩ := hS hf
    exact ⟨(point_mem_iff a coord).mpr hf, mem_range_self a⟩

private def Separated {X : Type*} [MetricSpace X] (ε : ℝ) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ε ≤ dist x y

private theorem closed_of_separated {X : Type*} [MetricSpace X] {ε : ℝ} {D : Set X}
    (hε : 0 < ε) (hD : Separated ε D) : IsClosed D := by
  apply isClosed_of_closure_subset
  intro x hx
  have hx' := Metric.mem_closure_iff.mp hx
  obtain ⟨y, hyD, hxy⟩ := hx' (ε / 3) (by positivity)
  by_cases hxy' : x = y
  · rwa [hxy']
  have hdist : 0 < dist x y := dist_pos.mpr hxy'
  obtain ⟨z, hzD, hzx⟩ := hx' (min (ε / 3) (dist x y)) (by positivity)
  have hzy : z ≠ y := fun h => (not_lt_of_ge (min_le_right _ _)) (h ▸ hzx)
  have hxy'' : dist y x < ε / 3 := dist_comm x y ▸ hxy
  have hbound := dist_triangle y x z
  have hlow := hD y hyD z hzD hzy.symm
  have hzx' := hzx.trans_le (min_le_left (ε / 3) (dist x y))
  exfalso
  linarith

private theorem discrete_of_separated {X : Type*} [MetricSpace X] {ε : ℝ} {D : Set X}
    (hε : 0 < ε) (hD : Separated ε D) : DiscreteTopology D := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have heq : (Subtype.val : D → X) ⁻¹' ball x.val ε = {x} := by
    ext y
    change dist y.val x.val < ε ↔ y = x
    constructor
    · intro hy
      apply Subtype.ext
      by_contra hne
      exact (not_lt_of_ge (hD y.val y.property x.val x.property hne)) hy
    · rintro rfl
      simpa using hε
  rw [← heq]
  exact isOpen_ball.preimage continuous_subtype_val

/-- Dowker's obstruction makes every uniformly separated subset of a metric normal-ambient
ANR countable. -/
theorem countable_of_separated_anr {X : Type u} [MetricSpace X]
    [IsAbsoluteNeighborhoodRetract X] {ε : ℝ} {D : Set X}
    (hε : 0 < ε) (hD : Separated ε D) : D.Countable := by
  let : DiscreteTopology D := discrete_of_separated hε hD
  let Z := BingBorsukCompleteANR.IsolateComplement (range (point (I := D)))
  let marked (d : D) : Z := ⟨point d⟩
  have hm : IsClosedEmbedding marked :=
    BingBorsukCompleteANR.IsolateComplement.closedEmbedding_into_modified point_embedding
  let B : Set Z := range marked
  let h : B ≃ₜ D := hm.isEmbedding.toHomeomorph.symm
  let : NormalSpace Z := modified_normal D
  let : DiscreteTopology B := h.isEmbedding.discreteTopology
  have hBclosed : ∀ S : Set Z, S ⊆ B → IsClosed S := by
    intro S hS
    have hEq : Subtype.val '' ((Subtype.val : B → Z) ⁻¹' S) = S := by
      ext z
      refine ⟨?_, fun hz => ⟨⟨z, hS hz⟩, hz, rfl⟩⟩
      rintro ⟨z', hz', rfl⟩
      exact hz'
    rw [← hEq]
    exact hm.isClosed_range.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  have hDclosed (S : Set X) (hS : S ⊆ D) : IsClosed S :=
    closed_of_separated hε (fun x hx y hy => hD x (hS hx) y (hS hy))
  let T := BingBorsukNormalGlue.Glue h
  let : NormalSpace T := BingBorsukNormalGlue.normal h hDclosed hBclosed
  let L := BingBorsukNormalGlue.left h
  let R := BingBorsukNormalGlue.right h
  have hleft : IsClosedEmbedding L := BingBorsukNormalGlue.left_closedEmbedding h hm.isClosed_range
  have hright : Continuous R := BingBorsukNormalGlue.continuous_right h
  have hmarked (d : D) : R (marked d) = L d := by
    change BingBorsukNormalGlue.right h (marked d) = BingBorsukNormalGlue.left h d
    rw [BingBorsukNormalGlue.right_of_mem h (mem_range_self d)]
    exact congrArg (fun a : D => L a.val) (hm.isEmbedding.toHomeomorph.symm_apply_apply d)
  obtain ⟨U, r, hU, hLU, hr, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract T L hleft
  let N (d : D) : Set Z := R ⁻¹' (U ∩ r ⁻¹' ball d.val (ε / 3))
  have hN (d : D) : IsOpen (N d) :=
    ((continuousOn_open_iff hU).mp hr _ isOpen_ball).preimage hright
  have hdN (d : D) : marked d ∈ N d := by
    change R (marked d) ∈ U ∩ r ⁻¹' ball d.val (ε / 3)
    rw [hmarked]
    refine ⟨hLU (mem_range_self d.val), ?_⟩
    change r (L d) ∈ ball d.val (ε / 3)
    rw [hret]
    exact mem_ball_self (by positivity)
  have hdN' (d e : D) (hne : d ≠ e) : Disjoint (N d) (N e) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h₁ : dist (r (R z)) d.val < ε / 3 := hz.2
    have h₂ : dist (r (R z)) e.val < ε / 3 := hz'.2
    have htri := dist_triangle d.val (r (R z)) e.val
    have hlow := hD d.val d.property e.val e.property (fun hval => hne (Subtype.ext hval))
    rw [dist_comm d.val (r (R z))] at htri
    linarith
  let W (d : D) := interior (BingBorsukCompleteANR.IsolateComplement.mk ⁻¹' N d)
  have hdW (d : D) : point d ∈ W d :=
    (BingBorsukCompleteANR.IsolateComplement.isOpen_iff _).mp (hN d)
      ⟨hdN d, mem_range_self d⟩
  have hpair : Pairwise (Disjoint on W) := fun d e hne =>
    ((hdN' d e hne).preimage _).mono interior_subset interior_subset
  exact Set.countable_coe_iff.mp (BingBorsukBooleanCube.countable_of_disjoint_opens W
    (fun _ => isOpen_interior) (fun d => ⟨point d, hdW d⟩) hpair)


private theorem exists_separated_net {X : Type*} [MetricSpace X] (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set X, Separated ε D ∧ ∀ x : X, ∃ y ∈ D, dist x y < ε := by
  let P : Set (Set X) := {D | Separated ε D}
  have hupper : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ U ∈ P, ∀ E ∈ c, E ⊆ U := by
    intro c hc hchain
    refine ⟨⋃ E ∈ c, E, ?_, fun E hE x hx => mem_iUnion₂.mpr ⟨E, hE, hx⟩⟩
    intro x hx y hy hxy
    obtain ⟨A, hAc, hAx⟩ := mem_iUnion₂.mp hx
    obtain ⟨B, hBc, hBy⟩ := mem_iUnion₂.mp hy
    rcases hchain.total hAc hBc with hAB | hBA
    · exact hc hBc x (hAB hAx) y hBy hxy
    · exact hc hAc x hAx y (hBA hBy) hxy
  obtain ⟨D, hD⟩ := zorn_subset P hupper
  refine ⟨D, hD.prop, fun x => ?_⟩
  by_contra! hn
  have hxD : x ∉ D := by
    intro hx
    have := hn x hx
    rw [dist_self] at this
    exact (not_le_of_gt hε) this
  have hmem : insert x D ∈ P := by
    intro y hy z hz hyz
    rcases mem_insert_iff.mp hy with rfl | hyD
    · rcases mem_insert_iff.mp hz with rfl | hzD
      · exact (hyz rfl).elim
      · exact hn z hzD
    · rcases mem_insert_iff.mp hz with rfl | hzD
      · rw [dist_comm]
        exact hn y hyD
      · exact hD.prop y hyD z hzD hyz
  exact hxD (hD.le_of_ge hmem (subset_insert x D) (mem_insert x D))

/-- The registered normal-ambient ANR assumption forces a metrizable space to be separable. -/
theorem separable_of_anr (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] : SeparableSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose D hD hnet using fun n => @exists_separated_net X _ (ε n) (hε n)
  refine ⟨⟨⋃ n, D n, countable_iUnion (fun n => countable_of_separated_anr (hε n) (hD n)), ?_⟩⟩
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨y, hy, hxy⟩ := hnet n x
  refine ⟨y, ?_, mem_iUnion.mpr ⟨n, hy⟩⟩
  rw [mem_ball, dist_comm]
  exact hxy.trans hn

/-- Metrizable ANRs for normal ambient spaces are Polish. -/
theorem polish_of_anr (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] : PolishSpace X := by
  let : IsCompletelyMetrizableSpace X := BingBorsukCompleteANR.completelyMetrizable_of_anr X
  let : SeparableSpace X := separable_of_anr X
  infer_instance


end BingBorsukSeparableANR

end

section

open Set Topology
open BingBorsukCircleParity

namespace BingBorsukSignMaps


theorem square_eq_one_iff (z : Circle) : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hz
    have hval := congrArg (fun w : Circle => (w : ℂ)) hz
    have hc : (z : ℂ) ^ 2 = (1 : ℂ) ^ 2 := by
      simpa only [Circle.coe_pow, Circle.coe_one, one_pow] using hval
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h | h
    · exact Or.inl (Circle.ext h)
    · exact Or.inr (Circle.ext h)
  · rintro (rfl | rfl)
    · exact one_pow 2
    · apply Circle.ext
      simp

/-- A continuous square root of the constant one is constant on a
preconnected space, by uniqueness of lifts of the circle covering. -/
theorem eq_of_isSign {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : C(X, Circle)) (hf : ∀ x, f x ^ 2 = 1) (a b : X) : f a = f b := by
  have he := isCoveringMap_square.eq_of_comp_eq f.continuous
    (continuous_const (y := f b))
    (funext fun x => (hf x).trans (hf b).symm) b rfl
  exact congrFun he a

/-- A sign map on a closed set extends as a sign map to an open neighborhood. -/
theorem exists_sign_neighborhood_extension {X : Type*} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] {A : Set X} (hA : IsClosed A)
    (f : C(A, Circle)) (hf : ∀ x, f x ^ 2 = 1) :
    ∃ (U : Set X), IsOpen U ∧ ∃ hAU : A ⊆ U, ∃ F : C(U, Circle),
      (∀ x, F x ^ 2 = 1) ∧ ∀ x : A, F ⟨x.val, hAU x.property⟩ = f x := by
  classical
  let fiber (z : Circle) : Set X := Subtype.val '' (f ⁻¹' {z})
  have hclosed (z : Circle) : IsClosed (fiber z) :=
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage f.continuous)
  have hdisj : Disjoint (fiber 1) (fiber (-1)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hyx : y = x := Subtype.ext heq
    subst y
    exact Circle.neg_ne_self 1 ((mem_singleton_iff.mp hy).symm.trans (mem_singleton_iff.mp hx))
  obtain ⟨P, N, hP, hN, hpos, hneg, hPN⟩ := normal_separation (hclosed 1) (hclosed (-1)) hdisj
  let U := P ∪ N
  have hAU : A ⊆ U := by
    intro x hx
    rcases (square_eq_one_iff (f ⟨x, hx⟩)).mp (hf ⟨x, hx⟩) with h | h
    · exact Or.inl (hpos ⟨⟨x, hx⟩, h, rfl⟩)
    · exact Or.inr (hneg ⟨⟨x, hx⟩, h, rfl⟩)
  let S : Set U := Subtype.val ⁻¹' P
  have hSc : Sᶜ = Subtype.val ⁻¹' N := by
    ext x
    change x.val ∉ P ↔ x.val ∈ N
    exact ⟨fun h => x.property.resolve_left h, fun h h' => Set.disjoint_left.mp hPN h' h⟩
  have hSO : IsOpen S := hP.preimage continuous_subtype_val
  have hSC : IsClosed S := isOpen_compl_iff.mp (hSc ▸ hN.preimage continuous_subtype_val)
  have hfront : frontier S = ∅ := by rw [frontier, hSO.interior_eq, hSC.closure_eq, Set.sdiff_self]
  let F : C(U, Circle) :=
    ⟨S.piecewise (fun _ => 1) (fun _ => -1),
      Continuous.piecewise (fun x hx => (notMem_empty x (hfront ▸ hx)).elim)
        continuous_const continuous_const⟩
  refine ⟨U, hP.union hN, hAU, F, ?_, ?_⟩
  · intro x
    apply (square_eq_one_iff (F x)).mpr
    by_cases hx : x ∈ S
    · left
      change S.piecewise (fun _ => (1 : Circle)) (fun _ => -1) x = 1
      exact Set.piecewise_eq_of_mem S _ _ hx
    · right
      change S.piecewise (fun _ => (1 : Circle)) (fun _ => -1) x = -1
      exact Set.piecewise_eq_of_notMem S _ _ hx
  · intro x
    change S.piecewise (fun _ => (1 : Circle)) (fun _ => -1) ⟨x.val, hAU x.property⟩ = f x
    rcases (square_eq_one_iff (f x)).mp (hf x) with h | h
    · rw [h]
      have hp : x.val ∈ fiber 1 := ⟨x, h, rfl⟩
      exact Set.piecewise_eq_of_mem S _ _ (hpos hp)
    · rw [h]
      have hn : x.val ∈ fiber (-1) := ⟨x, h, rfl⟩
      exact Set.piecewise_eq_of_notMem S _ _
        (fun hp => Set.disjoint_left.mp hPN hp (hneg hn))

variable {X : Type*} [TopologicalSpace X]

/-- A sign map on the containing set has a nonconstant restriction to the anchor. -/
def SignExtends (A D : Set X) : Prop :=
  ∃ (hAD : A ⊆ D) (f : C(D, Circle)), (∀ x, f x ^ 2 = 1) ∧
    ∃ x y : A, f ⟨x.val, hAD x.property⟩ ≠ f ⟨y.val, hAD y.property⟩

theorem pair_signExtends [T2Space X] {x y : X} (hxy : x ≠ y) :
    SignExtends ({x, y} : Set X) ({x, y} : Set X) := by
  classical
  let A : Set X := {x, y}
  let a : A := ⟨x, by simp [A]⟩
  let b : A := ⟨y, by simp [A]⟩
  have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  let S : Set A := {a}
  have hcomp : Sᶜ = {b} := by
    ext z
    have hz : z.val = x ∨ z.val = y := by
      simpa only [A, mem_insert_iff, mem_singleton_iff] using z.property
    rcases hz with hz | hz
    · have hza : z = a := Subtype.ext hz
      simp [hza, S, hab]
    · have hzb : z = b := Subtype.ext hz
      simp [hzb, S, Ne.symm hab]
  have hSO : IsOpen S := isClosed_compl_iff.mp (hcomp ▸ isClosed_singleton)
  have hSC : IsClosed S := isClosed_singleton
  have hfront : frontier S = ∅ := by rw [frontier, hSO.interior_eq, hSC.closure_eq, Set.sdiff_self]
  let F : C(A, Circle) :=
    ⟨S.piecewise (fun _ => 1) (fun _ => -1),
      Continuous.piecewise (fun z hz => (notMem_empty z (hfront ▸ hz)).elim)
        continuous_const continuous_const⟩
  have hF₁ (z : A) (hz : z ∈ S) : F z = 1 :=
    Set.piecewise_eq_of_mem S (fun _ => (1 : Circle)) (fun _ => -1) hz
  have hF₂ (z : A) (hz : z ∉ S) : F z = -1 :=
    Set.piecewise_eq_of_notMem S (fun _ => (1 : Circle)) (fun _ => -1) hz
  refine ⟨Subset.rfl, F, fun z => (square_eq_one_iff (F z)).mpr ?_, a, b, ?_⟩
  · by_cases hz : z ∈ S
    · exact Or.inl (hF₁ z hz)
    · exact Or.inr (hF₂ z hz)
  · change F a ≠ F b
    rw [hF₁ a (mem_singleton a), hF₂ b (Ne.symm hab)]
    exact (Circle.neg_ne_self 1).symm

theorem SignExtends.of_image {Y : Type*} [TopologicalSpace Y]
    (g : X ≃ₜ Y) {A D : Set X} (h : SignExtends (g '' A) (g '' D)) :
    SignExtends A D := by
  obtain ⟨hi, f, hf, x, y, hxy⟩ := h
  have hAD : A ⊆ D := by
    intro z hz
    obtain ⟨w, hw, heq⟩ := hi (mem_image_of_mem g hz)
    rwa [← g.injective heq]
  let j := asContinuousMap (g.image D)
  refine ⟨hAD, f.comp j, fun z => hf (j z), (g.image A).symm x, (g.image A).symm y, ?_⟩
  have he (z : g '' A) : (f.comp j) ⟨((g.image A).symm z).val, hAD ((g.image A).symm z).property⟩ =
      f ⟨z.val, hi z.property⟩ := by
    apply congrArg f
    apply Subtype.ext
    exact congrArg (fun v : g '' A => v.val) ((g.image A).apply_symm_apply z)
  rwa [he, he]

theorem signExtends_image_iff {Y : Type*} [TopologicalSpace Y]
    (g : X ≃ₜ Y) {A D : Set X} : SignExtends (g '' A) (g '' D) ↔ SignExtends A D := by
  refine ⟨SignExtends.of_image g, fun h => ?_⟩
  apply SignExtends.of_image g.symm
  simpa only [image_image, Homeomorph.symm_apply_apply, image_id']

theorem minimal_sign_carrier [T2Space X] [NormalSpace X] {A K : Set X}
    (hK : IsCompact K) (hAK : A ⊆ K) (hnK : ¬ SignExtends A K) :
    ∃ D, IsCompact D ∧ A ⊆ D ∧ D ⊆ K ∧ ¬ SignExtends A D ∧
      ∀ E, IsCompact E → A ⊆ E → E ⊂ D → SignExtends A E := by
  let S : Set (Set X) := {D | IsCompact D ∧ A ⊆ D ∧ D ⊆ K ∧ ¬ SignExtends A D}
  have hKS : K ∈ S := ⟨hK, hAK, Subset.rfl, hnK⟩
  have hlower : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ I ∈ S, ∀ E ∈ c, I ⊆ E := by
    intro c hcS hc hcn
    obtain ⟨B, hB⟩ := hcn
    have : Nonempty c := ⟨⟨B, hB⟩⟩
    let I : Set X := ⋂ E : c, (E : Set X)
    have hclosed (E : c) : IsClosed (E : Set X) := (hcS E.property).1.isClosed
    have hIclosed : IsClosed I := isClosed_iInter hclosed
    have hIK : I ⊆ K := (iInter_subset (fun E : c => (E : Set X)) ⟨B, hB⟩).trans
      (hcS hB).2.2.1
    have hAI : A ⊆ I := subset_iInter (fun E => (hcS E.property).2.1)
    refine ⟨I, ⟨hK.of_isClosed_subset hIclosed hIK, hAI, hIK, ?_⟩,
      fun E hE => iInter_subset (fun F : c => (F : Set X)) ⟨E, hE⟩⟩
    rintro ⟨hAI', f, hf, x, y, hxy⟩
    obtain ⟨U, hU, hIU, F, hF, hrestore⟩ := exists_sign_neighborhood_extension hIclosed f hf
    have hdirected : Directed (· ⊇ ·) (fun E : c => (E : Set X)) := by
      intro E E'
      rcases hc.total E.property E'.property with hEE' | hE'E
      · exact ⟨E, Subset.rfl, hEE'⟩
      · exact ⟨E', hE'E, Subset.rfl⟩
    have hKU : IsCompact (K \ U) := hK.diff hU
    have hempty : ((K \ U) ∩ ⋂ E : c, (E : Set X)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨-, hzU⟩, hzI⟩
      exact hzU (hIU hzI)
    obtain ⟨E, hE⟩ := hKU.elim_directed_family_closed _ hclosed hempty hdirected
    have hEU : (E : Set X) ⊆ U := by
      intro z hzE
      by_contra! hzU
      have hz : z ∈ (K \ U) ∩ (E : Set X) := ⟨⟨(hcS E.property).2.2.1 hzE, hzU⟩, hzE⟩
      simp only [hE, notMem_empty] at hz
    apply (hcS E.property).2.2.2
    refine ⟨(hcS E.property).2.1, F.comp (_root_.BingBorsukCircleCarrier.inclusion hEU), fun z => hF _, x, y, ?_⟩
    change F ⟨x.val, _⟩ ≠ F ⟨y.val, _⟩
    rwa [hrestore ⟨x.val, hAI' x.property⟩, hrestore ⟨y.val, hAI' y.property⟩]
  obtain ⟨D, -, hD⟩ := zorn_superset_nonempty S hlower K hKS
  have hd := hD.prop
  refine ⟨D, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, ?_⟩
  intro E hE hAE hED
  by_contra! hnot
  have hm : E ∈ S := ⟨hE, hAE, hED.subset.trans hd.2.2.1, hnot⟩
  exact hED.not_ge (hD.le_of_le hm hED.subset)

/-- A null-homotopy of an anchor carrying a nonconstant sign map supplies
an initial obstruction. Minimality gives a compact proper superset. -/
theorem exists_minimal_sign_carrier_in [T2Space X] [NormalSpace X]
    {A W : Set X} (hA : IsCompact A) (hAW : A ⊆ W)
    (hAA : SignExtends A A) (hnull : (_root_.BingBorsukCircleCarrier.inclusion hAW).Nullhomotopic) :
    ∃ D, IsCompact D ∧ A ⊂ D ∧ D ⊆ W ∧ ¬ SignExtends A D ∧
      ∀ E, IsCompact E → A ⊆ E → E ⊂ D → SignExtends A E := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  obtain ⟨k, ⟨H⟩⟩ := hnull
  let H' (tz : unitInterval × A) : X := (H tz).val
  have hcont : Continuous H' := continuous_subtype_val.comp H.continuous
  let K := range H'
  have hK : IsCompact K := isCompact_range hcont
  have hAK : A ⊆ K := fun z hz => ⟨(0, ⟨z, hz⟩), congrArg Subtype.val (H.apply_zero ⟨z, hz⟩)⟩
  have hKW : K ⊆ W := by
    rintro _ ⟨tz, rfl⟩
    exact (H tz).property
  have hnK : ¬ SignExtends A K := by
    rintro ⟨hAK', f, hf, x, y, hxy⟩
    let i : C(unitInterval × A, K) :=
      ⟨fun tz => ⟨H' tz, mem_range_self tz⟩, hcont.subtype_mk _⟩
    have constAlong (z : A) : f (i (0, z)) = f (i (1, z)) := by
      let p : C(unitInterval, Circle) :=
        ⟨fun t => f (i (t, z)), f.continuous.comp (i.continuous.comp
          (continuous_id.prodMk continuous_const))⟩
      exact eq_of_isSign p (fun t => hf (i (t, z))) 0 1
    have hi₀ (z : A) : i (0, z) = ⟨z.val, hAK' z.property⟩ :=
      Subtype.ext (congrArg (fun w : W => w.val) (H.apply_zero z))
    have hi₁ (z z' : A) : i (1, z) = i (1, z') := by
      apply Subtype.ext
      change (H (1, z)).val = (H (1, z')).val
      rw [H.apply_one, H.apply_one]
      rfl
    exact hxy ((congrArg f (hi₀ x).symm).trans ((constAlong x).trans
      ((congrArg f (hi₁ x y)).trans ((constAlong y).symm.trans (congrArg f (hi₀ y))))))
  obtain ⟨D, hD, hAD, hDK, hnD, hmin⟩ := minimal_sign_carrier hK hAK hnK
  have hproper : A ⊂ D := ssubset_of_subset_not_subset hAD (fun hDA => by
    have he : D = A := Subset.antisymm hDA hAD
    exact hnD (he.symm ▸ hAA))
  exact ⟨D, hD, hproper, hDK.trans hKW, hnD, hmin⟩

/-- A compatible pair of sign maps on two carriers cannot have a nonconstant
ratio on the common anchor. -/
theorem sign_carrier_rigidity [T2Space X] {A D L : Set X}
    (hAD : A ⊆ D) (hAL : A ⊆ L) (hD : IsCompact D) (hL : IsCompact L)
    (hnD : ¬ SignExtends A D) (hnL : ¬ SignExtends A L)
    (hmin : ∀ E, IsCompact E → A ⊆ E → E ⊂ D → SignExtends A E)
    (hfactor : ∀ f : C(↥(D ∩ L), Circle), (∀ x, f x ^ 2 = 1) →
      ∃ a : C(D, Circle), ∃ b : C(L, Circle),
        (∀ x, a x ^ 2 = 1) ∧ (∀ x, b x ^ 2 = 1) ∧
        ∀ x : A, b ⟨x.val, hAL x.property⟩ =
          f ⟨x.val, hAD x.property, hAL x.property⟩ * a ⟨x.val, hAD x.property⟩) :
    D ⊆ L := by
  by_contra! hcontra
  have hp : D ∩ L ⊂ D := ssubset_of_subset_not_subset inter_subset_left
    (fun h => hcontra (h.trans inter_subset_right))
  obtain ⟨hAi, f, hf, x, y, hnxy⟩ :=
    hmin _ (hD.inter_right hL.isClosed) (subset_inter hAD hAL) hp
  obtain ⟨a, b, ha, hb, hfactor⟩ := hfactor f hf
  have hae : a ⟨x.val, hAD x.property⟩ = a ⟨y.val, hAD y.property⟩ := by
    by_contra h
    exact hnD ⟨hAD, a, ha, x, y, h⟩
  have hbe : b ⟨x.val, hAL x.property⟩ = b ⟨y.val, hAL y.property⟩ := by
    by_contra h
    exact hnL ⟨hAL, b, hb, x, y, h⟩
  apply hnxy
  apply mul_right_cancel (b := a ⟨x.val, hAD x.property⟩)
  rw [← hfactor x, hae, ← hfactor y, hbe]

/-- Signs are constant along each path of a homotopy of the anchor. -/
theorem no_signExtension_along_trace {A B D M : Set X} (e : A ≃ₜ B)
    (hAD : A ⊆ D) (hDM : D ⊆ M) (hBM : B ⊆ M)
    (H : (_root_.BingBorsukCircleCarrier.inclusion (hAD.trans hDM)).Homotopic ((_root_.BingBorsukCircleCarrier.inclusion hBM).comp (asContinuousMap e)))
    (hD : ¬ SignExtends A D) : ¬ SignExtends B M := by
  rintro ⟨hBM', f, hf, x, y, hxy⟩
  obtain ⟨H⟩ := H
  have heq (z : A) :
      f (_root_.BingBorsukCircleCarrier.inclusion (hAD.trans hDM) z) = f (_root_.BingBorsukCircleCarrier.inclusion hBM (e z)) := by
    let p : C(unitInterval, Circle) :=
      ⟨fun t => f (H (t, z)),
        f.continuous.comp (H.continuous.comp (continuous_id.prodMk continuous_const))⟩
    have hs := eq_of_isSign p (fun t => hf (H (t, z))) 0 1
    change f (H (0, z)) = f (H (1, z)) at hs
    rw [H.apply_zero, H.apply_one] at hs
    exact hs
  apply hD
  refine ⟨hAD, f.comp (_root_.BingBorsukCircleCarrier.inclusion hDM), fun z => hf _, e.symm x, e.symm y, ?_⟩
  intro he
  apply hxy
  have hx := heq (e.symm x)
  have hy := heq (e.symm y)
  rw [e.apply_symm_apply] at hx hy
  exact hx.symm.trans (he.trans hy)

end BingBorsukSignMaps

end

section

open Topology Metric

namespace BingBorsukSemicircleRoots

private noncomputable def a (z : Circle) : ℝ := Real.sqrt ((1 + (z : ℂ).re) / 2)
private noncomputable def b (z : Circle) : ℝ := Real.sqrt ((1 - (z : ℂ).re) / 2)

private theorem re_bounds (z : Circle) : -(1 : ℝ) ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
  apply abs_le.mp
  simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)

private theorem a_sq (z : Circle) : a z ^ 2 = (1 + (z : ℂ).re) / 2 :=
  Real.sq_sqrt (by linarith [(re_bounds z).1])

private theorem b_sq (z : Circle) : b z ^ 2 = (1 - (z : ℂ).re) / 2 :=
  Real.sq_sqrt (by linarith [(re_bounds z).2])

private noncomputable def raw (z : Circle) : ℂ := ⟨a z, b z⟩

private theorem continuous_raw : Continuous raw := by
  have hre : Continuous (fun z : Circle => (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have ha : Continuous a := Real.continuous_sqrt.comp
    ((continuous_const.add hre).div_const 2)
  have hb : Continuous b := Real.continuous_sqrt.comp
    ((continuous_const.sub hre).div_const 2)
  have he : raw = fun z => (a z : ℂ) + (b z : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [raw]
  rw [he]
  exact (Complex.continuous_ofReal.comp ha).add
    ((Complex.continuous_ofReal.comp hb).mul continuous_const)

/-- Continuous on the entire circle, and a square root on the upper closed semicircle. -/
noncomputable def upperRoot : C(Circle, Circle) := by
  have hunit (z : Circle) : raw z ∈ Submonoid.unitSphere ℂ := by
    apply mem_sphere_zero_iff_norm.mpr
    have hsq : Complex.normSq (raw z) = 1 := by
      rw [Complex.normSq_apply]
      change a z * a z + b z * b z = 1
      rw [← pow_two, ← pow_two, a_sq, b_sq]
      ring
    rw [Complex.norm_def, hsq, Real.sqrt_one]
  exact ⟨fun z => ⟨raw z, hunit z⟩, continuous_raw.subtype_mk hunit⟩

/-- Continuous on the entire circle, and a square root on the lower closed semicircle. -/
noncomputable def lowerRoot : C(Circle, Circle) := upperRoot⁻¹

theorem upperRoot_sq (z : Circle) (hz : 0 ≤ (z : ℂ).im) : upperRoot z ^ 2 = z := by
  have hunit : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    simpa only [pow_two] using h
  apply Circle.ext
  rw [Circle.coe_pow, pow_two]
  apply Complex.ext
  · change a z * a z - b z * b z = (z : ℂ).re
    rw [← pow_two, ← pow_two, a_sq, b_sq]
    ring
  · change a z * b z + b z * a z = (z : ℂ).im
    have ha : 0 ≤ a z := Real.sqrt_nonneg _
    have hb : 0 ≤ b z := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ (by positivity) hz).mp
    calc
      _ = 4 * a z ^ 2 * b z ^ 2 := by ring
      _ = _ := by rw [a_sq, b_sq]; nlinarith

private theorem upperRoot_inv (z : Circle) : upperRoot z⁻¹ = upperRoot z := by
  apply Circle.ext
  have he : (z⁻¹ : Circle).val.re = (z : ℂ).re := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_re]
  change Complex.mk (a z⁻¹) (b z⁻¹) = Complex.mk (a z) (b z)
  simp only [a, b, ← he]

theorem lowerRoot_sq (z : Circle) (hz : (z : ℂ).im ≤ 0) : lowerRoot z ^ 2 = z := by
  have hnonneg : 0 ≤ ((z⁻¹ : Circle) : ℂ).im := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_im]
    exact neg_nonneg.mpr hz
  change ((upperRoot z)⁻¹) ^ 2 = z
  rw [inv_pow, ← upperRoot_inv z, upperRoot_sq z⁻¹ hnonneg, inv_inv]

/-- On the real axis the two chosen roots differ by multiplication by the circle value. -/
theorem upperRoot_eq_mul_lower_at_equator (z : Circle) (hz : (z : ℂ).im = 0) :
    upperRoot z = z * lowerRoot z := by
  change upperRoot z = z * (upperRoot z)⁻¹
  calc
    upperRoot z = upperRoot z ^ 2 * (upperRoot z)⁻¹ := by simp [pow_two, mul_assoc]
    _ = z * (upperRoot z)⁻¹ := congrArg (fun x => x * (upperRoot z)⁻¹) (upperRoot_sq z hz.ge)


end BingBorsukSemicircleRoots

end

section

open Set Topology Metric
open BingBorsukCircleParity BingBorsukSignMaps BingBorsukSemicircleRoots

namespace BingBorsukClutchingCircle

variable {X : Type*} [MetricSpace X]

private theorem sign_re_sq (z : Circle) (hz : z ^ 2 = 1) : (z : ℂ).re ^ 2 = 1 := by
  rcases (square_eq_one_iff z).mp hz with rfl | rfl <;> norm_num

private theorem sign_im (z : Circle) (hz : z ^ 2 = 1) : (z : ℂ).im = 0 := by
  rcases (square_eq_one_iff z).mp hz with rfl | rfl <;> norm_num

/-- A sign map on the intersection extends to a circle map which sends the two closed
sets to the upper and lower closed semicircles, respectively. -/
theorem exists_clutching_circle {D L : Set X} (hD : IsClosed D) (hL : IsClosed L)
    (hI : (D ∩ L).Nonempty) (f : C(↥(D ∩ L), Circle)) (hf : ∀ x, f x ^ 2 = 1) :
    ∃ F : C(↥(D ∪ L), Circle),
      (∀ x : D, 0 ≤ (F ⟨x.val, Or.inl x.property⟩ : ℂ).im) ∧
      (∀ x : L, (F ⟨x.val, Or.inr x.property⟩ : ℂ).im ≤ 0) ∧
      ∀ x : ↥(D ∩ L), F ⟨x.val, Or.inl x.property.1⟩ = f x := by
  let K : Set X := D ∪ L
  let f' : C(↥(D ∩ L), ℝ) :=
    ⟨fun x => (f x : ℂ).re, Complex.continuous_re.comp (continuous_subtype_val.comp f.continuous)⟩
  obtain ⟨g, hg⟩ := f'.exists_restrict_eq (hD.inter hL)
  have hgI (x : ↥(D ∩ L)) : g x = (f x : ℂ).re :=
    congrArg (fun F : C(↥(D ∩ L), ℝ) => F x) hg
  let t (x : K) : ℝ := infDist x.val L - infDist x.val D
  have ht : Continuous t := ((continuous_infDist_pt L).comp continuous_subtype_val).sub
    ((continuous_infDist_pt D).comp continuous_subtype_val)
  have htz (x : K) (hx : x.val ∈ D ∩ L) : t x = 0 := by
    rw [show t x = infDist x.val L - infDist x.val D from rfl,
      infDist_zero_of_mem hx.1, infDist_zero_of_mem hx.2, sub_zero]
  let q (x : K) : ℝ := (g x.val) ^ 2 + t x ^ 2
  have hq (x : K) : 0 < q x := by
    by_cases hx : t x = 0
    · have hEq : infDist x.val L = infDist x.val D := sub_eq_zero.mp hx
      have hxI : x.val ∈ D ∩ L := by
        rcases x.property with hxD | hxL
        · exact ⟨hxD, (hL.mem_iff_infDist_zero (hI.mono inter_subset_right)).mpr
            (hEq.trans (infDist_zero_of_mem hxD))⟩
        · exact ⟨(hD.mem_iff_infDist_zero (hI.mono inter_subset_left)).mpr
            (hEq.symm.trans (infDist_zero_of_mem hxL)), hxL⟩
      let y : ↥(D ∩ L) := ⟨x.val, hxI⟩
      change 0 < (g y.val) ^ 2 + t x ^ 2
      rw [hgI y, sign_re_sq _ (hf y), hx]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx)
  let s (x : K) : ℝ := Real.sqrt (q x)
  have hs (x : K) : 0 < s x := Real.sqrt_pos.mpr (hq x)
  have hs₂ (x : K) : s x ^ 2 = q x := Real.sq_sqrt (hq x).le
  have hS : Continuous s := Real.continuous_sqrt.comp
    (((g.continuous.comp continuous_subtype_val).pow 2).add (ht.pow 2))
  let F₀ (x : K) : ℂ := ⟨g x.val / s x, t x / s x⟩
  have hF₀ : Continuous F₀ := by
    have hfirst := (g.continuous.comp (continuous_subtype_val (p := fun x => x ∈ K))).div hS
      (fun x => (hs x).ne')
    have hsecond := ht.div hS (fun x => (hs x).ne')
    have hform : F₀ = fun x : K => (g x.val / s x : ℝ) + (t x / s x : ℝ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [F₀]
    rw [hform]
    exact (Complex.continuous_ofReal.comp hfirst).add
      ((Complex.continuous_ofReal.comp hsecond).mul continuous_const)
  have hunit (x : K) : F₀ x ∈ Submonoid.unitSphere ℂ := by
    apply mem_sphere_zero_iff_norm.mpr
    have hsq : Complex.normSq (F₀ x) = 1 := by
      rw [Complex.normSq_apply]
      change g x.val / s x * (g x.val / s x) + t x / s x * (t x / s x) = 1
      rw [← pow_two, ← pow_two, div_pow, div_pow, ← add_div, hs₂, div_self (hq x).ne']
    rw [Complex.norm_def, hsq, Real.sqrt_one]
  let F : C(K, Circle) := ⟨fun x => ⟨F₀ x, hunit x⟩, hF₀.subtype_mk hunit⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    let z : K := ⟨x.val, Or.inl x.property⟩
    change 0 ≤ t z / s z
    apply div_nonneg _ (hs z).le
    change 0 ≤ infDist x.val L - infDist x.val D
    rw [infDist_zero_of_mem x.property, sub_zero]
    exact infDist_nonneg
  · intro x
    let z : K := ⟨x.val, Or.inr x.property⟩
    change t z / s z ≤ 0
    apply div_nonpos_of_nonpos_of_nonneg _ (hs z).le
    change infDist x.val L - infDist x.val D ≤ 0
    rw [infDist_zero_of_mem x.property, zero_sub]
    exact neg_nonpos.mpr infDist_nonneg
  · intro x
    let z : K := ⟨x.val, Or.inl x.property.1⟩
    have hz0 : t z = 0 := htz z x.property
    have hs1 : s z = 1 := by
      change Real.sqrt ((g x.val) ^ 2 + t z ^ 2) = 1
      rw [hgI x, sign_re_sq _ (hf x), hz0]
      norm_num
    apply Circle.ext
    apply Complex.ext
    · change g x.val / s z = (f x : ℂ).re
      rw [hgI x, hs1, div_one]
    · change t z / s z = (f x : ℂ).im
      rw [hz0, zero_div, sign_im _ (hf x)]


/-- If the circle maps on the union have roots, every sign map on the intersection factors
as the transition between sign maps on the two closed sets. -/
theorem sign_clutching_factorization {D L : Set X} (hD : IsClosed D) (hL : IsClosed L)
    (hI : (D ∩ L).Nonempty) (hroot : ∀ F : C(↥(D ∪ L), Circle), HasSquareRoot F)
    (f : C(↥(D ∩ L), Circle)) (hf : ∀ x, f x ^ 2 = 1) :
    ∃ a : C(D, Circle), ∃ b : C(L, Circle),
      (∀ x, a x ^ 2 = 1) ∧ (∀ x, b x ^ 2 = 1) ∧ ∀ x : ↥(D ∩ L),
        b ⟨x.val, x.property.2⟩ = f x * a ⟨x.val, x.property.1⟩ := by
  obtain ⟨F, hFD, hFL, hFI⟩ := exists_clutching_circle hD hL hI f hf
  obtain ⟨Q, hQ⟩ := hroot F
  let fromD : C(D, ↥(D ∪ L)) := _root_.BingBorsukCircleCarrier.inclusion subset_union_left
  let fromL : C(L, ↥(D ∪ L)) := _root_.BingBorsukCircleCarrier.inclusion subset_union_right
  let a := (Q.comp fromD) / ((upperRoot.comp F).comp fromD)
  let b := (Q.comp fromL) / ((lowerRoot.comp F).comp fromL)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro x
    change (Q (fromD x) / upperRoot (F (fromD x))) ^ 2 = 1
    rw [div_pow, hQ, upperRoot_sq (F (fromD x)) (hFD x), div_self']
  · intro x
    change (Q (fromL x) / lowerRoot (F (fromL x))) ^ 2 = 1
    rw [div_pow, hQ, lowerRoot_sq (F (fromL x)) (hFL x), div_self']
  · intro x
    let z : ↥(D ∪ L) := ⟨x.val, Or.inl x.property.1⟩
    have hFz : F z = f x := hFI x
    have him : (F z : ℂ).im = 0 := by rw [hFz, sign_im _ (hf x)]
    change Q z / lowerRoot (F z) = f x * (Q z / upperRoot (F z))
    rw [upperRoot_eq_mul_lower_at_equator _ him]
    nth_rw 2 [hFz]
    rw [← mul_div_assoc, mul_div_mul_left_eq_div]

/-- Existence of square roots on a compact union gives rigidity of a minimal sign carrier. -/
theorem sign_carrier_rigidity_of_roots {A D L : Set X} (hA : A.Nonempty)
    (hAD : A ⊆ D) (hAL : A ⊆ L) (hD : IsCompact D) (hL : IsCompact L)
    (hnD : ¬ SignExtends A D) (hnL : ¬ SignExtends A L)
    (hmin : ∀ E, IsCompact E → A ⊆ E → E ⊂ D → SignExtends A E)
    (hroot : ∀ f : C(↥(D ∪ L), Circle), HasSquareRoot f) : D ⊆ L := by
  apply sign_carrier_rigidity hAD hAL hD hL hnD hnL hmin
  intro f hf
  obtain ⟨a, b, ha, hb, h⟩ := sign_clutching_factorization hD.isClosed hL.isClosed
    (hA.mono (subset_inter hAD hAL)) hroot f hf
  exact ⟨a, b, ha, hb, fun x => h ⟨x.val, hAD x.property, hAL x.property⟩⟩


end BingBorsukClutchingCircle

end

section

open Set Topology
open BingBorsukCircleParity BingBorsukSignMaps

namespace BingBorsukSignOrbit

/-- The sign-map case of the compact-neighborhood theorem. This case
uses only local square roots on compact subsets of the containing set. -/
theorem compact_neighborhood_of_sign_anchor {X E : Type*} [MetricSpace X]
    [SecondCountableTopology X] [BaireSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (e : C(X, C)) (r : C → X)
    {U : Set C} (hU : IsOpen U) (hr : ContinuousOn r U)
    (heU : ∀ x, e x ∈ U) (hret : ∀ x, r (e x) = x)
    (htrans : ∀ p x : X, ∃ h : X ≃ₜ X, h p = x)
    {A W : Set X} (hA : IsCompact A) (hnA : A.Nonempty)
    (hW : IsOpen W) (hAW : A ⊆ W)
    (hnullA : (BingBorsukCircleCarrier.inclusion hAW).Nullhomotopic)
    (hAA : SignExtends A A)
    (hroots : ∀ {K : Set X}, IsCompact K → K.Nonempty → K ⊆ W →
      ∀ f : C(K, Circle), HasSquareRoot f) :
    ∃ D : Set X, IsCompact D ∧ (interior D).Nonempty := by
  obtain ⟨D, hD, hAD, hDW, hnD, hmin⟩ := exists_minimal_sign_carrier_in hA hAW hAA hnullA
  refine ⟨D, hD, BingBorsukCarrierOrbit.compact_carrier_has_interior
    hC e r hU hr heU hret htrans SignExtends
    (fun g => signExtends_image_iff g) (fun g => no_signExtension_along_trace g)
    hA hnA hD hAD hW hDW hnD hmin ?_⟩
  intro B M L hnB hBM hBL hM hL hMW hLW hnM hnL hm
  refine BingBorsukClutchingCircle.sign_carrier_rigidity_of_roots
    hnB hBM hBL hM hL hnM hnL hm ?_
  exact hroots (hM.union hL) (hnB.mono (hBM.trans subset_union_left)) (union_subset hMW hLW)

end BingBorsukSignOrbit

end

section

/-
# Compact neighborhoods in dimensions one and two

Classical local contractibility supplies the nested open sets for the sign and odd carriers.
-/

open Set Filter Topology TopologicalSpace ContinuousMap
open BingBorsukCircleParity
open scoped ENNReal

namespace BingBorsukFinalAssembly


private theorem exists_open_null_inclusion {X : Type*} [TopologicalSpace X]
    (hLC : LocallyContractibleSpace X) (x : X) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ (V : Set X) (hVW : V ⊆ W), IsOpen V ∧ x ∈ V ∧ (_root_.BingBorsukCircleCarrier.inclusion hVW).Nullhomotopic := by
  obtain ⟨V, hVW, hV, hnull⟩ := hLC x W hW
  refine ⟨interior V, interior_subset.trans hVW, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hV, ?_⟩
  change ((ContinuousMap.inclusion hVW).comp (_root_.BingBorsukCircleCarrier.inclusion interior_subset)).Nullhomotopic
  exact hnull.comp_left (_root_.BingBorsukCircleCarrier.inclusion interior_subset)

private theorem exists_ne_mem_open {X : Type*} [TopologicalSpace X] [T1Space X]
    [PreconnectedSpace X] [Nontrivial X] {V : Set X} (hV : IsOpen V)
    {x : X} (hxV : x ∈ V) : ∃ y ∈ V, x ≠ y := by
  by_contra! h
  have hEq : V = {x} := by
    ext y
    exact ⟨fun hy => mem_singleton_iff.mpr (h y hy).symm,
      fun hy => (mem_singleton_iff.mp hy).symm ▸ hxV⟩
  have hOpen : IsOpen ({x} : Set X) := hEq ▸ hV
  have hAll : ({x} : Set X) = univ :=
    (show IsClopen ({x} : Set X) from ⟨isClosed_singleton, hOpen⟩).eq_univ
      ⟨x, mem_singleton x⟩
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy (mem_singleton_iff.mp (hAll.symm ▸ mem_univ y))

private theorem run_sign_branch {X E : Type} [MetricSpace X]
    [SecondCountableTopology X] [BaireSpace X] [PreconnectedSpace X] [Nontrivial X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hLC : LocallyContractibleSpace X)
    {C : Set E} (hC : Convex ℝ C) (e : C(X, C)) (r : C → X)
    {U : Set C} (hU : IsOpen U) (hr : ContinuousOn r U)
    (heU : ∀ x, e x ∈ U) (hret : ∀ x, r (e x) = x)
    (htrans : ∀ p x : X, ∃ h : X ≃ₜ X, h p = x)
    {W : Set X} (hW : IsOpen W) {x : X} (hxW : x ∈ W)
    (hroots : ∀ {K : Set X}, IsCompact K → K.Nonempty → K ⊆ W →
      ∀ f : C(K, Circle), HasSquareRoot f) :
    ∃ D : Set X, IsCompact D ∧ (interior D).Nonempty := by
  obtain ⟨V, hVW, hV, hxV, hnullV⟩ := exists_open_null_inclusion hLC x (hW.mem_nhds hxW)
  obtain ⟨y, hyV, hxy⟩ := exists_ne_mem_open hV hxV
  have hAV : ({x, y} : Set X) ⊆ V := by simp [insert_subset_iff, hxV, hyV]
  have hnullA : (_root_.BingBorsukCircleCarrier.inclusion (hAV.trans hVW)).Nullhomotopic := by
    change ((_root_.BingBorsukCircleCarrier.inclusion hVW).comp (_root_.BingBorsukCircleCarrier.inclusion hAV)).Nullhomotopic
    exact hnullV.comp_left (_root_.BingBorsukCircleCarrier.inclusion hAV)
  exact BingBorsukSignOrbit.compact_neighborhood_of_sign_anchor hC e r hU hr heU hret htrans
    (isCompact_singleton.insert x) ⟨x, mem_insert x _⟩ hW (hAV.trans hVW)
    hnullA (BingBorsukSignMaps.pair_signExtends hxy) hroots

/-- The exact registered compact-neighborhood conclusion for both dimensions. -/
theorem final : _root_.OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1.H1 := by
  intro n hn X _ _ _ _ _ hdim
  classical
  let x : X := Classical.choice inferInstance
  by_cases hs : Subsingleton X
  · let _ := hs
    have hU : (univ : Set X) = {x} := by
      ext y
      simp [Subsingleton.elim y x]
    exact ⟨univ, hU.symm ▸ isCompact_singleton, ⟨x, by simp⟩⟩
  let _ : Nontrivial X := not_subsingleton_iff_nontrivial.mp hs
  let _ : PolishSpace X := BingBorsukSeparableANR.polish_of_anr X
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hLC := OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1.locallyContractible_of_metrizable_anr X
  obtain ⟨C, hC, e, he⟩ :=
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.exists_closedEmbedding_convex_lp x
  obtain ⟨U, r, hU, hrange, hcont, hret⟩ :=
    IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract C e he
  let j : C(X, C) := ⟨e, he.continuous⟩
  have heU (a : X) : j a ∈ U := hrange ⟨a, rfl⟩
  have htrans (p a : X) : ∃ h : X ≃ₜ X, h p = a := HomogeneousSpace.is_transitive p a
  obtain ⟨W, hWX, hW, hxW, hnullWX⟩ :=
    exists_open_null_inclusion hLC x (univ_mem : (univ : Set X) ∈ 𝓝 x)
  have hnullW : (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).Nullhomotopic := by
    change ((⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X)).comp
      (_root_.BingBorsukCircleCarrier.inclusion hWX)).Nullhomotopic
    exact hnullWX.comp_right ⟨Subtype.val, continuous_subtype_val⟩
  rcases hn with rfl | rfl
  · refine run_sign_branch hLC hC j r hU hcont heU hret htrans hW hxW ?_
    intro K hK hnK hKW f
    obtain ⟨c, hc⟩ := BingBorsukCoverSphere.circle_nullhomotopic hdim.1 hnullW hKW hK hnK f
    exact (hasSquareRoot_iff_of_homotopic hc).mpr (HasSquareRoot.const c)
  · obtain ⟨V, hVW, hV, hxV, hnullV⟩ := exists_open_null_inclusion hLC x (hW.mem_nhds hxW)
    by_cases hroots : ∀ {K : Set X}, IsCompact K → K.Nonempty → K ⊆ V →
        ∀ f : C(K, Circle), HasSquareRoot f
    · exact run_sign_branch hLC hC j r hU hcont heU hret htrans hV hxV hroots
    · push Not at hroots
      obtain ⟨A, hA, hnA, hAV, f, hf⟩ := hroots
      have hnullA : (_root_.BingBorsukCircleCarrier.inclusion (hAV.trans hVW)).Nullhomotopic := by
        change ((_root_.BingBorsukCircleCarrier.inclusion hVW).comp (_root_.BingBorsukCircleCarrier.inclusion hAV)).Nullhomotopic
        exact hnullV.comp_left (_root_.BingBorsukCircleCarrier.inclusion hAV)
      exact BingBorsukCarrierOrbit.compact_neighborhood_of_odd_anchor hdim.1 hC j r hU
        hcont heU hret htrans hA hnA hW (hAV.trans hVW) hnullW hnullA f hf

end BingBorsukFinalAssembly

end

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1.H1 :=
  BingBorsukFinalAssembly.final
