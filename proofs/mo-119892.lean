import OMAStatements.S_mo_119892

/-!
# No partition of a closed disc into three pairwise congruent pieces

The partition is an exact partition of the entire closed disc: there is no
measurability, connectedness, or boundary convention on the pieces. The sets
to which the invariant circle measure is applied below are only closed discs
or their measurable differences, never the pieces themselves.

Problem: https://mathoverflow.net/questions/119892
Prior work: Gergely Kiss and Gábor Somlai report obtaining the negative
answer in 2012 in the introduction of arXiv:1401.7781v1, p. 1.
The argument below is self-contained and does not claim priority.

First rule out three distinct preimages of the centre and put two copies
into rotational normal form on ℂ. The covering bounds the three angular
gaps. Ruling out the small and order-three angles leaves local tests at
two secondary circles. After reflection only the tie and mixed cases
remain, treated separately according to orientation.
-/

/-! ## Rotational normal form: data -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

def U (t : ℝ) : ℂ := Complex.exp (t * I)
def rev (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

structure Raw where
  A : ℂ → Prop
  c : ℝ
  θ : ℝ
  φ : ℝ
  flip : Bool
  hc : 0 < c
  hc1 : c ≤ 1
  ht : 0 < θ
  htp : θ ≤ Real.pi
  hp : -Real.pi < φ
  hpp : φ ≤ Real.pi
  inside : ∀ {z : ℂ}, A z → ‖z‖ ≤ 1
  lens : ∀ {z : ℂ}, A z → ‖z - c‖ ≤ 1
  noR : ∀ {z : ℂ}, A z → ¬ A (U θ * z)
  noH : ∀ {z : ℂ}, A z → ¬ A (U φ * (rev flip z - c))
  noRH : ∀ {x y : ℂ}, A x → A y → U θ * x ≠ U φ * (rev flip y - c)
  cover : ∀ {z : ℂ}, ‖z‖ ≤ 1 →
    A z ∨ A (U (-θ) * z) ∨ A (c + rev flip (U (-φ) * z))

namespace Raw
abbrev R (d : Raw) (z : ℂ) := U d.θ * z
abbrev r (d : Raw) (z : ℂ) := U (-d.θ) * z
abbrev H (d : Raw) (z : ℂ) := U d.φ * (rev d.flip z - d.c)
abbrev h (d : Raw) (z : ℂ) := (d.c : ℂ) + rev d.flip (U (-d.φ) * z)
abbrev w (d : Raw) := Real.arccos (d.c / 2)
abbrev B (d : Raw) := Real.pi + d.φ - d.θ
abbrev C (d : Raw) := Real.pi - d.φ
end Raw

structure Good (d : Raw) : Prop where
  c1 : d.c < 1
  tp : d.θ < Real.pi
  p0 : 0 < d.φ
  pt : d.φ < d.θ
  t2 : d.θ ≤ 2 * d.w
  b2 : d.B ≤ 2 * d.w
  c2 : d.C ≤ 2 * d.w
  w0 : 0 < d.w
  wp : d.w < Real.pi / 2
  ne3 : d.θ ≠ 2 * Real.pi / 3

end M119
end
end

/-! ## At least two images have the same preimage of the centre -/

section
open MeasureTheory
open scoped ENNReal Pointwise
noncomputable section
namespace M119

private abbrev S := Metric.sphere (0 : ℂ) 1
private abbrev surface : Measure S := (volume : Measure ℂ).toSphere

private def sphereIso (f : ℂ ≃ₗᵢ[ℝ] ℂ) : S ≃ᵐ S where
  toFun x := ⟨f x, by rw [Metric.mem_sphere, ← f.map_zero, f.dist_map]; exact x.property⟩
  invFun x := ⟨f.symm x, by
    rw [Metric.mem_sphere, ← f.symm.map_zero, f.symm.dist_map]; exact x.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  measurable_toFun := (f.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun := (f.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

private def cone (A : Set S) : Set ℂ := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)

private theorem cone_preimage (f : ℂ ≃ₗᵢ[ℝ] ℂ) (A : Set S) :
    cone (sphereIso f ⁻¹' A) = f ⁻¹' cone A := by
  ext v
  constructor
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphereIso f s, hs, rfl⟩, (map_smul f r (s : ℂ)).symm⟩
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, hv⟩
    refine ⟨r, hr, _, ⟨(sphereIso f).symm s, ?_, rfl⟩, ?_⟩
    · change sphereIso f ((sphereIso f).symm s) ∈ A
      simpa only [MeasurableEquiv.apply_symm_apply] using hs
    · change r • f.symm (s : ℂ) = v
      apply f.injective
      rw [map_smul, f.apply_symm_apply]
      exact hv

private theorem sphereIso_map (f : ℂ ≃ₗᵢ[ℝ] ℂ) :
    Measure.map (sphereIso f) surface = surface := by
  ext A hA
  rw [Measure.map_apply (sphereIso f).measurable hA]
  rw [Measure.toSphere_apply' _ ((sphereIso f).measurable hA), Measure.toSphere_apply' _ hA]
  change _ * (volume : Measure ℂ) (cone (sphereIso f ⁻¹' A)) = _ * (volume : Measure ℂ) (cone A)
  rw [cone_preimage]
  exact congrArg (fun a : ℝ≥0∞ => (Module.finrank ℝ ℂ : ℝ≥0∞) * a)
    ((f.toHomeomorph.measurableEmbedding.map_apply (volume : Measure ℂ) (cone A)).symm.trans
      (congrArg (fun m : Measure ℂ => m (cone A)) f.measurePreserving.map_eq))

private theorem sphereIso_image (f : ℂ ≃ₗᵢ[ℝ] ℂ) {E : Set S} (hE : MeasurableSet E) :
    surface (sphereIso f '' E) = surface E := by
  have hMeas : MeasurableSet (sphereIso f '' E) := (sphereIso f).measurableSet_image.mpr hE
  -- Compare the pushforward with the original measure.
  exact Eq.trans (congrArg (fun m : Measure S => m (sphereIso f '' E)) (sphereIso_map f).symm)
    (by rw [Measure.map_apply (sphereIso f).measurable hMeas,
      Set.preimage_image_eq _ (sphereIso f).injective])

private def foot (K : Set ℂ) (c : ℂ) : Set S := {z | c + (z : ℂ) ∈ K}

private theorem footClosed {K : Set ℂ} (hK : IsClosed K) (c : ℂ) :
    IsClosed (foot K c) :=
  hK.preimage (continuous_const.add continuous_subtype_val)

private theorem antipodal_bound {u v : ℂ} (hu : ‖u‖ = 1)
    (hp : ‖u + v‖ ≤ 1) (hm : ‖u - v‖ ≤ 1) : v = 0 := by
  have eq : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hp2 : ‖u + v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u + v)]
  have hm2 : ‖u - v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u - v)]
  have zz : ‖v‖ = 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.mp zz

private theorem footDisj {K : Set ℂ} {c d : ℂ} (hcd : c ≠ d)
    (hc : ∀ {x}, x ∈ K → ‖x-c‖ ≤ 1) (hd : ∀ {x}, x ∈ K → ‖x-d‖ ≤ 1) :
    Disjoint (foot K c) (foot K d) := by
  rw [Set.disjoint_left]
  intro u hu hv
  have hu1 : ‖(u : ℂ)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.property
  have hp : ‖(u : ℂ) + (c-d)‖ ≤ 1 := by
    convert hd hu using 1 <;> ring
  have hm : ‖(u : ℂ) - (c-d)‖ ≤ 1 := by
    convert hc hv using 1 <;> ring
  exact hcd (sub_eq_zero.mp (antipodal_bound hu1 hp hm))

private theorem footProper {K : Set ℂ} {c d : ℂ} (hcd : c ≠ d)
    (hd : ∀ {x}, x ∈ K → ‖x-d‖ ≤ 1) : foot K c ≠ Set.univ := by
  intro eq
  let u : S := ⟨1, by simp [Metric.mem_sphere, dist_zero_right]⟩
  let v : S := ⟨-1, by simp [Metric.mem_sphere, dist_zero_right]⟩
  have hu : u ∈ foot K c := by rw [eq]; trivial
  have hv : v ∈ foot K c := by rw [eq]; trivial
  have hp : ‖(1 : ℂ) + (c-d)‖ ≤ 1 := by
    have h := hd hu
    change ‖c + 1 - d‖ ≤ 1 at h
    convert h using 1 <;> ring
  have hm : ‖(1 : ℂ) - (c-d)‖ ≤ 1 := by
    have h := hd hv
    change ‖c + (-1) - d‖ ≤ 1 at h
    rw [← norm_neg (1 - (c-d))]
    convert h using 1 <;> ring
  exact hcd (sub_eq_zero.mp (antipodal_bound (norm_one : ‖(1 : ℂ)‖ = 1) hp hm))

private theorem open_of_disj_cover {X : Type*} [TopologicalSpace X] {s t : Set X}
    (ht : IsClosed t) (h : Disjoint s t) (he : s ∪ t = Set.univ) : IsOpen s := by
  have eq : s = tᶜ := by
    ext x
    constructor
    · exact fun hx hy => Set.disjoint_left.mp h hx hy
    · intro hx
      have hi : x ∈ s ∪ t := by rw [he]; trivial
      exact hi.resolve_right hx
  rw [eq]
  exact ht.isOpen_compl

theorem distinct_impossible (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ)
    (hcov : A ∪ (f '' A) ∪ (g '' A) = Metric.closedBall 0 1)
    (hf : f.symm 0 ≠ 0) (hg : g.symm 0 ≠ 0) (hfg : f.symm 0 ≠ g.symm 0) : False := by
  let c := f.symm 0
  let d := g.symm 0
  let K : Set ℂ := Metric.closedBall 0 1 ∩ Metric.closedBall c 1 ∩ Metric.closedBall d 1
  let E0 := foot K 0
  let E1 := foot K c
  let E2 := foot K d
  have hK : IsClosed K := (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).inter
    Metric.isClosed_closedBall
  have h0 : ∀ {x}, x ∈ K → ‖x - 0‖ ≤ 1 := fun hx => by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx.1.1
  have h1 : ∀ {x}, x ∈ K → ‖x - c‖ ≤ 1 := fun hx => by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx.1.2
  have h2 : ∀ {x}, x ∈ K → ‖x - d‖ ≤ 1 := fun hx => by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx.2
  have hA : A ⊆ K := by
    intro x hx
    have ha : x ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [← hcov]; exact Or.inl (Or.inl hx)
    have hF : f x ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [← hcov]; exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
    have hG : g x ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [← hcov]; exact Or.inr ⟨x, hx, rfl⟩
    refine ⟨⟨ha, ?_⟩, ?_⟩
    · change dist x (f.symm 0) ≤ 1
      rwa [← f.isometry.dist_eq, f.apply_symm_apply]
    · change dist x (g.symm 0) ≤ 1
      rwa [← g.isometry.dist_eq, g.apply_symm_apply]
  have hc0 : IsClosed E0 := footClosed hK _
  have hc1 : IsClosed E1 := footClosed hK _
  have hc2 : IsClosed E2 := footClosed hK _
  have hd01 : Disjoint E0 E1 := footDisj hf.symm h0 h1
  have hd02 : Disjoint E0 E2 := footDisj hg.symm h0 h2
  have hd12 : Disjoint E1 E2 := footDisj hfg h1 h2
  have hneq0 : E0 ≠ Set.univ := footProper hf.symm h1
  have hneq1 : E1 ≠ Set.univ := footProper hf h0
  have hneq2 : E2 ≠ Set.univ := footProper hg h0
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide))
      (0 : ℂ) (by norm_num))
  have hm : E0 ∪ E1 ∪ E2 ≠ Set.univ := by
    intro hh
    have hop0 : IsOpen E0 := open_of_disj_cover (hc1.union hc2)
      (disjoint_sup_right.mpr ⟨hd01, hd02⟩) (by rwa [← Set.union_assoc])
    by_cases hn0 : E0.Nonempty
    · exact hneq0 (IsClopen.eq_univ ⟨hc0, hop0⟩ hn0)
    have he0 : E0 = ∅ := Set.not_nonempty_iff_eq_empty.mp hn0
    have hh' : E1 ∪ E2 = Set.univ := by simpa [he0] using hh
    have hop1 : IsOpen E1 := open_of_disj_cover hc2 hd12 hh'
    by_cases hn1 : E1.Nonempty
    · exact hneq1 (IsClopen.eq_univ ⟨hc1, hop1⟩ hn1)
    exact hneq2 (by simpa [Set.not_nonempty_iff_eq_empty.mp hn1] using hh')
  let L := f.toRealLinearIsometryEquiv
  let M := g.toRealLinearIsometryEquiv
  have hL : ∀ x : ℂ, f (c+x) = L x := by
    intro x
    have hc : L c = -(f 0) := by simp [L, c]
    have hh : L (c+x) = f (c+x) - f 0 := f.toRealLinearIsometryEquiv_apply _
    rw [map_add, hc] at hh
    linear_combination -hh
  have hM : ∀ x : ℂ, g (d+x) = M x := by
    intro x
    have hc : M d = -(g 0) := by simp [M, d]
    have hh : M (d+x) = g (d+x) - g 0 := g.toRealLinearIsometryEquiv_apply _
    rw [map_add, hc] at hh
    linear_combination -hh
  have hxcover : (Set.univ : Set S) ⊆ E0 ∪ sphereIso L '' E1 ∪ sphereIso M '' E2 := by
    intro u _
    have hu : ‖(u : ℂ)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.property
    have hud : (u : ℂ) ∈ A ∪ f '' A ∪ g '' A := by
      rw [hcov, Metric.mem_closedBall, dist_zero_right, hu]
    rcases hud with (ha | ⟨x,hx,he⟩) | ⟨x,hx,he⟩
    · exact Or.inl (Or.inl (by change (0 : ℂ) + (u : ℂ) ∈ K; simpa using hA ha))
    · have ht : ‖x-c‖ = 1 := by
        rw [← dist_eq_norm]
        change dist x (f.symm 0) = 1
        rw [← f.isometry.dist_eq, f.apply_symm_apply, he, dist_zero_right, hu]
      let v : S := ⟨x-c, by simpa [Metric.mem_sphere, dist_zero_right] using ht⟩
      refine Or.inl (Or.inr ⟨v, ?_, ?_⟩)
      · change c + (x-c) ∈ K
        convert hA hx using 1 <;> ring
      · apply Subtype.ext
        change L (x-c) = (u : ℂ)
        rw [← hL]
        convert he using 1 <;> ring
    · have ht : ‖x-d‖ = 1 := by
        rw [← dist_eq_norm]
        change dist x (g.symm 0) = 1
        rw [← g.isometry.dist_eq, g.apply_symm_apply, he, dist_zero_right, hu]
      let v : S := ⟨x-d, by simpa [Metric.mem_sphere, dist_zero_right] using ht⟩
      refine Or.inr ⟨v, ?_, ?_⟩
      · change d + (x-d) ∈ K
        convert hA hx using 1 <;> ring
      · apply Subtype.ext
        change M (x-d) = (u : ℂ)
        rw [← hM]
        convert he using 1 <;> ring
  have hupper : surface Set.univ ≤ surface E0 + surface E1 + surface E2 := by
    calc
      surface Set.univ ≤ surface (E0 ∪ sphereIso L '' E1 ∪ sphereIso M '' E2) :=
        measure_mono hxcover
      _ ≤ (surface E0 + surface (sphereIso L '' E1)) + surface (sphereIso M '' E2) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = _ := by rw [sphereIso_image L hc1.measurableSet, sphereIso_image M hc2.measurableSet]
  let E := E0 ∪ E1 ∪ E2
  have hec : IsClosed E := (hc0.union hc1).union hc2
  have heq : surface E = surface E0 + surface E1 + surface E2 := by
    dsimp [E]
    have hd : Disjoint (E0 ∪ E1) E2 := disjoint_sup_left.mpr ⟨hd02,hd12⟩
    rw [measure_union hd hc2.measurableSet, measure_union hd01 hc1.measurableSet]
  have hnon : (Eᶜ : Set S).Nonempty := Set.nonempty_compl.mpr hm
  have hpos : 0 < surface Eᶜ := hec.isOpen_compl.measure_pos surface hnon
  have hsum : surface E + surface Eᶜ = surface Set.univ := by
    have hd : Disjoint E Eᶜ := Set.disjoint_left.mpr (fun _ h h' => h' h)
    rw [← measure_union hd hec.measurableSet.compl, Set.union_compl_self]
  have hlt : surface E < surface E + surface Eᶜ :=
    ENNReal.lt_add_right (measure_lt_top _ _).ne hpos.ne'
  exact (not_lt_of_ge (heq ▸ hupper)) (hsum ▸ hlt)

end M119
end

/-! ## Reduction to complex coordinates and classification of the motions -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private abbrev D : Set ℂ := Metric.closedBall 0 1

private theorem memD (x : ℂ) : x ∈ D ↔ ‖x‖ ≤ 1 := by
  simp [D, Metric.mem_closedBall, dist_eq_norm]

private theorem inv_center_zero (f : ℂ ≃ᵢ ℂ) : f.symm 0 = 0 ↔ f 0 = 0 := by
  constructor
  · intro h
    exact (congrArg f h).symm.trans (f.apply_symm_apply 0)
  · intro h
    exact (congrArg f.symm h).symm.trans (f.symm_apply_apply 0)

private theorem raw_isometry (F : ℂ ≃ᵢ ℂ) (v : ℂ) (hv : F v = 0) :
    ∃ (u : ℂ) (b : Bool), ‖u‖ = 1 ∧ ∀ z : ℂ, F z = u * rev b (z - v) := by
  let L := F.toRealLinearIsometryEquiv
  have hL (z : ℂ) : L (z - v) = F z := by
    rw [map_sub]
    change (F z - F 0) - (F v - F 0) = F z
    rw [hv]
    abel
  obtain ⟨u, hu | hu⟩ := linear_isometry_complex L
  · exact ⟨u, false, Circle.norm_coe u, fun z => by
      rw [← hL z, hu]
      simp [rev]⟩
  · exact ⟨u, true, Circle.norm_coe u, fun z => by
      rw [← hL z, hu]
      simp [rev]⟩

private theorem iso_preserves_D (F : ℂ ≃ᵢ ℂ) (hF : F 0 = 0) (z : ℂ) :
    F z ∈ D ↔ z ∈ D := by
  change dist (F z) 0 ≤ 1 ↔ dist z 0 ≤ 1
  have hd : dist (F z) 0 = dist z 0 := by simpa only [hF] using F.dist_eq z 0
  rw [hd]

private theorem disk_partition_cover (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ)
    (hcov : A ∪ f '' A ∪ g '' A = D) (x : ℂ) (hx : x ∈ D) :
    x ∈ A ∨ f.symm x ∈ A ∨ g.symm x ∈ A := by
  rw [← hcov] at hx
  rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl (by simpa using hy))
  · exact Or.inr (Or.inr (by simpa using hy))

private theorem disk_partition_members (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ)
    (hcov : A ∪ f '' A ∪ g '' A = D) {x : ℂ} (hx : x ∈ A) :
    x ∈ D ∧ f x ∈ D ∧ g x ∈ D := by
  rw [← hcov]
  exact ⟨Or.inl (Or.inl hx), Or.inl (Or.inr ⟨x, hx, rfl⟩), Or.inr ⟨x, hx, rfl⟩⟩

private theorem forced_zero (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ)
    (hcov : A ∪ f '' A ∪ g '' A = D)
    (h1 : Disjoint A (f '' A)) (hf : f 0 = 0) :
    0 ∉ A ∧ g.symm 0 ∈ A := by
  have h0 : (0 : ℂ) ∈ D := (memD 0).2 (by simp)
  have ha : (0 : ℂ) ∉ A := fun h => Set.disjoint_left.mp h1 h ⟨0,h,hf⟩
  have hs : f.symm (0 : ℂ) = 0 := (inv_center_zero f).2 hf
  exact ⟨ha, by simpa [hs, ha] using disk_partition_cover A f g hcov 0 h0⟩

private theorem centered_not_reflect (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ)
    (hcov : A ∪ f '' A ∪ g '' A = D) (h1 : Disjoint A (f '' A))
    (h20 : g.symm 0 ≠ 0) {u : ℂ} (hu : ‖u‖ = 1)
    (hfu : ∀ z : ℂ, f z = u * conj z) : False := by
  let e := Complex.exp (((Complex.arg u / 2 : ℝ) : ℂ) * I)
  have hu' : Complex.exp ((Complex.arg u : ℂ) * I) = u := by
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  have he : ‖e‖ = 1 := by
    simp [e, Complex.norm_exp, Complex.mul_re]
  have he2 : e * e = u := by
    calc
      e * e = Complex.exp ((Complex.arg u : ℂ) * I) := by
        dsimp [e]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = u := hu'
  have hnorm : e * conj e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    norm_num
  have hfe : f e = e := by rw [hfu, ← he2, mul_assoc, hnorm, mul_one]
  have hfm : f (-e) = -e := by rw [hfu, map_neg, mul_neg, ← hfu, hfe]
  have hfcover (z : ℂ) (hz : z ∈ D) (hfix : f z = z) : g.symm z ∈ A := by
    have ha : z ∉ A := fun h => Set.disjoint_left.mp h1 h ⟨z,h,hfix⟩
    have hs : f.symm z = z := (congrArg f.symm hfix).symm.trans (f.symm_apply_apply z)
    simpa [hs,ha] using disk_partition_cover A f g hcov z hz
  let x := g.symm e
  let y := g.symm (-e)
  have ha : x ∈ A := hfcover e ((memD e).2 he.le) hfe
  have hb : y ∈ A := hfcover (-e) ((memD (-e)).2 (by simpa using he.le)) hfm
  have hx := (memD x).1 (disk_partition_members A f g hcov ha).1
  have hy := (memD y).1 (disk_partition_members A f g hcov hb).1
  have hd : ‖x - y‖ = 2 := by
    change ‖g.symm e - g.symm (-e)‖ = 2
    rw [← dist_eq_norm, g.symm.dist_eq, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, he]
    norm_num
  have hsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hzero : x + y = 0 := by
    have hax : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hay : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    rw [← norm_le_zero_iff]
    have hh := hsq (x + y)
    simp only [Complex.add_re, Complex.add_im] at hh
    rw [hsq] at hax hay
    have hh' := hsq (x - y)
    rw [hd, Complex.sub_re, Complex.sub_im] at hh'
    nlinarith [norm_nonneg (x + y)]
  have hmid := g.symm.map_midpoint e (-e)
  apply h20
  have hmp (a b : ℂ) : midpoint ℝ a b = ((2 : ℂ)⁻¹) * (a + b) := by
    rw [midpoint_eq_smul_add, Complex.real_smul]
    norm_num
  change g.symm (midpoint ℝ e (-e)) = midpoint ℝ x y at hmid
  simpa [hmp, hzero] using hmid

private theorem exp_phase (u : ℂ) (hu : ‖u‖ = 1) : U (Complex.arg u) = u := by
  simpa [U, hu] using Complex.norm_mul_exp_arg_mul_I u

private theorem rev_mul' (b : Bool) (z w : ℂ) :
    rev b (z*w) = rev b z * rev b w := by cases b <;> simp [rev]

private theorem rev_sub' (b : Bool) (z w : ℂ) :
    rev b (z-w) = rev b z - rev b w := by cases b <;> simp [rev]

private theorem rev_add' (b : Bool) (z w : ℂ) :
    rev b (z+w) = rev b z + rev b w := by cases b <;> simp [rev]

private theorem rev_real' (b : Bool) (t : ℝ) : rev b (t : ℂ) = t := by
  cases b <;> simp [rev]

private theorem rev_invol' (b : Bool) (z : ℂ) : rev b (rev b z) = z := by
  cases b <;> simp [rev]

private theorem U_norm' (t : ℝ) : ‖U t‖ = 1 := by
  simp [U, Complex.norm_exp, Complex.mul_re]

private theorem U_add' (t s : ℝ) : U (t+s) = U t * U s := by
  simp [U, add_mul, Complex.exp_add]

private theorem U_ne_zero' (t : ℝ) : U t ≠ 0 := by simp [U]

private theorem U_rev_neg' (t : ℝ) : conj (U t) = U (-t) := by
  simp [U, ← Complex.exp_conj, mul_neg, neg_mul]

private theorem centered_normalize (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ)
    (hcov : A ∪ f '' A ∪ g '' A = D)
    (h1 : Disjoint A (f '' A)) (h2 : Disjoint A (g '' A))
    (h3 : Disjoint (f '' A) (g '' A))
    (hf : f 0 = 0) (hg : g.symm 0 ≠ 0) : Nonempty Raw := by
  let c₀ : ℂ := g.symm 0
  have hcA : c₀ ∈ A := (forced_zero A f g hcov h1 hf).2
  have hc : 0 < ‖c₀‖ := norm_pos_iff.mpr hg
  have hcg : g c₀ = 0 := g.apply_symm_apply 0
  obtain ⟨u, b, hu, hfu⟩ := raw_isometry f 0 hf
  cases b with
  | true =>
      exact False.elim (centered_not_reflect A f g hcov h1 hg hu
        (fun z => by simpa [rev] using hfu z))
  | false =>
    have hfz (z : ℂ) : f z = u * z := by simpa [rev] using hfu z
    have harg : Complex.arg u ≠ 0 := by
      intro hh
      have hu1 : u = 1 := by simpa [hh, U] using (exp_phase u hu).symm
      exact Set.disjoint_left.mp h1 hcA ⟨c₀, hcA, by rw [hfz,hu1,one_mul]⟩
    let k : Bool := decide (Complex.arg u < 0)
    let t : ℝ := |Complex.arg u|
    have ht : 0 < t := abs_pos.mpr harg
    have htp : t ≤ Real.pi := Complex.abs_arg_le_pi u
    have htU : rev k u = U t := by
      change rev (decide (Complex.arg u < 0)) u = U |Complex.arg u|
      by_cases hk : Complex.arg u < 0
      · rw [abs_of_neg hk]
        simpa [rev,hk,U_rev_neg'] using congrArg (fun z : ℂ => conj z) (exp_phase u hu).symm
      · rw [abs_of_nonneg (le_of_not_gt hk)]
        simpa [rev,hk] using (exp_phase u hu).symm
    let l : ℂ := conj c₀ / (‖c₀‖ : ℂ)
    have hl : ‖l‖ = 1 := by simp [l, hc.ne']
    let e : Circle := ⟨l, by simpa [Submonoid.unitSphere] using hl⟩
    let C : ℂ ≃ᵢ ℂ := ((rotation e).trans (if k then conjLIE else LinearIsometryEquiv.refl ℝ ℂ)).toIsometryEquiv
    have hC (z : ℂ) : C z = rev k (l*z) := by
      change (if k then conjLIE else LinearIsometryEquiv.refl ℝ ℂ) (rotation e z) =
        rev k (l*z)
      rw [rotation_apply]
      change (if k then conjLIE else LinearIsometryEquiv.refl ℝ ℂ) (l*z) = rev k (l*z)
      cases h : k <;> simp [h,rev]
    have hC0 : C 0 = 0 := by rw [hC,mul_zero]; cases k <;> simp [rev]
    have hCR (z : ℂ) : C (f z) = U t * C z := by
      rw [hfz, hC, hC, show l*(u*z) = u*(l*z) by ring, rev_mul', htU]
    have hCc : C c₀ = (‖c₀‖ : ℂ) := by
      rw [hC]
      have hmul : l*c₀ = (‖c₀‖ : ℂ) := by
        change (conj c₀ / (‖c₀‖ : ℂ)) * c₀ = (‖c₀‖ : ℂ)
        rw [div_mul_eq_mul_div, mul_comm (conj c₀) c₀, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast
        field_simp [hc.ne']
      rw [hmul,rev_real']
    let G := (C.symm.trans g).trans C
    have hG : G (‖c₀‖ : ℂ) = 0 := by
      change C (g (C.symm (‖c₀‖ : ℂ))) = 0
      rw [← hCc,C.symm_apply_apply,hcg,hC0]
    obtain ⟨v, j, hv, hGv⟩ := raw_isometry G (‖c₀‖ : ℂ) hG
    let p : ℝ := Complex.arg v
    have hGp (z : ℂ) : G z = U p * (rev j z - (‖c₀‖ : ℂ)) := by
      rw [hGv, exp_phase v hv, rev_sub', rev_real']
    have hCH (x : ℂ) : C (g x) = U p * (rev j (C x) - (‖c₀‖ : ℂ)) := by
      rw [← hGp]
      change C (g x) = C (g (C.symm (C x)))
      rw [C.symm_apply_apply]
    have hRback (z : ℂ) : C (f.symm (C.symm z)) = U (-t) * z := by
      have hh := hCR (f.symm (C.symm z))
      rw [f.apply_symm_apply,C.apply_symm_apply] at hh
      calc
        C (f.symm (C.symm z)) = (U (-t) * U t) * C (f.symm (C.symm z)) := by
          rw [← U_add', neg_add_cancel, show U 0 = 1 by simp [U],one_mul]
        _ = U (-t) * z := by rw [mul_assoc, ← hh]
    have hHback (z : ℂ) : C (g.symm (C.symm z)) =
        (‖c₀‖ : ℂ) + rev j (U (-p) * z) := by
      have hh := hCH (g.symm (C.symm z))
      rw [g.apply_symm_apply,C.apply_symm_apply] at hh
      have he : U (-p) * z = rev j (C (g.symm (C.symm z))) - (‖c₀‖ : ℂ) := by
        conv_lhs => rw [hh]
        rw [← mul_assoc, ← U_add', neg_add_cancel, show U 0 = 1 by simp [U],one_mul]
      rw [he, rev_sub', rev_invol', rev_real']
      ring
    refine ⟨{
      A := fun z => C.symm z ∈ A
      c := ‖c₀‖
      θ := t
      φ := p
      flip := j
      hc := hc
      hc1 := (memD c₀).1 (disk_partition_members A f g hcov hcA).1
      ht := ht
      htp := htp
      hp := Complex.neg_pi_lt_arg v
      hpp := Complex.arg_le_pi v
      inside := ?_
      lens := ?_
      noR := ?_
      noH := ?_
      noRH := ?_
      cover := ?_
    }⟩
    · intro z hz
      have hh := (iso_preserves_D C hC0 (C.symm z)).2
        (disk_partition_members A f g hcov hz).1
      rw [C.apply_symm_apply] at hh
      exact (memD z).1 hh
    · intro z hz
      have hh := (memD (g (C.symm z))).1 (disk_partition_members A f g hcov hz).2.2
      have hd : dist z (‖c₀‖ : ℂ) = ‖g (C.symm z)‖ := by
        rw [← hCc]
        calc
          dist z (C c₀) = dist (C (C.symm z)) (C c₀) := by rw [C.apply_symm_apply]
          _ = dist (C.symm z) c₀ := C.dist_eq _ _
          _ = dist (g (C.symm z)) (g c₀) := (g.dist_eq _ _).symm
          _ = _ := by rw [hcg, dist_zero_right]
      rw [← dist_eq_norm, hd]
      exact hh
    · intro z hz hR
      apply Set.disjoint_left.mp h1 hR
      refine ⟨C.symm z,hz,?_⟩
      apply C.injective
      rw [hCR,C.apply_symm_apply,C.apply_symm_apply]
    · intro z hz hH
      apply Set.disjoint_left.mp h2 hH
      refine ⟨C.symm z,hz,?_⟩
      apply C.injective
      rw [hCH,C.apply_symm_apply,C.apply_symm_apply]
    · intro x y hx hy hxy
      have hh : f (C.symm x) = g (C.symm y) := C.injective (by
        rw [hCR,hCH,C.apply_symm_apply,C.apply_symm_apply]
        exact hxy)
      exact Set.disjoint_left.mp h3 ⟨C.symm x,hx,rfl⟩ ⟨C.symm y,hy,hh.symm⟩
    · intro z hz
      have hzz : C.symm z ∈ D := (iso_preserves_D C hC0 (C.symm z)).1
        (by simpa using (memD z).2 hz)
      rcases disk_partition_cover A f g hcov _ hzz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [← hRback,C.symm_apply_apply]; exact h))
      · exact Or.inr (Or.inr (by rw [← hHback,C.symm_apply_apply]; exact h))

theorem normalize_of_distinct_impossible
    (distinct_impossible : ∀ (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ),
      A ∪ f '' A ∪ g '' A = D →
      f.symm 0 ≠ 0 → g.symm 0 ≠ 0 → f.symm 0 ≠ g.symm 0 → False)
    (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ)
    (hcov : A ∪ f '' A ∪ g '' A = Metric.closedBall 0 1)
    (h1 : Disjoint A (f '' A)) (h2 : Disjoint A (g '' A)) (h3 : Disjoint (f '' A) (g '' A)) :
    Nonempty Raw := by
  by_cases hf : f.symm (0 : ℂ) = 0
  · have hf0 := (inv_center_zero f).1 hf
    by_cases hg : g.symm (0 : ℂ) = 0
    · exact False.elim ((forced_zero A f g hcov h1 hf0).1
        (hg ▸ (forced_zero A f g hcov h1 hf0).2))
    · exact centered_normalize A f g hcov h1 h2 h3 hf0 hg
  · by_cases hg : g.symm (0 : ℂ) = 0
    · exact centered_normalize A g f (by simpa only [Set.union_right_comm] using hcov)
        h2 h1 h3.symm ((inv_center_zero g).1 hg) hf
    · by_cases hfg : f.symm (0 : ℂ) = g.symm 0
      · let F := f.symm.trans g
        have hF : F 0 = 0 := by
          change g (f.symm 0) = 0
          rw [hfg,g.apply_symm_apply]
        have hss : f.symm.symm (0 : ℂ) ≠ 0 := by
          simpa using (mt (inv_center_zero f).2 hf)
        have hFset : F '' (f '' A) = g '' A := by
          ext x
          constructor
          · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
            exact ⟨y,hy,by simp [F]⟩
          · rintro ⟨y,hy,rfl⟩
            exact ⟨f y,⟨y,hy,rfl⟩,by simp [F]⟩
        have hGset : f.symm '' (f '' A) = A := by
          ext x
          constructor
          · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
            simpa using hy
          · intro hx
            exact ⟨f x,⟨x,hx,rfl⟩,f.symm_apply_apply x⟩
        refine centered_normalize (f '' A) F f.symm ?_ ?_ ?_ ?_ hF hss
        · rw [hFset,hGset]
          simpa only [Set.union_assoc,Set.union_comm,Set.union_left_comm] using hcov
        · rwa [hFset]
        · rw [hGset]
          exact h1.symm
        · rw [hFset,hGset]
          exact h2.symm
      · exact False.elim (distinct_impossible A f g hcov hf hg hfg)

end M119
end

/-! ## The normal form exists -/

section
noncomputable section
namespace M119

theorem normalize (A : Set ℂ) (f g : ℂ ≃ᵢ ℂ)
    (hcov : A ∪ (f '' A) ∪ (g '' A) = Metric.closedBall 0 1)
    (h1 : Disjoint A (f '' A)) (h2 : Disjoint A (g '' A))
    (h3 : Disjoint (f '' A) (g '' A)) : Nonempty Raw :=
  normalize_of_distinct_impossible distinct_impossible A f g hcov h1 h2 h3

end M119
end

/-! ## Transporting the original plane to the complex plane -/

section
noncomputable section
namespace M119

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Transport the original closed planar disk problem to the complex-plane formulation. -/
theorem not_partition (no : ∀ d : Raw, False) :
    ¬ (∃ A B C : Set E2, A ∪ B ∪ C = Metric.closedBall 0 1 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      ∃ f g : E2 ≃ᵢ E2, f '' A = B ∧ g '' A = C) := by
  rintro ⟨A,B,C,hcov,h1,h2,h3,f,g,hf,hg⟩
  let e : E2 ≃ᵢ ℂ := Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv
  have he0 : e 0 = 0 := Complex.orthonormalBasisOneI.repr.symm.map_zero
  let T (s : Set E2) : Set ℂ := e.symm ⁻¹' s
  let F : ℂ ≃ᵢ ℂ := (e.symm.trans f).trans e
  let G : ℂ ≃ᵢ ℂ := (e.symm.trans g).trans e
  have transport_image (iso : E2 ≃ᵢ E2) (s : Set E2) :
      ((e.symm.trans iso).trans e) '' T s = T (iso '' s) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hs : e.symm w ∈ s := hw
      change e.symm (e (iso (e.symm w))) ∈ iso '' s
      rw [e.symm_apply_apply]
      exact ⟨e.symm w,hs,rfl⟩
    · change e.symm z ∈ iso '' s → _
      rintro ⟨x,hx,hz⟩
      refine ⟨e x,?_ ,?_⟩
      · change e.symm (e x) ∈ s
        rwa [e.symm_apply_apply]
      · change e (iso (e.symm (e x))) = z
        rw [e.symm_apply_apply, hz, e.apply_symm_apply]
  have hF : F '' T A = T B := by
    change ((e.symm.trans f).trans e) '' T A = T B
    rw [transport_image, hf]
  have hG : G '' T A = T C := by
    change ((e.symm.trans g).trans e) '' T A = T C
    rw [transport_image, hg]
  have tCov : T A ∪ F '' T A ∪ G '' T A = Metric.closedBall 0 1 := by
    rw [hF,hG]
    have h := congrArg T hcov
    simpa only [T, Set.preimage_union, e.symm.preimage_closedBall,
      IsometryEquiv.symm_symm, he0] using h
  have tDisj {s r : Set E2} (h : Disjoint s r) : Disjoint (T s) (T r) := by
    rw [Set.disjoint_left]
    exact fun _ hs hr => Set.disjoint_left.mp h hs hr
  have t1 : Disjoint (T A) (F '' T A) := by rw [hF]; exact tDisj h1
  have t2 : Disjoint (T A) (G '' T A) := by rw [hG]; exact tDisj h2
  have t3 : Disjoint (F '' T A) (G '' T A) := by rw [hF,hG]; exact tDisj h3
  obtain ⟨d⟩ := normalize (T A) F G tCov t1 t2 t3
  exact no d


end M119
end

/-! ## Elementary motion identities and partition rules -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

@[simp] theorem U_zero : U 0 = 1 := by simp [U]
@[simp] theorem U_pi : U Real.pi = -1 := Complex.exp_pi_mul_I
@[simp] theorem norm_U (a : ℝ) : ‖U a‖ = 1 := Complex.norm_exp_ofReal_mul_I a
@[simp] theorem U_re (a : ℝ) : (U a).re = Real.cos a := Complex.exp_ofReal_mul_I_re a
@[simp] theorem U_im (a : ℝ) : (U a).im = Real.sin a := Complex.exp_ofReal_mul_I_im a
@[simp] theorem conj_U (a : ℝ) : conj (U a) = U (-a) := by
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]
theorem U_add (a b : ℝ) : U (a+b) = U a * U b := by
  simp only [U, ofReal_add, add_mul, Complex.exp_add]
theorem U_sub (a b : ℝ) : U (a-b) = U a * U (-b) := by
  rw [sub_eq_add_neg, U_add]
@[simp] theorem U_neg_mul (a : ℝ) : U (-a) * U a = 1 := by rw [← U_add, neg_add_cancel, U_zero]
@[simp] theorem U_mul_neg (a : ℝ) : U a * U (-a) = 1 := by rw [← U_add, add_neg_cancel, U_zero]
@[simp] theorem U_two_pi : U (2 * Real.pi) = 1 := by rw [two_mul, U_add, U_pi]; norm_num
@[simp] theorem U_add_two_pi (a : ℝ) : U (a+2*Real.pi) = U a := by rw [U_add, U_two_pi, mul_one]
@[simp] theorem U_sub_two_pi (a : ℝ) : U (a-2*Real.pi) = U a := by
  simpa only [sub_add_cancel] using (U_add_two_pi (a-2*Real.pi)).symm
@[simp] theorem rev_true (z : ℂ) : rev true z = conj z := rfl
@[simp] theorem rev_false (z : ℂ) : rev false z = z := rfl
@[simp] theorem norm_rev (b : Bool) (z : ℂ) : ‖rev b z‖ = ‖z‖ := by cases b <;> simp
@[simp] theorem rev_rev (b : Bool) (z : ℂ) : rev b (rev b z) = z := by cases b <;> simp
@[simp] theorem rev_real (b : Bool) (x : ℝ) : rev b x = x := by cases b <;> simp
theorem rev_add (b : Bool) (x y : ℂ) : rev b (x+y) = rev b x + rev b y := by cases b <;> simp
theorem rev_sub (b : Bool) (x y : ℂ) : rev b (x-y) = rev b x - rev b y := by cases b <;> simp
theorem rev_mul (b : Bool) (x y : ℂ) : rev b (x*y) = rev b x * rev b y := by cases b <;> simp

namespace Raw
variable (d : Raw)
@[simp] theorem Rr (z : ℂ) : d.R (d.r z) = z := by simp [R, r, ← mul_assoc]
@[simp] theorem rR (z : ℂ) : d.r (d.R z) = z := by simp [R, r, ← mul_assoc]
@[simp] theorem Hh (z : ℂ) : d.H (d.h z) = z := by simp [H, h, rev_add, ← mul_assoc]
@[simp] theorem hH (z : ℂ) : d.h (d.H z) = z := by simp [H, h, rev_sub, ← mul_assoc]
@[simp] theorem norm_R (z : ℂ) : ‖d.R z‖ = ‖z‖ := by simp [R]
@[simp] theorem norm_r (z : ℂ) : ‖d.r z‖ = ‖z‖ := by simp [r]
@[simp] theorem norm_H (z : ℂ) : ‖d.H z‖ = ‖z - d.c‖ := by
  rw [H, norm_mul, norm_U, one_mul]
  simpa only [rev_sub, rev_real] using norm_rev d.flip (z - d.c)
@[simp] theorem norm_h (z : ℂ) : ‖d.h z‖ = ‖z + U d.φ * d.c‖ := by
  have hz : z + U d.φ * d.c = U d.φ * rev d.flip (d.h z) := by
    calc
      _ = d.H (d.h z) + U d.φ * d.c := by rw [Hh]
      _ = _ := by unfold H; ring
  rw [hz, norm_mul, norm_U, one_mul, norm_rev]
theorem norm_r_sub (z : ℂ) : ‖d.r z - d.c‖ = ‖z - U d.θ * d.c‖ := by
  rw [← d.norm_R (d.r z - d.c)]
  change ‖U d.θ * (d.r z - ↑d.c)‖ = _
  rw [mul_sub, show U d.θ * d.r z = z from d.Rr z]

variable {x : ℂ}
theorem takeA (hx : ‖x‖ ≤ 1) (nr : ¬ d.A (d.r x)) (nh : ¬ d.A (d.h x)) : d.A x := by
  rcases d.cover hx with ha|ha|ha
  · exact ha
  · exact (nr ha).elim
  · exact (nh ha).elim
theorem takeR (hx : ‖x‖ ≤ 1) (na : ¬ d.A x) (nh : ¬ d.A (d.h x)) : d.A (d.r x) := by
  exact ((d.cover hx).resolve_left na).resolve_right nh
theorem takeH (hx : ‖x‖ ≤ 1) (na : ¬ d.A x) (nr : ¬ d.A (d.r x)) : d.A (d.h x) := by
  exact ((d.cover hx).resolve_left na).resolve_left nr
theorem notA (hv : 1 < ‖x - d.c‖) : ¬d.A x := fun ha => (d.lens ha).not_gt hv
theorem notR (hv : 1 < ‖x - U d.θ * d.c‖) : ¬d.A (d.r x) :=
  d.notA ((d.norm_r_sub x).symm ▸ hv)
theorem notH (hv : 1 < ‖x + U d.φ * d.c‖) : ¬d.A (d.h x) := by
  intro ha
  have hh := d.inside ha
  rw [norm_h] at hh
  exact hh.not_gt hv
theorem forceA (hx : ‖x‖ ≤ 1) (nr : 1 < ‖x - U d.θ * d.c‖)
    (nh : 1 < ‖x + U d.φ * d.c‖) : d.A x := d.takeA hx (d.notR nr) (d.notH nh)
theorem noR' (ha : d.A x) : ¬d.A (d.r x) := by
  intro hb
  exact d.noR hb (show d.A (d.R (d.r x)) by rwa [Rr])
theorem noH' (ha : d.A x) : ¬d.A (d.h x) := by
  intro hb
  exact d.noH hb (show d.A (d.H (d.h x)) by rwa [Hh])
theorem noRH' (ha : d.A (d.r x)) : ¬ d.A (d.h x) := by
  intro hb
  exact d.noRH ha hb ((d.Rr x).trans (d.Hh x).symm)
theorem H_in (ha : d.A x) : ‖d.H x‖ ≤ 1 := by rw [norm_H]; exact d.lens ha
theorem R_in (ha : d.A x) : ‖d.R x‖ ≤ 1 := by rw [norm_R]; exact d.inside ha
theorem c_mem : d.A d.c := by
  have n : ¬ d.A 0 := by
    intro h0
    apply d.noR h0
    simpa [R] using h0
  have h0 : d.A (d.h 0) := d.takeH (by simp) n (by simpa [r] using n)
  simpa [h, rev] using h0

end Raw
end M119
end
end

/-! ## Angular tests from the three containing discs -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

theorem cos_arc {a b : ℝ} (ha : 0 ≤ a)
    (hl : a < b) (hr : b < 2 * Real.pi - a) : Real.cos b < Real.cos a := by
  by_cases ht : b ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi ha ht hl
  · rw [← Real.cos_two_pi_sub b]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)

theorem sq_sub_real (z : ℂ) (t : ℝ) :
    ‖z - (t : ℂ)‖^2 = ‖z‖^2 + t^2 - 2*t*z.re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, Complex.sq_norm z]
  simp only [Complex.conj_ofReal, Complex.mul_re, ofReal_re, ofReal_im]
  ring

theorem polar_sq (s a t : ℝ) :
    ‖(s : ℂ)*U a - t‖^2 = s^2+t^2-2*t*s*Real.cos a := by
  rw [sq_sub_real, norm_mul, norm_U, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Complex.mul_re, ofReal_re, ofReal_im, U_re]
  ring

theorem polar_neg_norm (s a t : ℝ) :
    ‖(s : ℂ)*U (-a) - t‖ = ‖(s : ℂ)*U a - t‖ := by
  simpa using Complex.norm_conj ((s : ℂ)*U a - t)

theorem polar_plus (s a b t : ℝ) :
    ‖(s : ℂ)*U a + U b * t‖ = ‖(s : ℂ)*U (a - b + Real.pi) - t‖ := by
  have hx : (s : ℂ)*U (a - b + Real.pi) - t =
      -(U (-b) * ((s : ℂ)*U a + U b * t)) := by
    rw [U_add, U_sub, U_pi, mul_add (U (-b)), ← mul_assoc (U (-b)) (U b), U_neg_mul]
    ring
  rw [hx, norm_neg, norm_mul, norm_U, one_mul]

namespace Raw
variable (d : Raw)

theorem radial_out {s α β : ℝ} (hs : 0 < s) (h0 : 0 ≤ α) (_hp : α ≤ Real.pi)
    (he : ‖(s : ℂ) * U α - d.c‖ = 1) (hl : α < β) (hr : β < 2 * Real.pi - α) :
    1 < ‖(s : ℂ) * U β - d.c‖ := by
  have hc := cos_arc h0 hl hr
  have p := mul_lt_mul_of_pos_left hc (show 0 < 2*d.c*s by have := d.hc; positivity)
  have hsq : 1^2 < ‖(s : ℂ)*U β - d.c‖^2 := by
    conv_lhs => rw [← he]
    rw [polar_sq, polar_sq]
    linarith
  nlinarith [norm_nonneg ((s : ℂ)*U β - d.c)]

theorem radial_out_neg {s α β : ℝ} (hs : 0 < s) (h0 : 0 ≤ α) (hp : α ≤ Real.pi)
    (he : ‖(s : ℂ) * U α - d.c‖ = 1)
    (hl : -2 * Real.pi + α < β) (hr : β < -α) :
    1 < ‖(s : ℂ) * U β - d.c‖ := by
  have h := d.radial_out (β := -β) hs h0 hp he (by linarith) (by linarith)
  rwa [polar_neg_norm] at h

theorem radial_outH {s α β : ℝ} (hs : 0 < s) (h0 : 0 ≤ α) (hp : α ≤ Real.pi)
    (he : ‖(s : ℂ) * U α - d.c‖ = 1)
    (hl : d.φ + α - Real.pi < β) (hr : β < Real.pi + d.φ - α) :
    1 < ‖(s : ℂ) * U β + U d.φ * d.c‖ := by
  rw [polar_plus]
  exact d.radial_out hs h0 hp he (by linarith) (by linarith)

theorem w_eq : ‖(↑(1:ℝ) : ℂ) * U d.w - d.c‖ = 1 := by
  have hcos : Real.cos d.w = d.c / 2 :=
    Real.cos_arccos (by linarith [d.hc]) (by linarith [d.hc1])
  have hsq : ‖(↑(1:ℝ) : ℂ) * U d.w - d.c‖^2 = 1^2 := by
    rw [polar_sq, hcos]; ring
  nlinarith [norm_nonneg ((↑(1:ℝ) : ℂ) * U d.w - d.c)]

theorem unit_out {a : ℝ} (hl : d.w < a) (hr : a < 2 * Real.pi - d.w) :
    1 < ‖U a - d.c‖ := by
  simpa only [Complex.ofReal_one, one_mul] using d.radial_out zero_lt_one
    (Real.arccos_nonneg _) (Real.arccos_le_pi _) d.w_eq hl hr

theorem unit_out_neg {a : ℝ} (hl : -2 * Real.pi + d.w < a) (hr : a < -d.w) :
    1 < ‖U a - d.c‖ := by
  simpa only [Complex.ofReal_one, one_mul] using d.radial_out_neg zero_lt_one
    (Real.arccos_nonneg _) (Real.arccos_le_pi _) d.w_eq hl hr

theorem unit_outH {a : ℝ} (hl : d.φ + d.w - Real.pi < a)
    (hr : a < Real.pi + d.φ - d.w) : 1 < ‖U a + U d.φ * d.c‖ := by
  simpa only [Complex.ofReal_one, one_mul] using d.radial_outH zero_lt_one
    (Real.arccos_nonneg _) (Real.arccos_le_pi _) d.w_eq hl hr

theorem halfA {t : ℝ} (hl : d.φ - Real.pi/2 ≤ t)
    (hr : t ≤ d.θ - Real.pi/2) (g : Good d) : d.A (U t) := by
  apply d.takeA (norm_U _).le
  · unfold r
    rw [← U_add]
    exact d.notA (d.unit_out_neg (by linarith [g.tp, g.p0, g.wp])
      (by linarith [g.wp]))
  · exact d.notH (d.unit_outH (by linarith [g.wp])
      (by linarith [g.tp, g.p0, g.wp]))
end Raw

end M119
end
end

/-! ## The gap bounds and the small-angle interval -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

theorem good_of_ne3 (d : Raw) (ne : d.θ ≠ 2 * Real.pi / 3) : Good d := by
  have w0 : 0 < d.w := Real.arccos_pos.mpr (by linarith [d.hc1])
  have wp : d.w < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith [d.hc])
  have ht := d.ht
  have htp := d.htp
  have hp := d.hp
  have hpp := d.hpp
  have blocker : ∀ {t : ℝ}, 1 < ‖U t - d.c‖ → 1 < ‖U (t-d.θ) - d.c‖ →
      1 < ‖U t + U d.φ*d.c‖ → False := by
    intro t h h' h''
    rw [U_sub, mul_comm (U t)] at h'
    exact d.notH h'' (d.takeH (norm_U _).le (d.notA h) (d.notA h'))
  have p0 : 0 < d.φ := by
    by_contra! hd
    refine blocker (t := -(Real.pi/2)) (d.unit_out_neg ?_ ?_)
      (d.unit_out_neg ?_ ?_) (d.unit_outH ?_ ?_) <;> linarith
  have pt : d.φ < d.θ := by
    by_contra! hd
    refine blocker (t := Real.pi/2+d.θ) (d.unit_out ?_ ?_)
      (d.unit_out ?_ ?_) (d.unit_outH ?_ ?_) <;> linarith
  have t2 : d.θ ≤ 2*d.w := by
    by_contra! hd
    refine blocker (t := d.θ/2) (d.unit_out ?_ ?_)
      (d.unit_out_neg ?_ ?_) (d.unit_outH ?_ ?_) <;> linarith
  have b2 : d.B ≤ 2*d.w := by
    unfold Raw.B
    by_contra! hd
    refine blocker (t := (d.θ+Real.pi+d.φ)/2) (d.unit_out ?_ ?_)
      (d.unit_out ?_ ?_) (d.unit_outH ?_ ?_) <;> linarith
  have c2 : d.C ≤ 2*d.w := by
    unfold Raw.C
    by_contra! hd
    refine blocker (t := (d.φ-Real.pi)/2) (d.unit_out_neg ?_ ?_)
      (d.unit_out_neg ?_ ?_) (d.unit_outH ?_ ?_) <;> linarith
  have c1 : d.c < 1 := by
    by_contra! hd
    have eq := d.hc1.antisymm hd
    have e : d.w = Real.pi / 3 := by
      unfold Raw.w
      rw [eq, ← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)]
    unfold Raw.B at b2
    unfold Raw.C at c2
    exact ne (by linarith)
  exact ⟨c1,by linarith,p0,pt,t2,b2,c2,w0,wp,ne⟩

theorem noMiddle (d : Raw) (g : Good d) (lo : 2*d.w/3 < d.θ)
    (hi : d.θ < Real.pi - d.w) : False := by
  have p := g.p0
  have q := g.pt
  have wp := g.wp
  have w0 := g.w0
  have ht := d.ht
  have hv : max (max 0 (d.w-d.θ)) (d.φ+d.w-Real.pi+d.θ) <
      min (min d.θ (2*d.θ-d.w)) (Real.pi+d.φ-d.w-d.θ) := by
    simp only [max_lt_iff, lt_min_iff]
    repeat' apply And.intro
    all_goals linarith
  obtain ⟨t,hl,hr⟩ := exists_between hv
  simp only [max_lt_iff] at hl
  simp only [lt_min_iff] at hr
  rcases hl with ⟨⟨a,b⟩,c⟩
  rcases hr with ⟨⟨e,f⟩,k⟩
  have ha : d.A (U t) := by
    have hv := d.takeR (norm_U (d.θ+t)).le
      (d.notA (d.unit_out (by linarith) (by linarith)))
      (d.notH (d.unit_outH (by linarith) (by linarith)))
    rwa [U_add, show d.r (U d.θ * U t) = U t from d.rR (U t)] at hv
  apply d.noR' ha
  refine d.takeA ?_ ?_ ?_
  · rw [d.norm_r, norm_U]
  · unfold Raw.r
    rw [← U_add, ← U_add]
    exact d.notA (d.unit_out_neg (by linarith) (by linarith))
  · unfold Raw.r
    rw [← U_add]
    exact d.notH (d.unit_outH (by linarith) (by linarith))
end M119
end
end

/-! ## Bounded forward isometry orbits -/

section
open Complex Set Function
open scoped ComplexConjugate Real Topology
noncomputable section
namespace M119

private theorem th_circle_dense (a : Circle)
    (hn : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    DenseRange (fun n : ℕ => a ^ n) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let E := AddCircle.homeomorphCircle (T := (2 * Real.pi)) (by positivity)
  let p := E.symm a
  have hp : AddCircle.toCircle p = a := by
    rw [← AddCircle.homeomorphCircle_apply (by positivity)]
    exact E.apply_symm_apply a
  have ho : addOrderOf p = 0 := by
    by_contra h
    apply hn (addOrderOf p) (Nat.pos_of_ne_zero h)
    rw [← hp, ← AddCircle.toCircle_nsmul, addOrderOf_nsmul_eq_zero, AddCircle.toCircle_zero]
  have hd := AddCircle.denseRange_zsmul_iff.mpr ho
  rw [← denseRange_zpow_iff_pow]
  convert E.surjective.denseRange.comp hd E.continuous using 1
  funext n
  change a ^ n = E (n • p)
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul, hp]

private theorem th_iter (a o : ℂ) (n : ℕ) (z : ℂ) :
    (fun x => o + a * (x-o))^[n] z = o + a^n * (z-o) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    ring

theorem third_affine (K : ℂ → Prop) (a b : ℂ) (ha : ‖a‖ = 1)
    (hk : ∀ {z : ℂ}, K z → K (a*z+b)) (hb : ∀ {z : ℂ}, K z → ‖z‖ ≤ 1)
    (h0 : ¬ K 0) (hn : ∀ n : ℕ, 0 < n → K ((fun z => a*z+b)^[n] 0)) :
    ∃ o : ℂ, o ≠ 0 ∧ a*o+b=o ∧ ∀ z : ℂ, K z → ‖o‖ + ‖z-o‖ ≤ 1 := by
  have hnz : b ≠ 0 := by
    have h := hn 1 (by decide)
    simp at h
    exact fun he => h0 (he ▸ h)
  have hane : a ≠ 1 := by
    intro he
    have hi (n : ℕ) : (fun z => a*z+b)^[n] 0 = (n : ℂ)*b := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih, he, Nat.cast_succ]
          ring
    obtain ⟨n, hn'⟩ := exists_nat_gt (1 / ‖b‖)
    have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hnz
    have hnp : 0 < n := by
      have : 0 < (n : ℝ) := lt_trans (by positivity) hn'
      exact_mod_cast this
    have hh := hb (hn n hnp)
    rw [hi, norm_mul, Complex.norm_natCast] at hh
    have hlt : 1 < (n : ℝ) * ‖b‖ := (div_lt_iff₀ hbn).mp hn'
    linarith
  let o := b / (1-a)
  have hone : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hane)
  have ho : o ≠ 0 := div_ne_zero hnz hone
  have hfix : a*o+b=o := by
    dsimp [o]
    field_simp
    <;> ring
  have hfun : (fun z => a*z+b) = (fun z => o + a*(z-o)) := by
    funext z
    linear_combination hfix
  let A : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩
  have hpow (n : ℕ) (hn' : 0 < n) : A ^ n ≠ 1 := by
    intro he
    have hae := congrArg (fun z : Circle => (z : ℂ)) he
    change a ^ n = 1 at hae
    have hz := hn n hn'
    rw [hfun, th_iter, hae] at hz
    simp at hz
    exact h0 hz
  have hd := th_circle_dense A hpow
  refine ⟨o, ho, hfix, ?_⟩
  intro z hz
  have hm (n : ℕ) : K ((fun x => a*x+b)^[n] z) := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply']; exact hk ih
  have hbound (v : Circle) : ‖o + (v : ℂ)*(z-o)‖ ≤ 1 := by
    have hc : IsClosed {v : Circle | ‖o + (v : ℂ)*(z-o)‖ ≤ (1 : ℝ)} :=
      isClosed_le (by fun_prop) continuous_const
    apply (closure_minimal _ hc) (hd v)
    rintro _ ⟨n, rfl⟩
    have hp := hb (hm n)
    change ‖o + ((A ^ n : Circle) : ℂ)*(z-o)‖ ≤ 1
    rw [Circle.coe_pow]
    change ‖o + a ^ n * (z-o)‖ ≤ 1
    simpa only [hfun, th_iter] using hp
  by_cases hzo : z-o=0
  · simpa [hzo] using hbound 1
  · let u := o / (‖o‖ : ℂ)
    let v := (z-o) / (‖z-o‖ : ℂ)
    have hun : ‖u‖ = 1 := by simp [u, norm_div, norm_ne_zero_iff.mpr ho]
    have hvn : ‖v‖ = 1 := by simp [v, norm_div, norm_ne_zero_iff.mpr hzo]
    let w : Circle := ⟨u/v, mem_sphere_zero_iff_norm.mpr (by rw [norm_div, hun, hvn, div_one])⟩
    have hvne : v ≠ 0 := by intro he; rw [he, norm_zero] at hvn; norm_num at hvn
    have h1 : (w : ℂ)*(z-o) = u * (‖z-o‖ : ℂ) := by
      change u/((z-o)/(‖z-o‖:ℂ))*(z-o) = _
      have hzz : (‖z-o‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hzo)
      field_simp <;> ring
    have h2 : o + (w : ℂ)*(z-o) = u * ((‖o‖ + ‖z-o‖ : ℝ) : ℂ) := by
      rw [h1, Complex.ofReal_add, mul_add]
      have hu0 : u * (‖o‖ : ℂ) = o := by
        change o / (‖o‖ : ℂ) * (‖o‖ : ℂ) = o
        exact div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr ho))
      rw [hu0]
    have h := hbound w
    rw [h2, norm_mul, hun, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    exact h

end M119
end

/-! ## Exclusion of rotations of order three -/

section
open Complex Function Set
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private theorem th_tangent (o z : ℂ) (ho : o ≠ 0) (hz : ‖z‖=1)
    (h : ‖o‖ + ‖z-o‖ ≤ 1) : z = o / (‖o‖ : ℂ) := by
  have he : ‖o + (z-o)‖ = ‖o‖ + ‖z-o‖ := by
    have htri := norm_add_le o (z-o)
    have hs : o + (z-o) = z := by abel
    rw [hs,hz]
    exact le_antisymm (by simpa only [hs,hz] using htri) h
  have hs := norm_add_eq_iff_real.mp he
  have hsum : ‖z-o‖ + ‖o‖ = 1 := by
    rw [show o+(z-o)=z by abel, hz] at he
    linarith
  rw [eq_div_iff (by exact_mod_cast (norm_ne_zero_iff.mpr ho))] 
  rw [Complex.real_smul, Complex.real_smul] at hs
  have hsum' : (‖z-o‖ : ℂ) + ‖o‖ = 1 := by exact_mod_cast hsum
  linear_combination -hs + o*hsum'

theorem noThird (d : Raw) (ht : d.θ = 2 * Real.pi / 3) : False := by
  have hu : U d.θ ^ 3 = 1 := by
    rw [pow_succ, pow_two, ← U_add, ← U_add]
    have he : d.θ + d.θ + d.θ = 2 * Real.pi := by rw [ht]; ring
    rw [he]
    have hp : U (2 * Real.pi) = U (Real.pi + Real.pi) := by congr 1; ring
    rw [hp, U_add, U_pi]
    norm_num
  have h3 (z : ℂ) : d.R (d.R (d.R z)) = z := by
    change U d.θ * (U d.θ * (U d.θ * z)) = z
    linear_combination z*hu
  have hz : ¬ d.A 0 := by
    intro ha
    exact (d.noR ha) (by simpa [Raw.R] using ha)
  have hc : d.A (d.c : ℂ) := by
    simpa [Raw.r,Raw.h,rev,hz] using d.cover (z:=0) (by norm_num)
  let G : ℂ → ℂ := fun z => d.h (d.R (d.R z))
  have hG0 : G 0 = (d.c : ℂ) := by simp [G,Raw.h,Raw.R,rev]
  have hG {z : ℂ} (hp : d.A z) : d.A (G z) := by
    apply d.takeH (by simpa using d.inside hp)
    · intro hh
      apply d.noR hh
      simpa [h3] using hp
    · simpa using (d.noR hp)
  let a : ℂ := rev d.flip (U (-d.φ) * (U d.θ)^2)
  have ha : ‖a‖ = 1 := by simp [a,norm_mul,norm_pow,norm_U]
  have hGa (z : ℂ) : G z = a * rev d.flip z + d.c := by
    cases h : d.flip <;> simp [G,a,Raw.R,Raw.h,rev,h,pow_two,map_mul] <;> ring
  let p := a * rev d.flip a
  let q := a * (d.c : ℂ) + d.c
  have hp : ‖p‖ = 1 := by simp [p,norm_mul,ha]
  have hGa2 (z : ℂ) : G (G z) = p*z+q := by
    rw [hGa, hGa]
    cases h : d.flip <;> simp [p,q,rev,h,map_add,map_mul] <;> ring
  have hkG (n : ℕ) (hn : 0 < n) : d.A (G^[n] 0) := by
    induction n with
    | zero => omega
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        by_cases he : n=0
        · subst n; simpa [hG0] using hc
        · exact hG (ih (by omega))
  have hk (n : ℕ) (hn : 0 < n) : d.A ((fun z => p*z+q)^[n] 0) := by
    have hf : (fun z => p*z+q) = G^[2] := by
      funext z
      simpa [Function.iterate_succ_apply'] using (hGa2 z).symm
    rw [hf, ← Function.iterate_mul]
    exact hkG _ (by omega)
  obtain ⟨o, ho, hfix, hball⟩ := third_affine d.A p q hp
    (fun {z} hz => hGa2 z ▸ hG (hG hz)) (fun {_} hz => d.inside hz) hz hk
  have hp' : p ≠ 1 := by
    intro he
    have hq : q=0 := by rw [he, one_mul] at hfix; linear_combination hfix
    exact hz (by simpa [hq] using hk 1 (by decide))
  have hGfix : G o = o := by
    have h1 : p * G o + q = G o := calc
      _ = G (G (G o)) := (hGa2 _).symm
      _ = G (p*o+q) := congrArg G (hGa2 o)
      _ = G o := by rw [hfix]
    have hm : (p-1)*(G o-o)=0 := by linear_combination h1-hfix
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hp'))
  have hGall (z : ℂ) : ‖G z-o‖ = ‖z-o‖ := by
    calc
      ‖G z-o‖ = ‖G z-G o‖ := by rw [hGfix]
      _ = ‖z-o‖ := by
        rw [hGa z, hGa o]
        have he : a * rev d.flip z + (d.c : ℂ) - (a * rev d.flip o + d.c) =
            a * rev d.flip (z-o) := by
          rw [rev_sub]
          ring
        rw [he,norm_mul,ha,one_mul,norm_rev]
  have hcu (z : ℂ) : (d.R z)^3 = z^3 := by
    change (U d.θ*z)^3 = z^3
    rw [mul_pow,hu,one_mul]
  have hcur (z : ℂ) : (d.r z)^3 = z^3 := by
    have he := hcu (d.r z)
    rwa [d.Rr,eq_comm] at he
  have hh (z : ℂ) (hn : ‖z‖=1) : z^3 = (o / (‖o‖ : ℂ))^3 := by
    rcases d.cover hn.le with h | h | h
    · rw [th_tangent o z ho hn (hball z h)]
    · have ht' := th_tangent o (d.r z) ho (by simpa using hn) (hball _ h)
      rw [← hcur z, ht']
    · have hr : G (d.R z) = d.h z := by simp [G,h3]
      have hb' : ‖o‖ + ‖d.R z-o‖ ≤ 1 := by
        have hh' := hball (G (d.R z)) (hr.symm ▸ h)
        simpa only [hGall] using hh' 
      have ht' := th_tangent o (d.R z) ho (by simpa using hn) hb'
      rw [← hcu z, ht']
  have hpos := hh 1 (by norm_num)
  have hneg := hh (-1) (by norm_num)
  rw [← hpos] at hneg
  norm_num at hneg

end M119
end

/-! ## Exclusion of tiny angles -/

section
open Complex Set
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private theorem tiny_out (d : Raw) (x : ℂ) (hx : ‖x‖=1) (hp : x.re < 0) :
    1 < ‖x - d.c‖ := by
  have hs (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h := hs x
  rw [hx] at h
  have hh := hs (x-(d.c:ℂ))
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hh
  have hz := mul_neg_of_neg_of_pos hp d.hc
  nlinarith [norm_nonneg (x-(d.c:ℂ)), sq_nonneg d.c]

theorem noTiny (d : Raw) (g : Good d) (ht : d.θ ≤ 2*d.w/3) : False := by
  let a := d.θ/2
  let F : ℝ → ℝ := fun r => ‖(d.c : ℂ) + (r : ℂ)*U a‖
  have hF0 : F 0 < 1 := by simpa [F,abs_of_pos d.hc] using g.c1
  have hF3 : 1 ≤ F 3 := by
    have he := norm_sub_le ((d.c:ℂ)+(3:ℂ)*U a) (d.c:ℂ)
    rw [add_sub_cancel_left, norm_mul, norm_U, mul_one, Complex.norm_ofNat,
      Complex.norm_of_nonneg d.hc.le] at he
    dsimp [F]
    linarith [g.c1]
  obtain ⟨s, hs, hs1⟩ := (intermediate_value_Icc (by norm_num : (0:ℝ)≤3)
    (by unfold F; fun_prop : ContinuousOn F (Icc 0 3))) ⟨hF0.le,hF3⟩
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro he
    rw [← he] at hs1
    exact hF0.ne hs1
  let x (t : ℝ) : ℂ := U (Real.pi+d.φ)*((d.c:ℂ)+(s:ℂ)*U t)
  have hxn : ‖x a‖ = 1 := by simpa [x,norm_mul,F] using hs1
  have hxm : ‖x (-a)‖ = 1 := by
    have he : (d.c:ℂ)+(s:ℂ)*U (-a) = conj ((d.c:ℂ)+(s:ℂ)*U a) := by simp
    change ‖U (Real.pi+d.φ)*((d.c:ℂ)+(s:ℂ)*U (-a))‖=1
    rw [norm_mul,norm_U,one_mul,he,Complex.norm_conj]
    exact hs1
  have hcos {t : ℝ} (htl : -d.θ/2 ≤ t) (htr : t ≤ d.θ/2)
      {v : ℝ} (hv : v=0 ∨ v= -d.θ) :
      Real.cos (Real.pi+d.φ+v) < 0 ∧ Real.cos (Real.pi+d.φ+v+t) < 0 := by
    have h1 : 3*d.θ/2 < Real.pi/2 := by linarith [g.wp]
    have hc : ∀ b : ℝ, -(Real.pi/2)<b → b<Real.pi/2 → Real.cos (Real.pi+b)<0 := by
      intro b hbl hbr
      rw [Real.cos_add,Real.cos_pi,Real.sin_pi]
      have hh := Real.cos_pos_of_mem_Ioo ⟨hbl,hbr⟩
      linarith
    rcases hv with rfl | rfl <;> constructor
    · convert hc (d.φ+0) (by linarith [g.p0,d.ht]) (by linarith [g.pt,d.ht]) using 2 <;> ring
    · convert hc (d.φ+0+t) (by linarith [g.p0,d.ht]) (by linarith [g.pt,d.ht]) using 2 <;> ring
    · convert hc (d.φ-d.θ) (by linarith [g.p0,d.ht]) (by linarith [g.pt,d.ht]) using 2 <;> ring
    · convert hc (d.φ-d.θ+t) (by linarith [g.p0,d.ht]) (by linarith [g.pt,d.ht]) using 2 <;> ring
  have hr {t v : ℝ} (htl : -d.θ/2 ≤ t) (htr : t ≤ d.θ/2)
      (hv : v=0 ∨ v= -d.θ) : (U v*x t).re < 0 := by
    have he : U v*x t =
        (d.c:ℂ)*U (Real.pi+d.φ+v)+(s:ℂ)*U (Real.pi+d.φ+v+t) := by
      simp only [x,U_add]
      ring
    rw [he]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,U_re]
    obtain ⟨hl,hr⟩ := hcos htl htr hv
    exact add_neg (mul_neg_of_pos_of_neg d.hc hl) (mul_neg_of_pos_of_neg hs0 hr)
  have hy (t : ℝ) (htl : -d.θ/2≤t) (htr : t≤d.θ/2) (hn : ‖x t‖=1) :
      d.A (d.h (x t)) := by
    apply d.takeH hn.le
    · apply d.notA (tiny_out d _ hn _)
      simpa using hr htl htr (Or.inl rfl : (0:ℝ)=0 ∨ (0:ℝ)= -d.θ)
    · intro ha
      exact (d.lens ha).not_gt (tiny_out d _ (by simpa using hn) (hr htl htr (Or.inr rfl)))
  have hy1 := hy a (by dsimp [a]; linarith [d.ht]) (by rfl) hxn
  have hy2 := hy (-a) (by dsimp [a]; linarith [d.ht]) (by dsimp [a]; linarith [d.ht]) hxm
  have hh (t : ℝ) : d.h (x t) = -(s:ℂ)*rev d.flip (U t) := by
    have he : U (-d.φ)*(U (Real.pi+d.φ)*((d.c:ℂ)+(s:ℂ)*U t)) =
        -((d.c:ℂ)+(s:ℂ)*U t) := by
      rw [U_add,U_pi]
      ring_nf
      have hp := U_neg_mul d.φ
      linear_combination (-((d.c:ℂ)+(s:ℂ)*U t))*hp
    simp only [Raw.h,x,he]
    cases h : d.flip <;> simp [h,rev,map_mul] <;> ring
  have ha : d.θ+(-a)=a := by dsimp [a]; ring
  have hb : d.θ + -(-a) = a+d.θ := by ring
  cases h : d.flip
  · apply d.noR hy2
    convert hy1 using 1
    simp only [Raw.R,hh,h,rev_false]
    rw [← show U d.θ * U (-a) = U a by rw [← U_add,ha]]
    ring
  · apply d.noR hy1
    convert hy2 using 1
    simp only [Raw.R,hh,h,rev_true,conj_U,neg_neg]
    rw [← show U d.θ * U (-a) = U a by rw [← U_add,ha]]
    ring

end M119
end

/-! ## Two secondary-circle tests, in projection form -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

theorem mulU_norm (a : ℝ) (z : ℂ) : ‖U a * z‖ = ‖z‖ := by simp
theorem U_offset (a t : ℝ) : (U (-t) * U a).re = Real.cos (a - t) := by
  rw [← U_add, U_re, show -t + a = a-t by ring]

theorem shifted_sq (t c : ℝ) (z : ℂ) :
    ‖U t + c * z‖^2 = 1 + c^2*‖z‖^2 + 2*c*(U (-t)*z).re := by
  rw [add_comm (U t), Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    norm_U, conj_U, show (c : ℂ) * z * U (-t) = c * (U (-t)*z) by ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem shifted_gt {t c : ℝ} {z : ℂ} (hc : 0 < c) (hp : 0 < (U (-t)*z).re) :
    1 < ‖U t + c*z‖ := by
  have hs : 1 < ‖U t + c*z‖^2 := by
    rw [shifted_sq]
    have h1 : 0 < 2*c*(U (-t)*z).re := by positivity
    linarith [mul_nonneg (sq_nonneg c) (sq_nonneg ‖z‖)]
  nlinarith [norm_nonneg (U t + c*z)]

theorem U_diff_sq (a : ℝ) : ‖U a - 1‖^2 = 4 * Real.sin (a/2)^2 := by
  have e : Real.cos a = 1 - 2 * Real.sin (a/2)^2 := by
    simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
      using Real.cos_two_mul_eq_one_sub (a/2)
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, norm_U]
  simp [e]
  <;> ring

theorem U_shift_sin (t a c : ℝ) :
    ‖U t + c*(U a-1)‖^2 =
      1 + 4*c*Real.sin (a/2)*(Real.sin (t-a/2)+c*Real.sin (a/2)) := by
  have he : (U (-t) * (U a - 1)).re = 2 * Real.sin (t-a/2)*Real.sin (a/2) := by
    rw [mul_sub, Complex.sub_re, U_offset, mul_one, U_re, Real.cos_neg,
      show a - t = -(t-a) by ring, Real.cos_neg, Real.cos_sub_cos,
      show (t-a+t)/2 = t-a/2 by ring, show (t-a-t)/2 = -(a/2) by ring, Real.sin_neg]
    ring
  rw [shifted_sq, U_diff_sq, he]
  ring

private theorem unitChange (x y : ℂ) (a : ℝ) (e : x = U a*y) : ‖x‖ = ‖y‖ := by
  rw [e, mulU_norm]

theorem forwardCore (d : Raw) (g : Good d) (hB : d.B < d.θ) {t : ℝ}
    (hlo : d.θ - d.φ/2 - Real.pi/2 < t) (hhi : t < Real.pi)
    (ht : 0 < Real.sin (t-d.θ/2) + d.c * Real.sin (d.θ/2)) :
    ¬ d.A (U (if d.flip then -t else t)) := by
  intro ha
  let x := U (if d.flip then -t else t)
  let z := d.r (d.H x)
  have hz : z = U (-d.θ) * (U d.φ * (U t - d.c)) := by
    have he : rev d.flip x = U t := by cases e : d.flip <;> simp [x,e]
    exact congrArg (fun y => U (-d.θ) * (U d.φ * (y-d.c))) he
  have zD : ‖z‖ ≤ 1 := by unfold z; rw [d.norm_r]; exact d.H_in ha
  have zA : ¬d.A z := fun hh => d.noRH hh ha (d.Rr (d.H x))
  have zH : 1 < ‖z + U d.φ * d.c‖ := by
    rw [unitChange _ (U t + d.c*(U d.θ-1)) (d.φ-d.θ)]
    · have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < d.θ/2 by linarith [d.ht])
        (show d.θ/2 < Real.pi by linarith [g.tp,d.ht])
      have hq : 1 < ‖U t + d.c*(U d.θ-1)‖^2 := by
        rw [U_shift_sin]
        have := d.hc
        exact lt_add_of_pos_right _ (by positivity)
      nlinarith [norm_nonneg (U t + d.c*(U d.θ-1))]
    · rw [hz, U_sub]
      linear_combination -U d.φ * d.c * U_neg_mul d.θ
  have zR : 1 < ‖z - U d.θ * d.c‖ := by
    rw [unitChange _ (U t+d.c*(-(1+U (2*d.θ-d.φ)))) (d.φ-d.θ)]
    · apply shifted_gt d.hc
      rw [mul_neg, neg_re, mul_add, mul_one, add_re, U_re, Real.cos_neg, U_offset,
        show 2*d.θ-d.φ-t = -(t-(2*d.θ-d.φ)) by ring, Real.cos_neg,
        Real.cos_add_cos, show (t+(t-(2*d.θ-d.φ)))/2 = t-(d.θ-d.φ/2) by ring,
        show (t-(t-(2*d.θ-d.φ)))/2 = d.θ-d.φ/2 by ring]
      unfold Raw.B at hB
      have hc := Real.cos_pos_of_mem_Ioo
        (show t-(d.θ-d.φ/2) ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
          ⟨by linarith,by linarith⟩)
      have hd := Real.cos_neg_of_pi_div_two_lt_of_lt
        (show Real.pi/2 < d.θ-d.φ/2 by linarith)
        (by linarith [g.tp,g.p0,Real.pi_pos])
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hd)
    · have he : U (d.φ-d.θ) * U (2*d.θ-d.φ) = U d.θ := by
        rw [← U_add, show d.φ-d.θ+(2*d.θ-d.φ)=d.θ by ring]
      rw [hz, ← he]
      rw [U_sub d.φ d.θ]
      ring
  exact zA (d.forceA zD zR zH)

theorem forwardPositive (d : Raw) (g : Good d) (hB : d.B < d.θ) {t : ℝ}
    (hlo : d.θ / 2 ≤ t) (hhi : t < Real.pi) (_ht : 0 < t) :
    ¬ d.A (U (if d.flip then -t else t)) := by
  apply forwardCore d g hB (by linarith [g.tp,g.p0]) hhi
  exact add_pos_of_nonneg_of_pos
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [d.ht]))
    (mul_pos d.hc (Real.sin_pos_of_pos_of_lt_pi (by linarith [d.ht]) (by linarith [g.tp,d.ht])))

theorem backwardPositive (d : Raw) (g : Good d) (hC : d.θ < d.C) :
    ¬ d.A (d.c + U d.θ) := by
  intro h
  let u := (d.c : ℂ) + U d.θ
  have hD : ‖d.r u‖ ≤ 1 := by rw [d.norm_r]; exact d.inside h
  apply d.noR' h
  refine d.takeA hD (d.notR ?_) (d.notH ?_)
  · have he : U (-d.θ) * (U d.θ - d.c * (U (2*d.θ)-1)) =
        d.r u - U d.θ*d.c := by
      rw [two_mul, U_add]
      unfold Raw.r u
      linear_combination -U d.θ * d.c * U_neg_mul d.θ
    rw [← he, mulU_norm, sub_eq_add_neg, ← neg_mul, ← ofReal_neg]
    have hs := Real.sin_pos_of_pos_of_lt_pi d.ht g.tp
    have hq : 1 < ‖U d.θ + ((-d.c : ℝ) : ℂ)*(U (2*d.θ)-1)‖^2 := by
      rw [U_shift_sin, show 2*d.θ/2=d.θ by ring, sub_self, Real.sin_zero]
      have := d.hc
      nlinarith [show 0 < d.c^2*Real.sin d.θ^2 by positivity]
    nlinarith [norm_nonneg (U d.θ + ((-d.c : ℝ) : ℂ)*(U (2*d.θ)-1))]
  · have he : d.r u + U d.φ*d.c = U 0 + d.c*(U (-d.θ)+U d.φ) := by
      unfold Raw.r u
      rw [mul_add, U_neg_mul,U_zero]
      ring
    rw [he]
    apply shifted_gt d.hc
    unfold Raw.C at hC
    have ht := Real.cos_lt_cos_of_nonneg_of_le_pi g.p0.le
      (show Real.pi-d.θ ≤ Real.pi by linarith [d.ht]) (by linarith)
    rw [Real.cos_pi_sub] at ht
    simp only [neg_zero,U_zero,one_mul,add_re,U_re,Real.cos_neg]
    linarith

end M119
end
end

/-! ## Swapping copies, and the strictly extremal gaps -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119.Raw
variable (d : Raw)

theorem rev_conj (b : Bool) (z : ℂ) : conj (rev b z) = rev b (conj z) := by
  cases b <;> simp

theorem mirrorH (z : ℂ) :
    conj (U (d.θ-d.φ)*(rev d.flip z-d.c)) = d.r (d.H (conj z)) := by
  rw [map_mul, map_sub, conj_U, rev_conj, conj_ofReal, r, H, ← mul_assoc, ← U_add,
    show -(d.θ-d.φ) = -d.θ+d.φ by ring]

theorem mirrorh (z : ℂ) :
    conj ((d.c : ℂ) + rev d.flip (U (-(d.θ-d.φ))*z)) = d.h (d.R (conj z)) := by
  rw [map_add, conj_ofReal, rev_conj, map_mul, conj_U, neg_neg, h, R, ← mul_assoc, ← U_add,
    show -d.φ + d.θ = d.θ-d.φ by ring]

def mirror (g : Good d) : Raw where
  A z := d.A (conj z)
  c := d.c
  θ := d.θ
  φ := d.θ-d.φ
  flip := d.flip
  hc := d.hc
  hc1 := d.hc1
  ht := d.ht
  htp := d.htp
  hp := by linarith [Real.pi_pos,g.pt]
  hpp := by linarith [g.tp,g.p0]
  inside := by intro z hz; simpa using d.inside hz
  lens := by
    intro z hz
    rw [← Complex.norm_conj (z-d.c), map_sub, conj_ofReal]
    exact d.lens hz
  noR := by
    intro z hz h'
    rw [map_mul, conj_U] at h'
    exact d.noR' hz h'
  noH := by
    intro z hz h'
    rw [d.mirrorH] at h'
    exact d.noRH h' hz (d.Rr _)
  noRH := by
    intro x y hx hy he
    have e := congrArg (fun w => conj w) he
    change conj (U d.θ*x) = conj (U (d.θ-d.φ)*(rev d.flip y-d.c)) at e
    rw [d.mirrorH, map_mul, conj_U] at e
    have e' : d.r (conj x) = d.r (d.H (conj y)) := e
    have h := congrArg d.R e'
    rw [d.Rr, d.Rr] at h
    rw [h] at hx
    exact d.noH hy hx
  cover := by
    intro z hz
    have h := d.cover (z := d.R (conj z)) (by rwa [norm_R, Complex.norm_conj])
    rw [show U (-d.θ)*d.R (conj z)=conj z from d.rR _] at h
    rw [d.mirrorh, map_mul, conj_U, neg_neg]
    exact h.imp_left id |>.elim (fun h1 => Or.inr (Or.inl h1))
      (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))

theorem mirrorB (g : Good d) : (d.mirror g).B = d.C := by
  change Real.pi + (d.θ-d.φ) - d.θ = Real.pi-d.φ
  ring

theorem mirrorC (g : Good d) : (d.mirror g).C = d.B := by
  change Real.pi - (d.θ-d.φ) = Real.pi+d.φ-d.θ
  ring

theorem mirrorGood (g : Good d) : Good (d.mirror g) where
  c1 := g.c1
  tp := g.tp
  p0 := sub_pos.mpr g.pt
  pt := sub_lt_self _ g.p0
  t2 := g.t2
  b2 := by rw [mirrorB]; exact g.c2
  c2 := by rw [mirrorC]; exact g.b2
  w0 := g.w0
  wp := g.wp
  ne3 := g.ne3

theorem notBackward (g : Good d) (hB : d.θ < d.B) (hC : d.θ < d.C)
    (hw : d.w < d.θ) : ¬d.A (U (d.φ-d.θ)) := by
  intro h
  have hp : ¬d.A (U d.φ) := by
    intro hh
    apply d.noR' hh
    rwa [r, mul_comm, ← U_sub]
  have he : ¬d.A (U (d.θ+d.φ)) := by
    unfold C at hC
    exact d.notA (d.unit_out (by linarith [g.p0]) (by linarith [g.wp, Real.pi_pos]))
  have hr : ¬d.A (d.r (U (d.θ+d.φ))) := by
    rw [U_add, show d.r (U d.θ * U d.φ) = U d.φ from d.rR _]
    exact hp
  have ha := d.takeH (norm_U _).le he hr
  rw [Raw.h, ← U_add, show -d.φ + (d.θ+d.φ) = d.θ by ring] at ha
  cases e : d.flip
  · rw [e,rev_false] at ha
    exact backwardPositive d g hC ha
  · rw [e,rev_true] at ha
    apply backwardPositive (d.mirror g) (d.mirrorGood g) (by rw [mirrorC];exact hB)
    change d.A (conj (d.c + U d.θ))
    rwa [map_add,conj_ofReal]

theorem notMin (g : Good d) (hB : d.θ < d.B) (hC : d.θ < d.C)
    (hw : d.w < d.θ) : False := by
  have h := d.takeA (norm_U d.φ).le
    (by rw [r,mul_comm,← U_sub];exact d.notBackward g hB hC hw)
    (d.notH (d.unit_outH (by linarith [g.wp,Real.pi_pos]) (by linarith [g.wp,Real.pi_pos])))
  apply (d.mirror g).notBackward (d.mirrorGood g) (by rw [mirrorB]; exact hC)
    (by rw [mirrorC]; exact hB) hw
  change d.A (conj (U (d.θ-d.φ-d.θ)))
  rwa [conj_U,show -(d.θ-d.φ-d.θ)=d.φ by ring]

theorem notMax (g : Good d) (hB : d.B < d.θ) (hC : d.C < d.θ) : False := by
  have hv := forwardPositive d g hB (t:=d.θ/2) le_rfl
    (by linarith [g.tp,d.ht]) (by linarith [d.ht])
  have hw := forwardPositive (d.mirror g) (d.mirrorGood g) (by rw [mirrorB]; exact hC)
    (t:=d.θ/2) le_rfl (by linarith [g.tp,d.ht]) (by linarith [d.ht])
  change ¬d.A (conj (U (if d.flip then -(d.θ/2) else d.θ/2))) at hw
  have hh := d.notH (d.unit_outH (a:=d.θ/2)
    (by linarith [g.tp,g.pt,g.wp]) (by linarith [g.wp,g.p0,g.tp]))
  have hr' : d.A (U (d.θ/2)) ∨ d.A (U (-(d.θ/2))) := by
    rw [show -(d.θ/2) = -d.θ + d.θ/2 by ring,U_add]
    exact (d.cover (norm_U (d.θ/2)).le).elim Or.inl (fun h => Or.inr (h.resolve_right hh))
  cases e : d.flip <;> simp [e] at hv hw <;> tauto

end M119.Raw
end
end

/-! ## Orientation reversing: large tie -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private theorem rev_unorm (t : ℝ) : ‖U t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

private theorem rev_uadd (s t : ℝ) : U (s+t) = U s * U t := by
  unfold U
  push_cast
  rw [add_mul, Complex.exp_add]

private theorem rev_uconj (t : ℝ) : U (-t) = conj (U t) := by
  apply Complex.ext
  · change (Complex.exp (((-t : ℝ) : ℂ)*I)).re = (U t).re
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact (Complex.exp_ofReal_mul_I_re t).symm
  · change (Complex.exp (((-t : ℝ) : ℂ)*I)).im = -(U t).im
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, U, Complex.exp_ofReal_mul_I_im]

theorem tie_rev_forms (d : Raw) (hs : d.flip = true) (he : d.θ = d.B) :
    (∀ z : ℂ, d.H z = (U d.θ)^2 * ((d.c : ℂ) - conj z)) ∧
    (∀ z : ℂ, d.h z = (d.c : ℂ) - (U d.θ)^2 * conj z) ∧
    U (-d.θ) = conj (U d.θ) := by
  have hphi : d.φ = 2*d.θ - Real.pi := by
    change d.θ = Real.pi + d.φ - d.θ at he
    linarith
  have hp : U (-Real.pi) = -1 := by
    apply Complex.ext <;>
      simp [U, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg]
  have hU : U d.φ = -(U d.θ)^2 := by
    rw [hphi, show 2*d.θ - Real.pi = (d.θ+d.θ) + (-Real.pi) by ring,
      rev_uadd, rev_uadd, hp]
    ring
  refine ⟨?_, ?_, rev_uconj _⟩
  · intro z
    change U d.φ * (rev d.flip z - (d.c : ℂ)) = _
    rw [hU, hs]
    simp [rev]
    ring
  · intro z
    change (d.c : ℂ) + rev d.flip (U (-d.φ)*z) = _
    rw [rev_uconj, hU, hs]
    simp [rev]
    ring

private theorem outside_unit (x w : ℂ) (hx : ‖x‖ = 1)
    (hw : w ≠ 0) (hd : (x * conj w).re ≤ 0) : 1 < ‖x - w‖ := by
  have hp : 0 < Complex.normSq w :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hw))
  have hh := Complex.normSq_sub x w
  rw [← Complex.sq_norm x, hx, one_pow, ← Complex.sq_norm (x-w)] at hh
  by_contra! hn
  nlinarith [norm_nonneg (x-w)]

theorem reversing_tie_high (d : Raw) (g : Good d) (hs : d.flip = true)
    (he : d.θ = d.B) (ht : 2 * Real.pi / 3 < d.θ) : False := by
  obtain ⟨HH, hh, hr⟩ := tie_rev_forms d hs he
  let u : ℂ := U d.θ
  let v : ℂ := conj u
  let c : ℂ := d.c
  let J : ℂ → ℂ := fun z => c-conj z
  let x : ℂ := -I*u
  let y : ℂ := J (u * J x)
  have hcc : conj c = c := by simp [c]
  have hc : c ≠ 0 := by change ((d.c : ℝ) : ℂ) ≠ 0; exact_mod_cast d.hc.ne'
  have hnu : ‖u‖ = 1 := rev_unorm _
  have hnv : ‖v‖ = 1 := by dsimp [v]; rw [Complex.norm_conj, hnu]
  have huv : u*v = 1 := by
    change u*conj u = 1
    rw [Complex.mul_conj, ← Complex.sq_norm, hnu]
    norm_num
  have hsine : 0 < u.im := by
    dsimp [u, U]
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi d.ht g.tp
  have hcos : u.re < -1/2 := by
    dsimp [u, U]
    rw [Complex.exp_ofReal_mul_I_re]
    have hval : Real.cos (2 * Real.pi / 3) = -1/2 := by
      rw [show (2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three] <;> ring
    rw [← hval]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) d.htp ht
  have hx : ‖x‖ = 1 := by simp [x, Complex.norm_mul, hnu]
  have hloss : u.im * (1 + 2*u.re) < 0 := mul_neg_of_pos_of_neg hsine (by linarith)
  have hw1 : (x * conj (c*u)).re = 0 := by
    change ((-I*u) * conj (c*u)).re = 0
    rw [map_mul, hcc]
    change ((-I*u) * (c*v)).re = 0
    rw [show (-I*u)*(c*v) = (-I*c)*(u*v) by ring, huv]
    simp [c, Complex.mul_re]
  have hw2 : (x * conj (c*u^2)).re = -(d.c*u.im) := by
    change ((-I*u)*conj (c*u^2)).re = _
    rw [map_mul, map_pow, hcc]
    change ((-I*u)*(c*v^2)).re = _
    rw [show (-I*u)*(c*v^2) = (-I*c*v)*(u*v) by ring, huv]
    simp [c, v, Complex.mul_re, Complex.mul_im] <;> ring
  have hw3 : (x * conj (c*(1-u^3))).re = d.c * (u.im*(1+2*u.re)) := by
    change ((-I*u)*conj (c*(1-u^3))).re = _
    rw [map_mul, map_sub, map_one, map_pow, hcc]
    change ((-I*u)*(c*(1-v^3))).re = _
    rw [show (-I*u)*(c*(1-v^3)) = -I*c*u + I*c*v^2*(u*v) by ring, huv, pow_two]
    simp [c, v, Complex.mul_re, Complex.mul_im]
    ring
  have hw4 : (x * conj (c*(1-u+v))).re = d.c * (u.im*(1+2*u.re)) := by
    change ((-I*u)*conj (c*(1-u+v))).re = _
    rw [map_mul, map_add, map_sub, map_one, hcc]
    change ((-I*u)*(c*(1-v+conj (conj u)))).re = _
    rw [Complex.conj_conj]
    rw [show (-I*u)*(c*(1-v+u)) = -I*c*u + I*c*(u*v) - I*c*u*u by ring, huv]
    simp [c, Complex.mul_re, Complex.mul_im]
    ring
  have hd2 : (x * conj (c*u^2)).re < 0 := by
    rw [hw2]; exact neg_neg_of_pos (mul_pos d.hc hsine)
  have hd3 : (x * conj (c*(1-u^3))).re < 0 := by
    rw [hw3]; exact mul_neg_of_pos_of_neg d.hc hloss
  have hd4 : (x * conj (c*(1-u+v))).re < 0 := by
    rw [hw4]; exact mul_neg_of_pos_of_neg d.hc hloss
  have out₁ : 1 < ‖x-c*u‖ :=
    outside_unit x _ hx (mul_ne_zero hc (by intro he0; simp [he0] at hnu)) hw1.le
  have out₂ : 1 < ‖x-c*u^2‖ :=
    outside_unit x _ hx (by intro he0; simp [he0] at hd2) hd2.le
  have out₃ : 1 < ‖x-c*(1-u^3)‖ :=
    outside_unit x _ hx (by intro he0; simp [he0] at hd3) hd3.le
  have out₄ : 1 < ‖x-c*(1-u+v)‖ :=
    outside_unit x _ hx (by intro he0; simp [he0] at hd4) hd4.le
  have hAx : d.A x := by
    rcases d.cover hx.le with ha|ha|ha
    · exact ha
    · have hn := d.lens ha
      change ‖U (-d.θ)*x-c‖ ≤ 1 at hn
      rw [hr] at hn
      apply False.elim
      have heq : ‖v*x-c‖ = ‖x-c*u‖ := by
        rw [show v*x-c = v*(x-c*u) by linear_combination c*huv,
          Complex.norm_mul, hnv, one_mul]
      exact (not_le_of_gt out₁) (heq ▸ hn)
    · change d.A (d.h x) at ha
      have hn := d.inside ha
      rw [hh] at hn
      have heq : ‖c-u^2*conj x‖ = ‖x-c*u^2‖ := by
        rw [← Complex.norm_conj (x-c*u^2), ← one_mul (‖conj (x-c*u^2)‖),
          ← show ‖-(u^2)‖ = 1 by simp [norm_pow, hnu], ← Complex.norm_mul]
        congr 1
        simp only [map_sub, map_mul, map_pow, hcc]
        change c-u^2*conj x = -(u^2)*(conj x-c*v^2)
        linear_combination -c*(u*v+1)*huv
      exact False.elim ((not_le_of_gt out₂) (heq ▸ hn))
  have hHx : d.H x = u^2*J x := HH _
  have hnoA : ¬d.A (u^2*J x) := by
    rw [← hHx]; exact d.noH hAx
  have hnora : ¬d.A (u*J x) := by
    intro ha
    apply d.noRH ha hAx
    change d.R (u*J x) = d.H x
    rw [hHx]
    change u*(u*J x) = u^2*J x
    ring
  have hdisk : ‖u^3*J x‖ ≤ 1 := by
    have h := d.lens hAx
    have hj : J x = -conj (x-c) := by simp [J,c] <;> ring
    rw [Complex.norm_mul, norm_pow, hnu, one_pow, one_mul, hj, norm_neg, Complex.norm_conj]
    exact h
  have hdist₃ : ‖u^3*J x-c‖ = ‖x-c*(1-u^3)‖ := by
    rw [← Complex.norm_conj (x-c*(1-u^3)), ← one_mul (‖conj (x-c*(1-u^3))‖),
      ← show ‖-(u^3)‖ = 1 by simp [norm_pow, hnu], ← Complex.norm_mul]
    congr 1
    simp only [J, map_sub, map_mul, map_one, map_pow, hcc]
    change u^3*(c-conj x)-c = -(u^3)*(conj x-c*(1-v^3))
    linear_combination c*((u*v)^2+u*v+1)*huv
  have hAy : d.A y := by
    rcases d.cover hdisk with ha|ha|ha
    · exact False.elim ((not_le_of_gt out₃) (hdist₃ ▸ d.lens ha))
    · rw [hr] at ha
      change d.A (v*(u^3*J x)) at ha
      rw [show v*(u^3*J x) = u^2*J x by linear_combination (u^2*J x)*huv] at ha
      exact False.elim (hnoA ha)
    · change d.A (d.h (u^3*J x)) at ha
      have hy : d.h (u^3*J x) = y := by
        rw [hh]
        simp only [y, J, map_mul, map_pow, map_sub, Complex.conj_conj, hcc]
        change c-u^2*(v^3*(c-x)) = c-v*(c-x)
        linear_combination -v*(c-x)*(u*v+1)*huv
      simpa only [hy] using ha
  have hdisk₄ : ‖u^2*y‖ ≤ 1 := by
    simpa [Complex.norm_mul, norm_pow, hnu] using d.inside hAy
  have hdist₄ : ‖u^2*y-c‖ = ‖x-c*(1-u+v)‖ := by
    rw [← one_mul (‖x-c*(1-u+v)‖),
      ← show ‖u‖ = 1 from hnu, ← Complex.norm_mul]
    congr 1
    simp only [y, J, map_mul, map_sub, Complex.conj_conj, hcc]
    change u^2*(c-v*(c-x))-c = u*(x-c*(1-u+v))
    linear_combination (u*(x-c)+c)*huv
  rcases d.cover hdisk₄ with ha|ha|ha
  · exact (not_le_of_gt out₄) (hdist₄ ▸ d.lens ha)
  · rw [hr] at ha
    change d.A (v*(u^2*y)) at ha
    rw [show v*(u^2*y) = u*y by linear_combination (u*y)*huv] at ha
    exact d.noR hAy ha
  · change d.A (d.h (u^2*y)) at ha
    have hy : d.h (u^2*y) = u*J x := by
      rw [hh]
      simp only [y, J, map_mul, map_pow, map_sub, Complex.conj_conj, hcc]
      change c-u^2*(v^2*(c-u*(c-conj x))) = u*(c-conj x)
      linear_combination -(c-u*(c-conj x))*(u*v+1)*huv
    rw [hy] at ha
    exact hnora ha

end M119
end

/-! ## Orientation reversing: small tie -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private theorem norm_negI_real (s : ℝ) (w : ℂ) :
    ‖-I * (s : ℂ) - w‖^2 = s^2 + Complex.normSq w + 2*s*w.im := by
  rw [Complex.sq_norm, Complex.normSq_sub]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

set_option maxHeartbeats 800000 in
theorem reversing_tie_low (d : Raw) (g : Good d) (hs : d.flip = true)
    (he : d.θ = d.B) (ht : d.θ < 2 * Real.pi / 3) : False := by
  obtain ⟨HH, hh, hr⟩ := tie_rev_forms d hs he
  let u : ℂ := U d.θ
  let v : ℂ := conj u
  let c : ℂ := d.c
  let J : ℂ → ℂ := fun z => c-conj z
  let a : ℝ := u.re
  let b : ℝ := u.im
  let L : ℝ := -2*a*b
  have hcc : conj c = c := by simp [c]
  have hnu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hnv : ‖v‖ = 1 := by dsimp [v]; rw [Complex.norm_conj, hnu]
  have huv : u*v = 1 := by
    change u*conj u = 1
    rw [Complex.mul_conj, ← Complex.sq_norm, hnu]
    norm_num
  have hab : a*a + b*b = 1 := by
    have h := Complex.sq_norm u
    rw [hnu, one_pow, Complex.normSq_apply] at h
    exact h.symm
  have ht2 : Real.pi / 2 < d.θ := by
    change d.θ = Real.pi + d.φ-d.θ at he
    linarith [g.p0]
  have ha0 : a < 0 := by
    change (Complex.exp ((d.θ : ℂ)*I)).re < 0
    rw [Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_two]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) d.htp ht2
  have ha1 : -1/2 < a := by
    change -1/2 < (Complex.exp ((d.θ : ℂ)*I)).re
    rw [Complex.exp_ofReal_mul_I_re]
    have hval : Real.cos (2*Real.pi/3) = -1/2 := by
      rw [show (2*Real.pi/3) = Real.pi-Real.pi/3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three] <;> ring
    rw [← hval]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi d.ht.le (by linarith [Real.pi_pos]) ht
  have hb : 0 < b := by
    change 0 < (Complex.exp ((d.θ : ℂ)*I)).im
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi d.ht g.tp
  have hL : 0 < L := by dsimp [L]; nlinarith [mul_pos (neg_pos.mpr ha0) hb]
  have hLb : L < b := by dsimp [L]; nlinarith [mul_pos (show 0 < 1+2*a by linarith) hb]
  have hb2 : (1:ℝ) < 4*(b*b) := by
    have h1 := mul_pos (show 0 < a+1/2 by linarith) (show 0 < 1/2-a by linarith)
    nlinarith
  let q : ℝ := 1-d.c^2+(d.c*L)^2
  have hc2 : d.c^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr g.c1) (show 0 < 1+d.c by linarith [d.hc])]
  have hq : 0 ≤ q := by dsimp [q]; nlinarith [sq_nonneg (d.c*L)]
  let s : ℝ := Real.sqrt q - d.c*L
  have hs0 : 0 < s := by
    dsimp [s]
    have h := Real.sq_sqrt hq
    by_contra! hbad
    have hh : Real.sqrt q ≤ d.c*L := by linarith
    nlinarith [Real.sqrt_nonneg q, mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (Real.sqrt_nonneg q) (mul_nonneg d.hc.le hL.le))]
  have hsEq : s^2+d.c^2+2*s*d.c*L = 1 := by
    have h := Real.sq_sqrt hq
    dsimp [s, q] at h ⊢
    nlinarith
  let z : ℂ := -I * (s : ℂ)
  -- Inner and outer disc tests, exposed with squared norms.
  have in0 : ‖z‖ ≤ 1 := by
    have h := norm_negI_real s 0
    change ‖z-0‖^2 = _ at h
    simp at h
    have hh := mul_nonneg (mul_nonneg hs0.le d.hc.le) hL.le
    apply (sq_le_sq₀ (norm_nonneg (z)) (zero_le_one : (0:ℝ) ≤ 1)).mp
    rw [one_pow]
    linarith only [h, hsEq, hh, sq_nonneg d.c]
  have in1 : ‖z-c‖ ≤ 1 := by
    have h := norm_negI_real s c
    change ‖z-c‖^2 = _ at h
    simp [c, Complex.normSq_apply] at h
    have hh := mul_nonneg (mul_nonneg hs0.le d.hc.le) hL.le
    apply (sq_le_sq₀ (norm_nonneg (z-c)) (zero_le_one : (0:ℝ) ≤ 1)).mp
    rw [one_pow]
    linarith only [h, hsEq, hh]
  have in2 : ‖z-v^2*c‖ ≤ 1 := by
    have h := norm_negI_real s (v^2*c)
    change ‖z-v^2*c‖^2 = _ at h
    have him : (v^2*c).im = d.c*L := by
      simp [L, a, b, v, c, pow_two, Complex.mul_re, Complex.mul_im]
      ring
    have hn : Complex.normSq (v^2*c) = d.c^2 := by
      rw [← Complex.sq_norm]
      simp [Complex.norm_mul, norm_pow, hnv, c, abs_of_pos d.hc]
    rw [him, hn] at h
    apply (sq_le_sq₀ (norm_nonneg (z-v^2*c)) (zero_le_one : (0:ℝ) ≤ 1)).mp
    rw [one_pow]
    linarith only [h, hsEq]
  have out0 : 1 < ‖z-u*c‖ := by
    have h := norm_negI_real s (u*c)
    change ‖z-u*c‖^2 = _ at h
    have hn : Complex.normSq (u*c) = d.c^2 := by
      rw [← Complex.sq_norm]; simp [Complex.norm_mul, hnu, c, abs_of_pos d.hc]
    rw [hn, show (u*c).im = d.c*b by simp [c,b,Complex.mul_im]; ring] at h
    have hh := mul_pos (mul_pos hs0 d.hc) (sub_pos.mpr hLb)
    apply (sq_lt_sq₀ (zero_le_one : (0:ℝ) ≤ 1) (norm_nonneg (z-u*c))).mp
    rw [one_pow]
    linarith only [h, hsEq, hh]
  have out1 : 1 < ‖z-(c-v*c)‖ := by
    have h := norm_negI_real s (c-v*c)
    change ‖z-(c-v*c)‖^2 = _ at h
    have hi : (c-v*c).im = d.c*b := by simp [c,v,b,Complex.mul_im]; ring
    have hn : Complex.normSq (c-v*c) = d.c^2*(2-2*a) := by
      rw [show c-v*c = (1-v)*c by ring, Complex.normSq_mul]
      simp [a, b, c, v, Complex.normSq_apply]
      linear_combination d.c^2*hab
    rw [hi, hn] at h
    have hh := mul_pos (mul_pos hs0 d.hc) (sub_pos.mpr hLb)
    have hh' := mul_pos (sq_pos_of_pos d.hc) (show 0 < 1-2*a by linarith)
    apply (sq_lt_sq₀ (zero_le_one : (0:ℝ) ≤ 1) (norm_nonneg (z-(c-v*c)))).mp
    rw [one_pow]
    linarith only [h, hsEq, hh, hh']
  have out2 : 1 < ‖z-(v^2*c-c)‖ := by
    have h := norm_negI_real s (v^2*c-c)
    change ‖z-(v^2*c-c)‖^2 = _ at h
    have hi : (v^2*c-c).im = d.c*L := by
      simp [L, a, b, v, c, pow_two, Complex.mul_re, Complex.mul_im]; ring
    have hn : Complex.normSq (v^2*c-c) = d.c^2*(4*(b*b)) := by
      rw [show v^2*c-c = (v^2-1)*c by ring, Complex.normSq_mul]
      simp [b, c, v, pow_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      linear_combination d.c^2*(u.re*u.re+u.im*u.im-1)*hab
    rw [hi, hn] at h
    have hh' := mul_pos (sq_pos_of_pos d.hc) (show 0 < 4*(b*b)-1 by linarith)
    apply (sq_lt_sq₀ (zero_le_one : (0:ℝ) ≤ 1) (norm_nonneg (z-(v^2*c-c)))).mp
    rw [one_pow]
    linarith only [h, hsEq, hh']
  have out3 : 1 < ‖z-(v^2*c-v*c)‖ := by
    have h := norm_negI_real s (v^2*c-v*c)
    change ‖z-(v^2*c-v*c)‖^2 = _ at h
    have hi : (v^2*c-v*c).im = d.c*(L+b) := by
      simp [L, a, b, v, c, pow_two, Complex.mul_re, Complex.mul_im]; ring
    have hn : Complex.normSq (v^2*c-v*c) = d.c^2*(2-2*a) := by
      rw [show v^2*c-v*c = v*(v-1)*c by ring, Complex.normSq_mul, Complex.normSq_mul,
        ← Complex.sq_norm v, hnv, one_pow, one_mul]
      simp [a, b, c, v, Complex.normSq_apply]
      linear_combination d.c^2*hab
    rw [hi, hn] at h
    have hh := mul_pos (mul_pos hs0 d.hc) hb
    have hh' := mul_pos (sq_pos_of_pos d.hc) (show 0 < 1-2*a by linarith)
    apply (sq_lt_sq₀ (zero_le_one : (0:ℝ) ≤ 1) (norm_nonneg (z-(v^2*c-v*c)))).mp
    rw [one_pow]
    linarith only [h, hsEq, hh, hh']
  let X := u*z
  let Y := u*J z
  let W := u^2*c-conj z
  have hX : ‖X‖ ≤ 1 := by simpa [X, Complex.norm_mul, hnu] using in0
  have hY : ‖Y‖ ≤ 1 := by
    have e : J z = -conj (z-c) := by simp [J,c] <;> ring
    change ‖u*J z‖ ≤ 1
    rw [e, Complex.norm_mul, hnu, one_mul, norm_neg, Complex.norm_conj]
    exact in1
  have hW : ‖W‖ ≤ 1 := by
    have e : W = -conj (z-v^2*c) := by simp [W,v,c] <;> ring
    rw [e, norm_neg, Complex.norm_conj]
    exact in2
  have oW : 1 < ‖W-c‖ := by
    have e : W-c = -conj (z-(v^2*c-c)) := by simp [W,v,c] <;> ring
    rw [e, norm_neg, Complex.norm_conj]
    exact out2
  have orW : 1 < ‖d.r W-c‖ := by
    have e : d.r W-c = v*(-conj (z-(v^2*c-v*c))) := by
      change U (-d.θ)*W-c = _
      rw [hr]
      simp only [W, v, map_sub, map_mul, map_pow, Complex.conj_conj,hcc]
      change v*(u^2*c-conj z)-c = v*(-(conj z-(u^2*c-u*c)))
      linear_combination c*huv
    rw [e, Complex.norm_mul, hnv, one_mul, norm_neg, Complex.norm_conj]
    exact out3
  have ohX : 1 < ‖d.h X‖ := by
    have e : d.h X = -u*conj (z-u*c) := by
      rw [hh]
      simp only [X, map_mul, map_sub,hcc]
      change c-u^2*(v*conj z) = -u*(conj z-v*c)
      linear_combination -(u*conj z+c)*huv
    rw [e, Complex.norm_mul, norm_neg, hnu, one_mul, Complex.norm_conj]
    exact out0
  have ohY : 1 < ‖d.h Y‖ := by
    have e : d.h Y = u*(z-(c-v*c)) := by
      rw [hh]
      simp only [Y, J, map_mul, map_sub, Complex.conj_conj,hcc]
      change c-u^2*(v*(c-z)) = u*(z-(c-v*c))
      linear_combination (u*(z-c)-c)*huv
    simpa [e, Complex.norm_mul, hnu] using out1
  have hRX : d.A (d.R X) := by
    rcases d.cover hW with hw|hw|hw
    · exact False.elim ((not_le_of_gt oW) (d.lens hw))
    · exact False.elim ((not_le_of_gt orW) (d.lens hw))
    · change d.A (d.h W) at hw
      have e : d.h W = d.R X := by
        rw [hh]
        simp only [W,X,map_sub,map_mul,map_pow,Complex.conj_conj,hcc]
        change c-u^2*(v^2*c-z) = u*(u*z)
        linear_combination -c*(u*v+1)*huv
      rw [e] at hw
      exact hw
  have hnotX : ¬d.A X := fun hx => d.noR hx hRX
  have hnotrY : ¬d.A (d.r Y) := by
    intro hy
    have e : d.H (d.r Y) = d.R X := by
      rw [HH]
      change u^2*(c-conj (U (-d.θ)*Y)) = _
      rw [hr]
      simp only [Y,J,X,map_mul,map_sub,Complex.conj_conj,hcc]
      change u^2*(c-u*(v*(c-z))) = u*(u*z)
      linear_combination -(u^2*(c-z))*huv
    apply d.noH hy
    change d.A (d.H (d.r Y))
    rw [e]
    exact hRX
  have hArX : d.A (d.r X) := by
    rcases d.cover hX with hw|hw|hw
    · exact False.elim (hnotX hw)
    · exact hw
    · exact False.elim ((not_le_of_gt ohX) (d.inside hw))
  have hAY : d.A Y := by
    rcases d.cover hY with hw|hw|hw
    · exact hw
    · exact False.elim (hnotrY hw)
    · exact False.elim ((not_le_of_gt ohY) (d.inside hw))
  apply d.noRH hAY hArX
  change d.R Y = d.H (d.r X)
  rw [HH]
  change u*Y = u^2*(c-conj (U (-d.θ)*X))
  rw [hr]
  simp only [Y,J,X,map_mul,Complex.conj_conj,hcc]
  change u*(u*(c-conj z)) = u^2*(c-u*(v*conj z))
  linear_combination (u^2*conj z)*huv

end M119
end

/-! ## Orientation reversing: large mixed angle -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private theorem plus_out (x w : ℂ) (hx : ‖x‖ = 1)
    (hd : 0 < (x * conj w).re) : 1 < ‖x+w‖ := by
  have hh := Complex.normSq_sub x (-w)
  rw [sub_neg_eq_add, ← Complex.sq_norm x, hx, one_pow] at hh
  simp only [map_neg, mul_neg, Complex.neg_re] at hh
  rw [← Complex.sq_norm (x+w)] at hh
  by_contra! hn
  nlinarith [Complex.normSq_nonneg (-w), norm_nonneg (x+w)]

theorem reversing_mixed_large (d : Raw) (g : Good d) (hs : d.flip = true)
    (hB : d.B < d.θ) (hC : d.θ < d.C) (hk : Real.pi/2 ≤ d.θ-d.φ) : False := by
  let t : ℝ := -(d.w + Real.pi/2)/2
  let x : ℂ := U t
  let u : ℂ := (d.c : ℂ) + U (d.φ-t)
  have hu : d.h x = u := by
    change (d.c : ℂ) + rev d.flip (U (-d.φ)*U t) = _
    rw [hs, rev_true, ← U_add, conj_U]
    congr 2
    ring
  have hx : ‖x‖ ≤ 1 := (norm_U t).le
  have outx : 1 < ‖x-d.c‖ := d.unit_out_neg (by dsimp [t]; linarith [g.wp,Real.pi_pos])
    (by dsimp [t]; linarith [g.wp])
  have outrx : 1 < ‖d.r x-d.c‖ := by
    change 1 < ‖U (-d.θ)*U t-d.c‖
    rw [← U_add]
    apply d.unit_out_neg <;> dsimp [t] <;> linarith [g.wp, g.tp, d.ht]
  have hau : d.A u := by rw [← hu]; exact d.takeH hx (d.notA outx) (d.notA outrx)
  have hsinθ : 0 < Real.sin d.θ := Real.sin_pos_of_pos_of_lt_pi d.ht g.tp
  have ha : 0 < Real.sin (d.θ-d.φ+t) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> dsimp [t] <;>
      linarith [g.wp,g.w0,g.tp,g.p0]
  let p : ℝ := 2*d.c*Real.sin d.θ
  have hp0 : 0 < p := by dsimp [p]; exact mul_pos (mul_pos (by norm_num) d.hc) hsinθ
  have hs₂ : 1 < ‖d.r (d.r u)-d.c‖ := by
    let w : ℂ := -I*(p : ℂ)*U d.θ
    have e : d.r (d.r u)-d.c = U (-(2*d.θ))*(U (d.φ-t)+w) := by
      have et : U (-(2*d.θ)) = U (-d.θ)*U (-d.θ) := by
        rw [show -(2*d.θ) = -d.θ + -d.θ by ring, U_add]
      have ew : w = (d.c : ℂ)*(1-U (2*d.θ)) := by
        have es : (U d.θ - U (-d.θ)) = 2*I*(Real.sin d.θ : ℂ) := by
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg, ← Complex.ofReal_sin, ← Complex.ofReal_cos] <;> ring
        rw [show 2*d.θ=d.θ+d.θ by ring, U_add]
        unfold w p
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
        linear_combination (d.c : ℂ)*U d.θ*es + (d.c : ℂ)*U_mul_neg d.θ
      change U (-d.θ)*(U (-d.θ)*u)-d.c = _
      rw [ew, et, show 2*d.θ=d.θ+d.θ by ring, U_add]
      unfold u
      have eqU := U_mul_neg d.θ
      linear_combination (d.c : ℂ)*(U d.θ*U (-d.θ)+1)*eqU
    have hdot : 0 < (U (d.φ-t)*conj w).re := by
      have eprod : U (d.φ-t)*conj w = I*(p : ℂ)*U (d.φ-t-d.θ) := by
        simp only [w, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
          conj_U, U_sub]
        ring
      rw [eprod]
      rw [show d.φ-t-d.θ = -(d.θ-d.φ+t) by ring]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
        zero_sub, sub_zero, zero_add, U_im, Real.sin_neg]
      nlinarith only [mul_pos hp0 ha]
    rw [e, Complex.norm_mul, norm_U, one_mul]
    exact plus_out _ _ (norm_U _) hdot
  have hd : 1 < ‖d.h (d.r u)‖ := by
    let v : ℝ := (d.φ+d.θ)/2
    let q : ℝ := 2*d.c*Real.cos v
    let w : ℂ := (q : ℂ)*U v
    have hv : 0 < Real.cos v := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> dsimp [v] <;> change d.θ < Real.pi-d.φ at hC <;>
        linarith [Real.pi_pos,g.p0,d.ht]
    have hq0 : 0 < q := by dsimp [q]; exact mul_pos (mul_pos (by norm_num) d.hc) hv
    have equ : (d.h (d.r u)) = U (d.θ+t)+w := by
      have eadd : U v+U (-v) = 2*(Real.cos v : ℂ) := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg, ← Complex.ofReal_sin, ← Complex.ofReal_cos] <;> ring
      have ew : w = (d.c : ℂ)*(1+U (d.φ+d.θ)) := by
        have eφ : d.φ+d.θ = v+v := by dsimp [v]; ring
        rw [eφ,U_add]
        unfold w q
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
        linear_combination -(d.c : ℂ)*U v*eadd + (d.c : ℂ)*U_mul_neg v
      change (d.c : ℂ)+rev d.flip (U (-d.φ)*(U (-d.θ)*u)) = _
      rw [hs,rev_true,ew]
      simp only [u,map_mul,map_add,Complex.conj_ofReal,conj_U,neg_neg]
      have e₂ : d.φ+d.θ+ -(d.φ-t) = d.θ+t := by ring
      have e₃ : U (d.φ+d.θ)*U (-(d.φ-t)) = U (d.θ+t) := by rw [← U_add,e₂]
      have e₄ : U d.φ*U d.θ*U (-(d.φ-t)) = U (d.θ+t) := by
        rw [← U_add d.φ d.θ]
        exact e₃
      linear_combination e₄ - (d.c : ℂ)*U_add d.φ d.θ
    have hdot : 0 < (U (d.θ+t)*conj w).re := by
      have e : U (d.θ+t)*conj w = (q : ℂ)*U (d.θ+t-v) := by
        simp only [w,map_mul,Complex.conj_ofReal,conj_U,U_sub]; ring
      rw [e]
      simp [Complex.mul_re]
      exact mul_pos hq0 (Real.cos_pos_of_mem_Ioo ⟨by dsimp [t,v]; linarith [g.wp,g.pt,Real.pi_pos],
        by dsimp [t,v]; linarith [g.w0,g.tp,g.p0,Real.pi_pos]⟩)
    rw [equ]
    exact plus_out _ _ (norm_U _) hdot
  have har : d.A (d.r u) :=
    d.takeA (by rw [d.norm_r]; exact d.inside hau) (d.notA hs₂)
      (fun ha => (not_le_of_gt hd) (d.inside ha))
  exact d.noR' hau har

end M119
end

/-! ## Orientation reversing: remaining mixed angles -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private theorem reversing_mixed_small (d : Raw) (g : Good d) (hs : d.flip = true)
    (hB : d.B < d.θ) (hC : d.θ < d.C) (hk : d.θ-d.φ < Real.pi/2) : False := by
  have hp : d.φ < d.θ/2 := by
    change Real.pi+d.φ-d.θ < d.θ at hB
    change d.θ < Real.pi-d.φ at hC
    linarith
  have hsL : Real.pi/2 < d.θ := by
    change Real.pi+d.φ-d.θ < d.θ at hB
    linarith [g.p0]
  have hvh : 1 < ‖U d.φ + U d.φ*(d.c : ℂ)‖ := by
    rw [show U d.φ + U d.φ*(d.c : ℂ) = U d.φ*(1+(d.c : ℂ)) by ring,
      Complex.norm_mul, norm_U, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [d.hc])]
    linarith [d.hc]
  have hr2 : ¬d.A (d.r (d.r (U d.φ))) := by
    have e : d.r (d.r (U d.φ)) = U (d.φ-2*d.θ) := by
      change U (-d.θ)*(U (-d.θ)*U d.φ) = _
      rw [← U_add, ← U_add]; congr 1; ring
    rw [e]
    apply d.notA
    apply d.unit_out_neg <;> linarith [g.wp,g.pt, g.tp]
  rcases d.cover (norm_U d.φ).le with hv|hv|hv
  · have ha : d.A (d.h (d.r (U d.φ))) := d.takeH
      (by rw [d.norm_r,norm_U]) (d.noR' hv) hr2
    have he : d.h (d.r (U d.φ)) = (d.c : ℂ) + U d.θ := by
      change (d.c : ℂ) + rev d.flip (U (-d.φ)*(U (-d.θ)*U d.φ)) = _
      rw [hs, rev_true, ← U_add, ← U_add, conj_U]
      congr 2
      ring
    rw [he] at ha
    exact backwardPositive d g hC ha
  · have e : d.r (U d.φ) = U (if d.flip then -(d.θ-d.φ) else d.θ-d.φ) := by
      change U (-d.θ)*U d.φ = _
      rw [hs, if_pos rfl, ← U_add]
      congr 1
      ring
    change d.A (d.r (U d.φ)) at hv
    rw [e] at hv
    exact forwardPositive d g hB (by linarith) (by linarith [g.tp,g.p0])
      (sub_pos.mpr g.pt) hv
  · exact d.notH hvh hv

theorem reversing_mixed (d : Raw) (g : Good d) (hs : d.flip = true)
    (hB : d.B < d.θ) (hC : d.θ < d.C) : False := by
  rcases lt_or_ge (d.θ-d.φ) (Real.pi/2) with hk|hk
  · exact reversing_mixed_small d g hs hB hC hk
  · exact reversing_mixed_large d g hs hB hC hk

end M119
end

/-! ## Assembly of the reversing case -/

section
namespace M119

theorem reversing (d : Raw) (g : Good d) (hs : d.flip = true)
    (h : d.θ = d.B ∧ d.θ ≠ d.C ∨ d.B < d.θ ∧ d.θ < d.C) : False := by
  rcases h with ⟨he, _⟩ | ⟨hB, hC⟩
  · rcases lt_or_gt_of_ne g.ne3 with ht | ht
    · exact reversing_tie_low d g hs he ht
    · exact reversing_tie_high d g hs he ht
  · exact reversing_mixed d g hs hB hC

end M119
end

/-! ## Orientation preserving: small tie and lower mixed parameter -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

theorem ep_outer (t : ℝ) (z : ℂ) (h : 0 ≤ (U (-t) * z).re) (hn : z ≠ 0) :
    1 < ‖U t + z‖ := by
  have hn' : U (-t) * z ≠ 0 := mul_ne_zero (by simp [U]) hn
  have hp := Complex.normSq_pos.mpr hn'
  have he : U (-t) * (U t + z) = 1 + U (-t) * z := by rw [mul_add, U_neg_mul]
  have he' := congrArg norm he
  rw [norm_mul, norm_U, one_mul] at he'
  rw [he']
  have hi := Complex.sq_norm (1 + U (-t) * z)
  have hpos := norm_nonneg (1 + U (-t) * z)
  rw [Complex.normSq_apply] at hp hi
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hi
  nlinarith

theorem ep_cosOut (d : Raw) {t : ℝ} (h0 : d.w < t) (h1 : t < 2*Real.pi-d.w) :
    1 < ‖U t-(d.c:ℂ)‖ := d.unit_out h0 h1

theorem ep_cosOutNeg (d : Raw) {t : ℝ} (h0 : -2*Real.pi+d.w < t) (h1 : t < -d.w) :
    1 < ‖U t-(d.c:ℂ)‖ := d.unit_out_neg h0 h1

theorem ep_cosOutH (d : Raw) {t : ℝ} (h0 : d.φ+d.w-Real.pi < t)
    (h1 : t < Real.pi+d.φ-d.w) : 1 < ‖U t+U d.φ*(d.c:ℂ)‖ := d.unit_outH h0 h1

theorem ep_oneMinus (c β a : ℝ) (hc : 0 < c) (ha : U a ≠ 1)
    (h : Real.cos (a-β) ≤ Real.cos β) :
    1 < ‖U β + (c : ℂ) * (1-U a)‖ := by
  apply ep_outer
  · have he : U (-β) * ((c : ℂ) * (1-U a)) =
        (c : ℂ) * (U (-β) - U (a-β)) := by
      rw [show a-β = -β+a by ring, U_add]
      ring
    rw [he]
    simpa [Complex.mul_re, Complex.sub_re, U_re, Real.cos_neg] using
      mul_nonneg hc.le (sub_nonneg.mpr h)
  · exact mul_ne_zero (by exact_mod_cast hc.ne') (sub_ne_zero.mpr ha.symm)

theorem ep_Rlens (d : Raw) (a β : ℝ) :
    ‖U a*((d.c : ℂ)+U β)-(d.c : ℂ)‖ =
      ‖U β+(d.c : ℂ)*(1-U (-a))‖ := by
  have he : U a*((d.c : ℂ)+U β)-(d.c : ℂ) =
      U a*(U β+(d.c : ℂ)*(1-U (-a))) := by
    calc
      _ = U a*((d.c : ℂ)+U β)-(d.c : ℂ)*(U a*U (-a)) := by rw [U_mul_neg, mul_one]
      _ = _ := by ring
  rw [he, norm_mul, norm_U, one_mul]

theorem ep_timesTwo (d : Raw) (ht : Real.pi/2 < d.θ)
    (hlt : d.θ < 2*Real.pi/3) : U (2*d.θ) ≠ 1 := by
  intro he
  have hi := congrArg Complex.im he
  simp [U_im] at hi
  have hsin : Real.sin (2*d.θ-Real.pi) > 0 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_sub_pi] at hsin
  linarith

theorem tie_half (d : Raw) (hs : d.flip = false)
    (ht : Real.pi/2 < d.θ) (hlt : d.θ < 2*Real.pi/3)
    (hp : 0 < d.φ) (hRC : d.θ+d.φ < Real.pi)
    (hu : d.A ((d.c : ℂ)+U d.θ)) : False := by
  let u : ℂ := (d.c : ℂ) + U d.θ
  have hu' : d.A u := hu
  have hno : ¬ d.A (d.r (d.r u)) := by
    intro hA
    have hL := d.lens hA
    have h2 : U (-2*d.θ) = U (-d.θ) * U (-d.θ) := by
      rw [show -2*d.θ= -d.θ + -d.θ by ring, U_add]
    change ‖U (-d.θ)*(U (-d.θ)*u) - (d.c : ℂ)‖ ≤ 1 at hL
    rw [← mul_assoc, ← h2] at hL
    change ‖U (-2*d.θ)*((d.c : ℂ)+U d.θ) - (d.c : ℂ)‖ ≤ 1 at hL
    rw [ep_Rlens, show -(-2*d.θ)=2*d.θ by ring] at hL
    exact (ep_oneMinus d.c d.θ (2*d.θ) d.hc (ep_timesTwo d ht hlt)
        (by rw [show 2*d.θ-d.θ=d.θ by ring])).not_ge hL
  have hH : ¬ d.A (d.h (d.r u)) := by
    intro hA
    have hI := d.inside hA
    have he : d.h (d.r u) =
        U (-d.φ) + (d.c : ℂ) * (1+ U (-d.φ-d.θ)) := by
      simp only [Raw.r, Raw.h, rev, hs, Bool.false_eq_true, ↓reduceIte, u]
      rw [mul_add, U_neg_mul, mul_add, mul_one, sub_eq_add_neg, U_add]
      ring
    rw [he] at hI
    have hpj : 0 < Real.cos d.φ + Real.cos d.θ := by
      rw [Real.cos_add_cos]
      exact mul_pos (mul_pos (by norm_num)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [d.htp], by linarith [d.htp]⟩)
    have hh : 0 < (U (-(-d.φ)) * ((d.c : ℂ)*(1+U (-d.φ-d.θ)))).re := by
      have e : U (-(-d.φ)) * ((d.c : ℂ)*(1+U (-d.φ-d.θ))) =
          (d.c : ℂ) * (U d.φ + U (-d.θ)) := by
        rw [neg_neg, show -d.φ-d.θ = -d.φ + -d.θ by ring, U_add]
        rw [mul_left_comm, mul_add, mul_one, ← mul_assoc, U_mul_neg, one_mul]
      rw [e]
      simpa [Complex.mul_re, Complex.add_re, U_re, Real.cos_neg] using mul_pos d.hc hpj
    exact (ep_outer _ _ hh.le (by
      intro he
      rw [he, mul_zero, Complex.zero_re] at hh
      exact (lt_irrefl _ hh))).not_ge hI
  exact (d.noR' hu') (d.takeA (by simpa only [Raw.norm_r] using d.inside hu') hno hH)

end M119
end
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private theorem tie_step (d : Raw) (hs : d.flip = false)
    (htie : d.φ = 2*d.θ-Real.pi) (ht : Real.pi/2 < d.θ)
    (hlt : d.θ < 2*Real.pi/3) (gw : d.w < Real.pi/2)
    {t : ℝ} (ht0 : d.φ ≤ t) (ht1 : t ≤ d.w) (hA : d.A (U t)) :
    d.A (U (t+(2*Real.pi-3*d.θ))) := by
  let x : ℂ := U t
  have hrrA : ¬ d.A (d.r (d.r x)) := by
    apply d.notA
    have he : d.r (d.r x) = U (t-2*d.θ) := by
      simp only [Raw.r, x, ← mul_assoc, ← U_add]
      congr 1
      ring
    rw [he]
    apply ep_cosOutNeg d <;> linarith [Real.pi_pos]
  have hu : d.A (d.h (d.r x)) :=
    d.takeH (by simp [x, norm_U, Raw.norm_r]) (d.noR' hA) hrrA
  let β : ℝ := t-d.θ-d.φ
  let u : ℂ := (d.c : ℂ) + U β
  have huEq : d.h (d.r x) = u := by
    simp only [Raw.h, Raw.r, rev_false, hs, x, u, β, ← mul_assoc, ← U_add]
    congr 2
    ring
  rw [huEq] at hu
  have hn : ¬ d.A (d.R (d.R u)) := by
    intro hz
    have hp := d.lens hz
    have h2 : U (2*d.θ) = U d.θ * U d.θ := by rw [show 2*d.θ=d.θ+d.θ by ring, U_add]
    change ‖U d.θ*(U d.θ*((d.c : ℂ)+U β)) - (d.c : ℂ)‖ ≤ 1 at hp
    rw [← mul_assoc, ← h2, ep_Rlens] at hp
    have hne : U (-(2*d.θ)) ≠ 1 := by
      intro he
      have hh := U_neg_mul (2*d.θ)
      rw [he, one_mul] at hh
      exact ep_timesTwo d ht hlt hh
    have hc : Real.cos (-(2*d.θ)-β) ≤ Real.cos β := by
      rw [show -(2*d.θ)-β = -(2*d.θ+β) by ring, Real.cos_neg]
      have he : Real.cos β - Real.cos (2*d.θ+β) =
          2*Real.sin (d.θ+β)*Real.sin d.θ := by
        rw [Real.cos_sub_cos]
        rw [show (β+(2*d.θ+β))/2=d.θ+β by ring,
          show (β-(2*d.θ+β))/2= -d.θ by ring, Real.sin_neg]
        ring
      have hn' : 0 ≤ Real.sin (d.θ+β) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi <;> dsimp [β] <;> linarith
      have hn'' : 0 ≤ Real.sin d.θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi d.ht.le d.htp
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn') hn''
      linarith
    exact (ep_oneMinus d.c β (-(2*d.θ)) d.hc hne hc).not_ge hp
  have hz : d.A (d.h (d.R (d.R u))) :=
    d.takeH (by simpa only [Raw.norm_R, Raw.norm_R] using d.inside hu) hn
      (by simpa only [Raw.rR] using d.noR hu)
  have hf : d.h (d.R (d.R u)) = U (t+(2*Real.pi-3*d.θ)) := by
    simp only [Raw.h, Raw.R, rev_false, hs, u, ← mul_assoc, ← U_add]
    have eh : -d.φ+(d.θ+d.θ)=Real.pi := by linarith
    rw [eh, U_pi]
    have hh : Real.pi + β = t+(2*Real.pi-3*d.θ) := by dsimp [β]; linarith
    rw [← hh, U_add, U_pi]
    ring
  rwa [hf] at hz

theorem endpoint_tie (d : Raw) (g : Good d) (hs : d.flip = false)
    (hB : d.θ = d.B) (hC : d.θ < d.C) : False := by
  have htie : d.φ = 2*d.θ-Real.pi := by change d.θ = Real.pi+d.φ-d.θ at hB; linarith
  have hsum : d.θ+d.φ < Real.pi := by change d.θ < Real.pi-d.φ at hC; linarith
  have ht : Real.pi/2 < d.θ := by linarith [g.p0]
  have hlt : d.θ < 2*Real.pi/3 := by linarith
  have hsA : d.A (U d.φ) := by
    rcases d.cover (z := U d.φ) (by simp [norm_U]) with ha|ha|ha
    · exact ha
    · exfalso
      have hv : d.A (d.r (U d.φ)) := ha
      have hn : ¬ d.A (d.R (U d.φ)) := by
        apply d.notA
        change 1 < ‖U d.θ*U d.φ-(d.c:ℂ)‖
        rw [← U_add]
        apply ep_cosOut d <;> linarith [g.wp, g.p0, Real.pi_pos]
      have hrh : d.A ((d.c : ℂ) + U d.θ) := by
        have H := d.takeH (x := d.R (U d.φ)) (by simp [norm_U, Raw.norm_R]) hn
          (by
            rw [Raw.rR]
            have hh : ¬ d.A (d.R (d.r (U d.φ))) := d.noR hv
            rwa [Raw.Rr] at hh)
        have e : d.h (d.R (U d.φ)) = (d.c : ℂ) + U d.θ := by
          simp only [Raw.h, Raw.R, hs, rev_false, ← mul_assoc, ← U_add]
          congr 2
          ring
        rwa [e] at H
      exact tie_half d hs ht hlt g.p0 hsum hrh
    · exact (d.notH (ep_cosOutH d
        (t := d.φ) (by linarith [g.wp, Real.pi_pos])
        (by linarith [g.wp, Real.pi_pos]))) ha |>.elim
  have hw : ∀ t : ℝ, d.w < t → t < Real.pi → ¬ d.A (U t) := by
    intro t ht0 ht1
    exact d.notA (ep_cosOut d ht0 (by linarith [g.wp, Real.pi_pos]))
  let e := 2*Real.pi-3*d.θ
  have he : 0 < e := by dsimp [e]; linarith
  have he2 : e < Real.pi/2 := by dsimp [e]; linarith
  have hphi : d.φ ≤ d.w := by
    by_contra hn
    exact hw d.φ (lt_of_not_ge hn) (by linarith [g.pt, g.tp]) hsA
  have hn : ∃ n : ℕ, d.w < d.φ + (n:ℝ)*e := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((d.w-d.φ)/e)
    exact ⟨n, by have hh := (div_lt_iff₀ he).mp hn; linarith⟩
  have hmin := Nat.find_spec hn
  have hpos : 0 < Nat.find hn := by
    by_contra h
    have hz : Nat.find hn = 0 := by omega
    rw [hz] at hmin
    exact (not_lt_of_ge hphi) (by simpa using hmin)
  have hprop : ∀ n : ℕ, n ≤ Nat.find hn → d.A (U (d.φ+(n:ℝ)*e)) := by
    intro n
    induction n with
    | zero => intro _; simpa using hsA
    | succ n ih =>
      intro hle
      have hn0 : n < Nat.find hn := by omega
      have hlow : d.φ ≤ d.φ+(n:ℝ)*e := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) he.le)
      have hhigh : d.φ+(n:ℝ)*e ≤ d.w := not_lt.mp (Nat.find_min hn hn0)
      have hA := tie_step d hs htie ht hlt g.wp hlow hhigh (ih hn0.le)
      convert hA using 2
      push_cast
      dsimp [e]
      ring
  have hprev : d.φ+((Nat.find hn-1:ℕ):ℝ)*e ≤ d.w :=
    not_lt.mp (Nat.find_min hn (by omega))
  have hsum' : (Nat.find hn:ℝ) = ((Nat.find hn-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show Nat.find hn = Nat.find hn-1+1 by omega)
  have hmax : d.φ+(Nat.find hn:ℝ)*e < Real.pi := by
    rw [hsum', add_mul, one_mul, ← add_assoc]
    linarith [g.wp]
  exact hw _ hmin hmax (hprop _ le_rfl)
end M119
end

open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

def endpointW (d : Raw) := U d.φ + U d.θ - 1

theorem ep_shift (t a : ℝ) :
    U (t+a) - U (t-a) = U t * ((2 * Real.sin a : ℝ) : ℂ) * I := by
  rw [U_add, U_sub, ← mul_sub]
  have he : U a - U (-a) = ((2 * Real.sin a : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [U_re, U_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Real.cos_neg, Real.sin_neg] <;> ring
  rw [he, mul_assoc]

theorem ep_W_bound (d : Raw) (hp : 0 < d.φ) (hφ : d.φ < Real.pi/3) :
    ‖endpointW d‖ ≤ 1 + 2 * Real.sin (d.φ/2) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith : 0 ≤ d.φ/2) (by linarith [Real.pi_pos] : d.φ/2 ≤ Real.pi)
  have hh := ep_shift (d.φ/2) (d.φ/2)
  rw [show d.φ/2+d.φ/2=d.φ by ring, sub_self, U_zero] at hh
  have he : endpointW d = U d.θ + (U d.φ-1) := by unfold endpointW; ring
  rw [he]
  calc
    _ ≤ ‖U d.θ‖ + ‖U d.φ-1‖ := norm_add_le _ _
    _ = _ := by rw [norm_U, hh, norm_mul, norm_mul, norm_U, Complex.norm_I,
                one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

private theorem ep_sin_linear (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ Real.pi/6) :
    b ≤ (11/10:ℝ)*Real.sin b := by
  have h := Real.sin_ge_sub_cube h0
  have hb : b ≤  53/100 := by linarith [Real.pi_lt_d2]
  have hbb : b*b ≤ (53/100:ℝ)^2 := by nlinarith
  have hm := mul_nonneg h0 (sub_nonneg.mpr hbb)
  nlinarith

set_option maxHeartbeats 800000 in
theorem endpoint_large (d : Raw) (g : Good d) (hs : d.flip=false)
    (hB : d.B < d.θ) (hC : d.θ ≤ d.C) (hk : d.θ-d.φ < 2*Real.pi/3)
    (hW : 2*Real.sin (d.φ/2) ≤ d.c*‖endpointW d‖) : False := by
  have hc := d.hc
  change Real.pi+d.φ-d.θ < d.θ at hB
  change d.θ ≤ Real.pi-d.φ at hC
  have ht : Real.pi/2 < d.θ := by linarith [g.p0]
  have hφ : d.φ < Real.pi/3 := by linarith
  have hφ2 : 2*d.φ < d.θ := by linarith
  let k := d.θ-d.φ
  let b := d.φ/2
  let s := Real.sin b
  let G := Real.arcsin (d.c/2)
  let a := Real.arcsin (d.c*Real.cos (k/2))
  have hk0 : 0 < k := by dsimp [k]; linarith [g.pt]
  have hk1 : k < 2*Real.pi/3 := hk
  have hb0 : 0 < b := by dsimp [b]; linarith [g.p0]
  have hb1 : b < Real.pi/6 := by dsimp [b]; linarith
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hs1 : s ≤ 1/2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hb1.le
  have hcosk : (1/2:ℝ) ≤ Real.cos (k/2) := by
    rw [← Real.cos_pi_div_three]
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      (by linarith)).le
  have hsinφ : Real.sin d.φ ≤ Real.cos (k/2) := by
    rw [← Real.cos_pi_div_two_sub]
    apply Real.cos_le_cos_of_nonneg_of_le_pi <;> dsimp [k] at * <;> linarith [Real.pi_pos]
  have hG0 : 0 ≤ G := Real.arcsin_nonneg.mpr (by linarith [d.hc])
  have hG1 : G ≤ Real.pi/6 := by
    rw [← Real.arcsin_sin (x := Real.pi/6) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), Real.sin_pi_div_six]
    exact Real.arcsin_le_arcsin (by linarith [d.hc1])
  have hsG : Real.sin G = d.c/2 := Real.sin_arcsin (by linarith [d.hc]) (by linarith [d.hc1])
  have hcosG : d.c*Real.sqrt 3/2 ≤ Real.cos G := by
    have hsq := Real.sin_sq_add_cos_sq G
    rw [hsG] at hsq
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have hh : d.c^2 ≤ 1 := by nlinarith [d.hc, d.hc1]
    have hn : 0 ≤ Real.cos G := Real.cos_arcsin_nonneg _
    have hcn : 0 ≤ d.c*Real.sqrt 3/2 := by positivity
    apply (sq_le_sq₀ hcn hn).mp
    rw [div_pow,mul_pow,hr]
    nlinarith
  have ha0 : 0 < a := by
    dsimp [a]
    apply Real.arcsin_pos.mpr
    exact mul_pos d.hc (by linarith)
  have harg : d.c*Real.cos (k/2) < 1 := by
    have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (k/2)) d.hc.le
    linarith [g.c1]
  have hsa : Real.sin a = d.c*Real.cos (k/2) :=
    Real.sin_arcsin (by nlinarith [mul_nonneg d.hc.le (show 0 ≤ Real.cos (k/2) by linarith)]) harg.le
  have ha1 : a < (Real.pi-k)/2 := by
    have hh : a < Real.pi/2 - k/2 := by
      rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith [Real.pi_pos], by linarith⟩, Real.sin_pi_div_two_sub]
      nlinarith [mul_pos (show 0 < 1-d.c by linarith [g.c1])
        (show 0 < Real.cos (k/2) by linarith)]
    linarith
  have haG : a - G ≤ (2*Real.pi/3-k)/2 := by
    let q := Real.pi/3-k/2
    have hq : 0 ≤ q := by dsimp [q]; linarith
    have hq2 : q ≤ Real.pi/3 := by dsimp [q]; linarith
    have hqS : 0 ≤ Real.sin q :=
      Real.sin_nonneg_of_nonneg_of_le_pi hq (by linarith [Real.pi_pos])
    have hargl : d.c*Real.cos (k/2) ≤ Real.sin (G+q) := by
      rw [Real.sin_add, hsG, show k/2=Real.pi/3-q by dsimp [q]; ring,
        Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcosG) hqS]
    have h0 : a ≤ G+q :=
      (Real.arcsin_le_iff_le_sin
        ⟨by nlinarith [mul_nonneg d.hc.le (show 0 ≤ Real.cos (k/2) by linarith)], harg.le⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩).mpr hargl
    dsimp [q] at h0
    linarith
  have hratio : (11/10:ℝ)*‖endpointW d‖ ≤ 1+2*Real.cos (k/2) := by
    have hw := ep_W_bound d g.p0 hφ
    change ‖endpointW d‖ ≤ 1+2*s at hw
    by_cases h : s ≤ 2/5
    · linarith
    · have hc : (4/5:ℝ) ≤ Real.cos b := by
        have hh := (Real.cos_lt_cos_of_nonneg_of_le_pi hb0.le
          (by linarith [Real.pi_pos] : Real.pi/6 ≤ Real.pi) hb1)
        rw [Real.cos_pi_div_six] at hh
        have hh' := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
        nlinarith [Real.sqrt_nonneg 3]
      have hss : Real.sin d.φ = 2*s*Real.cos b := by
        rw [show d.φ=2*b by dsimp [b]; ring, Real.sin_two_mul]
      have hm := mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr hc)
      rw [hss] at hsinφ
      nlinarith
  have hsum : a+G > (3*d.φ-d.θ)/2 := by
    have hsa' := Real.sin_le ha0.le
    have hsG' := Real.sin_le hG0
    rw [hsa] at hsa'
    rw [hsG] at hsG'
    have hW' : 2*s ≤ d.c*‖endpointW d‖ := hW
    have hb' := ep_sin_linear b hb0.le hb1.le
    have hm := mul_le_mul_of_nonneg_left hratio d.hc.le
    have hn := mul_le_mul_of_nonneg_left hW' (by norm_num : (0:ℝ)≤11/10)
    have hbA : b ≤ a+G := by linarith
    dsimp [b] at hbA
    linarith
  have hw : d.w = Real.pi/2-G := Real.arccos_eq_pi_div_two_sub_arcsin _
  let t := (d.θ+3*d.φ-Real.pi)/2-a
  let γ := (k-Real.pi)/2+a
  have htlo : 2*d.θ-2*Real.pi+d.w < t := by
    dsimp [t]; rw [hw]; dsimp [k] at haG
    linarith
  have hthi : t < d.θ-d.w := by dsimp [t]; rw [hw]; linarith
  let x := U t
  have hR1 : d.r x = U (t-d.θ) := by
    simp only [Raw.r, x, ← U_add]
    congr 1
    ring
  have hR2 : d.r (d.r x)=U (t-2*d.θ) := by
    rw [hR1]
    simp only [Raw.r, ← U_add]
    congr 1
    ring
  have hu : d.A (d.h (d.r x)) := by
    apply d.takeH (by rw [hR1,norm_U])
    · rw [hR1]; exact d.notA (ep_cosOutNeg d (by linarith [d.ht]) (by linarith))
    · rw [hR2]; exact d.notA (ep_cosOutNeg d (by linarith) (by linarith [d.ht]))
  have hY : d.h (d.R (d.h (d.r x))) = U γ := by
    have e : d.h (d.R (d.h (d.r x))) =
        U (t-2*d.φ)+(d.c : ℂ)*(1+U k) := by
      simp only [Raw.h, Raw.R, Raw.r, hs, rev_false, x]
      calc
        _ = (d.c:ℂ)+(U (-d.φ)*U d.θ)*(d.c:ℂ) +
              (U (-d.φ)*(U d.θ*U (-d.θ))*U (-d.φ))*U t := by ring
        _ = _ := by
          rw [U_mul_neg,mul_one,← U_add,← U_add,← U_add]
          rw [show -d.φ+d.θ=k by dsimp [k]; ring,
            show -d.φ+-d.φ+t=t-2*d.φ by ring]
          ring
    rw [e]
    have e1 : U γ-U (t-2*d.φ) =
      U (k/2-Real.pi/2) * ((2*Real.sin a:ℝ):ℂ) * I := by
      have hp : γ = k/2-Real.pi/2+a := by dsimp [γ]; ring
      have hq : t-2*d.φ = k/2-Real.pi/2-a := by dsimp [t,k]; ring
      rw [hp,hq]; exact ep_shift (k/2-Real.pi/2) a
    rw [hsa] at e1
    have e2 : U (k/2-Real.pi/2) * I = U (k/2) := by
      have hU : U (Real.pi/2) = I := by apply Complex.ext <;> simp [U_re,U_im]
      rw [← hU, ← U_add]
      congr 1
      ring
    have e3 : (1:ℂ)+U k = U (k/2)*((2*Real.cos (k/2):ℝ):ℂ) := by
      have z : U (k/2)+U (-(k/2)) = ((2*Real.cos (k/2):ℝ):ℂ) := by
        apply Complex.ext
        · simp only [Complex.add_re,U_re,Real.cos_neg,Complex.ofReal_re]; ring
        · simp only [Complex.add_im,U_im,Real.sin_neg,Complex.ofReal_im,add_neg_cancel]
      rw [← z,mul_add,U_mul_neg,← U_add,show k/2+k/2=k by ring,add_comm]
    rw [e3]
    push_cast at e1 ⊢
    calc
      _ = U (t-2*d.φ) + U (k/2-Real.pi/2)*((2*d.c*Real.cos (k/2):ℝ):ℂ)*I := by
        push_cast
        rw [mul_right_comm (U (k/2-Real.pi/2)), e2]
        ring
      _ = _ := by push_cast at e1 ⊢; linear_combination -e1
  have hAY : d.A (U γ) := by
    apply d.takeA (by rw [norm_U])
    · have e : d.r (U γ)=U (γ-d.θ) := by simp only [Raw.r, ← U_add]; congr 1; ring
      rw [e]
      apply d.notA
      apply ep_cosOutNeg d <;> dsimp [γ, k] <;> rw [hw] <;> linarith [Real.pi_pos]
    · exact d.notH (ep_cosOutH d
        (by dsimp [γ,k]; rw [hw]; linarith)
        (by dsimp [γ,k]; rw [hw]; linarith [Real.pi_pos]))
  exact d.noRH hu hAY (by
    change d.R (d.h (d.r x)) = d.H (U γ)
    rw [← hY, Raw.Hh])

end M119
end

open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

theorem ep_iPlus (t v : ℝ) (hv : 0 < v) (h : 0 < Real.sin t+v/2) :
    1 < ‖U t+ (v:ℂ)*I‖ := by
  have hx := Complex.sq_norm (U t+(v:ℂ)*I)
  have hy := Real.sin_sq_add_cos_sq t
  have hz := norm_nonneg (U t+(v:ℂ)*I)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    U_re, U_im] at hx
  nlinarith [mul_pos hv h]

set_option maxHeartbeats 800000 in
theorem endpoint_strict (d : Raw) (g : Good d) (hs : d.flip=false)
    (hB : d.B < d.θ) (hC : d.θ ≤ d.C) (hk : d.θ-d.φ < 2*Real.pi/3)
    (hW : d.c*‖endpointW d‖ < 2*Real.sin (d.φ/2)) : False := by
  have hc := d.hc
  change Real.pi+d.φ-d.θ < d.θ at hB
  change d.θ ≤ Real.pi-d.φ at hC
  have ht : Real.pi/2 < d.θ := by linarith [g.p0]
  have hφ : d.φ < Real.pi/3 := by linarith
  have hφ2 : 2*d.φ < d.θ := by linarith
  let k := d.θ-d.φ
  let b := d.φ/2
  let s := Real.sin b
  let W := endpointW d
  let m := ‖W‖
  let σ := Complex.arg W
  let ζ := Real.arcsin (d.c*m/2)
  let ε := d.θ-(Real.pi+d.φ)/2
  let t := σ-Real.pi/2-ζ
  let tY := σ-Real.pi/2+ζ-d.φ
  let x := U t
  let y := U tY
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by dsimp [b]; linarith [g.p0])
    (by dsimp [b]; linarith [Real.pi_pos])
  have hs1 : s ≤ 1/2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by dsimp [b]; linarith [g.p0,Real.pi_pos])
      (by linarith [Real.pi_pos]) (by dsimp [b]; linarith)
  have hWim : 0 < W.im := by
    simp only [W, endpointW, Complex.sub_im, Complex.add_im, Complex.one_im, U_im, sub_zero]
    exact add_pos (Real.sin_pos_of_pos_of_lt_pi g.p0 (by linarith [Real.pi_pos]))
      (Real.sin_pos_of_pos_of_lt_pi d.ht g.tp)
  have hWne : W ≠ 0 := by
    intro he
    rw [he, Complex.zero_im] at hWim
    linarith
  have hm : 0 < m := norm_pos_iff.mpr hWne
  have hσ0 : 0 < σ := by
    have hr : 0 ≤ σ := Complex.arg_nonneg_iff.mpr hWim.le
    by_contra hn
    have hz : σ=0 := by linarith
    exact hWim.ne' (Complex.arg_eq_zero_iff.mp hz).2
  have hσ1 : σ < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hWim.ne')
  have hWrep : (m:ℂ)*U σ = W := Complex.norm_mul_exp_arg_mul_I W
  have h_im (u : ℝ) : (U (-u)*W).im = m*Real.sin (σ-u) := by
    rw [← hWrep, mul_left_comm, ← U_add, show -u+σ=σ-u by ring]
    simp [Complex.mul_im,U_im]
  have hc0 : 2*d.φ < σ := by
    have he : U (-(2*d.φ))*W = U (-d.φ)+U (d.θ-2*d.φ)-U (-(2*d.φ)) := by
      simp only [W, endpointW, mul_sub, mul_add, mul_one, ← U_add]
      rw [show -(2*d.φ)+d.φ= -d.φ by ring, show -(2*d.φ)+d.θ=d.θ-2*d.φ by ring]
    have hsin : Real.sin d.φ < Real.sin (2*d.φ) := by
      have hh := Real.sin_sub_sin (2*d.φ) d.φ
      rw [show (2*d.φ+d.φ)/2=3*d.φ/2 by ring,
        show (2*d.φ-d.φ)/2=d.φ/2 by ring] at hh
      have hc := Real.cos_pos_of_mem_Ioo
        (x:=3*d.φ/2) ⟨by linarith [g.p0,Real.pi_pos],by linarith⟩
      nlinarith [mul_pos hc hs0]
    have ht' : 0 < Real.sin (d.θ-2*d.φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [g.p0,g.tp])
    have hproj := h_im (2*d.φ)
    rw [he] at hproj
    simp only [Complex.sub_im,Complex.add_im,U_im,Real.sin_neg] at hproj
    by_contra hn
    have hn' : Real.sin (σ-2*d.φ) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le hn']
  have hc1 : σ < d.θ := by
    have he : U (-d.θ)*W = U (d.φ-d.θ)+1-U (-d.θ) := by
      simp only [W, endpointW, mul_sub, mul_add, mul_one, U_neg_mul, ← U_add]
      rw [show -d.θ+d.φ=d.φ-d.θ by ring, neg_add_cancel, U_zero]
    have hh : Real.sin d.θ < Real.sin (d.θ-d.φ) := by
      rw [← Real.sin_pi_sub d.θ]
      have ht0 : Real.pi-d.θ < Real.pi/2 := by linarith
      by_cases hq : d.θ-d.φ ≤ Real.pi/2
      · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos,g.tp]) hq (by linarith)
      · rw [← Real.sin_pi_sub (d.θ-d.φ)]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [g.tp,Real.pi_pos])
          (by linarith) (by linarith [g.p0])
    have hp := h_im d.θ
    rw [he] at hp
    simp only [Complex.sub_im,Complex.add_im,Complex.one_im,U_im,Real.sin_neg,add_zero] at hp
    rw [show d.φ-d.θ = -(d.θ-d.φ) by ring, Real.sin_neg] at hp
    by_contra hn
    have hn' : 0 ≤ Real.sin (σ-d.θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [d.ht])
    nlinarith [mul_nonneg hm.le hn']
  have hζ0 : 0 < ζ := Real.arcsin_pos.mpr (by positivity)
  have hsmall : d.c*m/2 < s := by change d.c*m < 2*s at hW; linarith
  have hζ1 : ζ < b := by
    change Real.arcsin (d.c*m/2) < b
    rw [Real.arcsin_lt_iff_lt_sin' ⟨by dsimp [b]; linarith [g.p0,Real.pi_pos],
      by dsimp [b]; linarith [Real.pi_pos]⟩]
    exact hsmall
  have hsinζ : Real.sin ζ = d.c*m/2 :=
    Real.sin_arcsin (by linarith only [mul_nonneg hc.le hm.le]) (by linarith)
  have hmember (u : ℝ) (hu₁ : -Real.pi/2+d.φ < u) (hu₂ : u < d.θ-Real.pi/2) :
      d.A (U u) := by
    apply d.takeA (by rw [norm_U])
    · have he : d.r (U u)=U (u-d.θ) := by
        simp only [Raw.r, ← U_add]; congr 1; ring
      rw [he]
      exact d.notA (ep_cosOutNeg d (by linarith [g.wp,g.tp,g.p0,Real.pi_pos])
        (by linarith [g.wp]))
    · exact d.notH (ep_cosOutH d (by linarith [g.wp])
        (by linarith [g.wp, g.tp,g.p0,Real.pi_pos]))
  have hx : d.A x := hmember t (by dsimp [t,b] at *; linarith)
    (by dsimp [t]; linarith)
  have hy : d.A y := hmember tY (by dsimp [tY]; linarith)
    (by dsimp [tY,b] at *; linarith)
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < Real.pi := by dsimp [ε]; linarith [g.p0,Real.pi_pos]
  have heS : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 hε1
  have hpq : U (-(ε+Real.pi/2))*W =
      U b + ((2*s:ℝ):ℂ)*I*U (-k) := by
    have h := ep_shift b b
    rw [show b+b=d.φ by dsimp [b]; ring, sub_self, U_zero] at h
    have he : W=U d.θ+(U d.φ-1) := by simp only [W,endpointW]; ring
    rw [he,h,mul_add,← U_add,
      show -(ε+Real.pi/2)+d.θ=b by dsimp [ε,b]; ring]
    have ek : -(ε+Real.pi/2)+b= -k := by dsimp [ε,b,k]; ring
    calc
      _ = U b + (((2*s:ℝ):ℂ)*I)*(U (-(ε+Real.pi/2))*U b) := by ring
      _ = _ := by rw [← U_add,ek]
  have hre : (U (-(ε+Real.pi/2))*W).re =
      Real.cos b + 2*s*Real.sin k := by
    rw [hpq]
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,U_re,U_im,Real.sin_neg]
  have him : (U (-(ε+Real.pi/2))*W).im =
      s*(1+2*Real.cos k) := by
    rw [hpq]
    simp [Complex.mul_re,Complex.mul_im,Complex.add_im,U_re,U_im,Real.cos_neg,Complex.sin_ofReal_re]
    ring
  have hmultip : m * Real.sin (t-ε) =
       s*(1+2*Real.cos k)*Real.cos ζ -
       (Real.cos b+2*s*Real.sin k)*Real.sin ζ := by
    have h : (m:ℂ)*U (t-ε) = (U (-(ε+Real.pi/2))*W)*U (-ζ) := by
      rw [← hWrep]
      simp only [← mul_assoc]
      calc
        _ = U (t-ε)*(m:ℂ) := mul_comm _ _
        _ = U (-(ε+Real.pi/2)+σ+-ζ)*(m:ℂ) := by
          congr 2
          dsimp [t]
          ring
        _ = _ := by
          rw [U_add,U_add]
          ring
    have he := congrArg Complex.im h
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      U_im,U_re,Real.sin_neg,Real.cos_neg,hre,him] at he
    linarith
  have hP : Real.cos b + 2*s*Real.sin k - 2*Real.sin ε =
      Real.cos b*(1+2*Real.cos k) := by
    have he : ε=k+b-Real.pi/2 := by dsimp [ε,k,b]; ring
    rw [he,Real.sin_sub_pi_div_two,Real.cos_add]
    dsimp [s]
    ring
  have hPpos : 0 < 1+2*Real.cos k := by
    have hh : Real.cos (2*Real.pi/3) < Real.cos k :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by dsimp [k]; linarith [g.pt])
        (by linarith [Real.pi_pos]) hk
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring, Real.cos_pi_sub,Real.cos_pi_div_three] at hh
    linarith
  have hF : 0 < Real.sin (t-ε)+d.c*Real.sin ε := by
    have hp : 0 < s*Real.cos ζ-Real.cos b*Real.sin ζ := by
      rw [show s*Real.cos ζ-Real.cos b*Real.sin ζ=Real.sin (b-ζ) by
        rw [Real.sin_sub]]
      apply Real.sin_pos_of_pos_of_lt_pi <;> dsimp [b] at * <;> linarith [Real.pi_pos]
    have hb := mul_pos hPpos hp
    have he : m*(Real.sin (t-ε)+d.c*Real.sin ε) =
        (1+2*Real.cos k)*(s*Real.cos ζ-Real.cos b*Real.sin ζ) := by
      rw [mul_add,hmultip]
      linear_combination -Real.sin ζ*hP - 2*Real.sin ε*hsinζ
    rw [← he] at hb
    exact pos_of_mul_pos_right hb hm.le
  have honly : ¬ d.A (d.r (d.r (d.H x))) := by
    apply d.notA
    have e1 : d.r (d.r (d.H x))-(d.c:ℂ)=
        U (d.φ-2*d.θ)*(x- (d.c:ℂ)*(1+U (2*d.θ-d.φ))) := by
      simp only [Raw.r,Raw.H,hs,rev_false,← mul_assoc,← U_add]
      have h1 : -d.θ + (-d.θ + d.φ) = d.φ-2*d.θ := by ring
      rw [h1]
      have hh : U (d.φ-2*d.θ)*U (2*d.θ-d.φ)=1 := by
        rw [← U_add,show d.φ-2*d.θ+(2*d.θ-d.φ)=0 by ring,U_zero]
      calc
        _ = U (d.φ-2*d.θ)*(x-(d.c:ℂ))-(d.c:ℂ)*(U (d.φ-2*d.θ)*U (2*d.θ-d.φ)) := by rw [hh,mul_one]
        _ = _ := by ring
    rw [e1, norm_mul,norm_U,one_mul]
    have hs2 : 1+U (2*d.θ-d.φ) = -(U ε * ((2*Real.sin ε:ℝ):ℂ)*I) := by
      rw [show 2*d.θ-d.φ=Real.pi+2*ε by dsimp [ε]; ring,U_add,U_pi]
      have h := ep_shift ε ε
      rw [show ε+ε=2*ε by ring,sub_self,U_zero] at h
      linear_combination -h
    rw [hs2]
    have hu : x-(d.c:ℂ)*(-(U ε*((2*Real.sin ε:ℝ):ℂ)*I)) =
        U ε*(U (t-ε)+((2*d.c*Real.sin ε:ℝ):ℂ)*I) := by
      rw [mul_add,← U_add,show ε+(t-ε)=t by ring]
      dsimp [x]
      push_cast
      ring
    rw [hu,norm_mul,norm_U,one_mul]
    exact ep_iPlus _ _ (by positivity) (by nlinarith)
  have hu : d.A (d.h (d.r (d.H x))) :=
    d.takeH (by rw [Raw.norm_r,Raw.norm_H]; exact d.lens hx)
      (by
        intro h
        exact d.noRH h hx (d.Rr (d.H x))) honly
  have hyEq : d.h (d.R (d.h (d.r (d.H x)))) = y := by
    have hA : d.h (d.r (d.H x)) = U (-d.θ)*x+(d.c:ℂ)*(1-U (-d.θ)) := by
      simp only [Raw.h,Raw.r,Raw.H,hs,rev_false,← mul_assoc,← U_add]
      rw [show -d.φ + (-d.θ + d.φ)= -d.θ by ring]
      ring
    rw [hA]
    have hB : d.h (d.R (U (-d.θ)*x+(d.c:ℂ)*(1-U (-d.θ)))) =
        U (-d.φ)*(x+(d.c:ℂ)*W) := by
      simp only [Raw.h,Raw.R,hs,rev_false,W,endpointW]
      calc
        _ = (d.c:ℂ)*(U (-d.φ)*U d.φ)+U (-d.φ)*
            ((U d.θ*U (-d.θ))*x + U d.θ*(d.c:ℂ)
               - (U d.θ*U (-d.θ))*(d.c:ℂ)) := by rw [U_neg_mul,mul_one]; ring
        _ = _ := by
          simp only [U_neg_mul d.φ,U_mul_neg d.θ]
          linear_combination -(d.c : ℂ) * (U_neg_mul d.φ)
    rw [hB]
    have hD : U (σ-Real.pi/2+ζ)-x = (d.c:ℂ)*W := by
      have hh := ep_shift (σ-Real.pi/2) ζ
      rw [show U (σ-Real.pi/2-ζ)=x by rfl] at hh
      have hi : U (-(Real.pi/2)) = -I := by apply Complex.ext <;> simp [U_re,U_im,Real.cos_neg,Real.sin_neg]
      have hhU : U (σ-Real.pi/2) = U σ*(-I) := by rw [U_sub,hi]
      have he : U (σ-Real.pi/2+ζ)-x= U σ*(-I)*((2*Real.sin ζ:ℝ):ℂ)*I := hh.trans (by rw [hhU])
      rw [hsinζ] at he
      push_cast at he
      have e : U σ * -I * (2*((d.c:ℂ)*(m:ℂ)/2))*I = (d.c:ℂ)*W := by
        rw [← hWrep]
        have hI : I*I = (-1:ℂ) := Complex.I_mul_I
        linear_combination -((d.c:ℂ)*(m:ℂ)*U σ)*hI
      rwa [e] at he
    rw [← hD,show x + (U (σ-Real.pi/2+ζ)-x) = U (σ-Real.pi/2+ζ) by ring, ← U_add]
    dsimp [y,tY]
    congr 1
    ring
  exact d.noRH hu hy (by
    change d.R (d.h (d.r (d.H x))) = d.H y
    rw [← hyEq, Raw.Hh])

theorem endpoint (d : Raw) (g : Good d) (hs : d.flip=false)
    (h : d.θ=d.B ∧ d.θ<d.C ∨
      d.B<d.θ ∧ d.θ≤d.C ∧ d.θ-d.φ<2*Real.pi/3) : False := by
  rcases h with ⟨hb,hc⟩|⟨hb,hc,hk⟩
  · exact endpoint_tie d g hs hb hc
  · by_cases hh : 2*Real.sin (d.φ/2) ≤ d.c*‖endpointW d‖
    · exact endpoint_large d g hs hb hc hk hh
    · exact endpoint_strict d g hs hb hc hk (lt_of_not_ge hh)
end M119
end
end

/-! ## A simultaneous inside-outside witness -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

def rotPow (δ k : ℝ) : ℂ := U (k * δ)

namespace rotPow

@[simp] theorem zero (δ : ℝ) : rotPow δ 0 = 1 := by simp [rotPow]
@[simp] theorem norm (δ k : ℝ) : ‖rotPow δ k‖ = 1 := norm_U _
theorem mul (δ a b : ℝ) : rotPow δ a * rotPow δ b = rotPow δ (a + b) := by
  unfold rotPow
  rw [← U_add, add_mul]
theorem re (δ k : ℝ) : (rotPow δ k).re = Real.cos (k * δ) := U_re _
theorem im (δ k : ℝ) : (rotPow δ k).im = Real.sin (k * δ) := U_im _

end rotPow

set_option maxHeartbeats 1000000 in
theorem halfGeom (δ c : ℝ) (hd : 0 < δ) (hu : δ ≤ Real.pi/6)
    (hc : 0 < c) (hcu : c < 1) :
    ∃ X : ℂ, ‖X‖ ≤ 1 ∧
      (‖rotPow δ (-2) * ((c : ℂ)-X)‖ ≤ 1 ∧
        1 < ‖rotPow δ (-2) * ((c : ℂ)-X) + rotPow δ 1 * c‖ ∧
        1 < ‖rotPow δ (-2) * ((c : ℂ)-X) + rotPow δ (-1) * c‖) ∧
      (‖(c : ℂ) + rotPow δ 3 * X‖ ≤ 1 ∧
        1 < ‖(c : ℂ) + rotPow δ 3 * X + rotPow δ 1 * c‖ ∧
        1 < ‖(c : ℂ) + rotPow δ 3 * X + rotPow δ (-1) * c‖) ∧
      (‖(1-rotPow δ 2)*(c : ℂ) + rotPow δ 4 * X‖ ≤ 1 ∧
        1 < ‖(1-rotPow δ 2)*(c : ℂ) + rotPow δ 4 * X + rotPow δ 1 * c‖ ∧
        1 < ‖(1-rotPow δ 2)*(c : ℂ) + rotPow δ 4 * X + rotPow δ (-1) * c‖) := by
  let p := rotPow δ
  have pm (a b : ℝ) : p a * p b = p (a+b) := rotPow.mul _ _ _
  have pn (a : ℝ) : ‖p a‖ = 1 := rotPow.norm _ _
  have pp0 : p 0 = 1 := rotPow.zero _
  have pim (a : ℝ) : (p a).im = Real.sin (a*δ) := rotPow.im _ _
  have pre (a : ℝ) : (p a).re = Real.cos (a*δ) := rotPow.re _ _
  have pm10 : p 1 * p (-1) = 1 := by rw [pm]; norm_num [pp0]
  have sinlt {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi/2) (hxy : x < y) :
      Real.sin x < Real.sin y :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos],hy⟩ hxy
  have hsin1 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])
  have hsin12 : Real.sin δ < Real.sin (2*δ) := sinlt hd.le (by linarith) (by linarith)
  have hsin13 : Real.sin δ < Real.sin (3*δ) := sinlt hd.le (by linarith) (by linarith)
  have hsin4 : Real.sin (2*δ) ≤ Real.sin (4*δ) := by
    have hcos := Real.cos_nonneg_of_mem_Icc (x := 3*δ) ⟨by linarith [Real.pi_pos],by linarith⟩
    have hh : Real.sin (4*δ) - Real.sin (2*δ) = 2 * Real.sin δ * Real.cos (3*δ) := by
      rw [Real.sin_sub_sin, show (4*δ-2*δ)/2=δ by ring,
        show (4*δ+2*δ)/2=3*δ by ring]
    nlinarith [mul_nonneg hsin1.le hcos]
  have hsin3 : Real.sin (3*δ) - Real.sin δ ≤ Real.sin (2*δ) := by
    have hh : Real.sin (3*δ) - Real.sin δ = 2 * Real.sin δ * Real.cos (2*δ) := by
      rw [Real.sin_sub_sin, show (3*δ-δ)/2=δ by ring,
        show (3*δ+δ)/2=2*δ by ring]
    have hc1 : Real.cos (2*δ) ≤ Real.cos δ :=
      Real.antitoneOn_cos (by constructor <;> linarith [Real.pi_pos])
        (by constructor <;> linarith [Real.pi_pos]) (by linarith)
    rw [hh, Real.sin_two_mul]
    nlinarith [mul_nonneg hsin1.le (sub_nonneg.mpr hc1)]
  have hsinBound : 2 * Real.sin δ ≤ 1 := by
    have hh := Real.strictMonoOn_sin.monotoneOn
      (show δ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
      (show Real.pi/6 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩) hu
    rw [Real.sin_pi_div_six] at hh
    linarith
  let b := c * Real.sin (2*δ)
  let s := Real.sqrt (1-c^2+b^2)-b
  have hb : 0 ≤ b := mul_nonneg hc.le (hsin1.trans hsin12).le
  have ha : 0 ≤ 1-c^2+b^2 := by nlinarith
  have hsqrt := Real.sq_sqrt ha
  have hs : 0 < s := by
    dsimp [s]
    by_contra! h
    have h' := sub_nonpos.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h')
      (add_nonneg hb (Real.sqrt_nonneg (1-c^2+b^2))), sq_nonneg b]
  have href : s^2+c^2+2*s*c*Real.sin (2*δ)=1 := by
    rw [show 2*s*c*Real.sin (2*δ) = 2*s*b by dsimp [b]; ring]
    dsimp [s]
    nlinarith [hsqrt]
  let X := -Complex.I * p (-1) * (s : ℂ)
  have hcalc (w : ℂ) : ‖X-(c : ℂ)*w‖^2 =
      s^2+c^2*‖w‖^2+2*s*c*(p 1*w).im := by
    have hX : p 1 * X = -(s : ℂ) * I := by
      dsimp [X]
      calc
        p 1 * (-I * p (-1) * (s : ℂ)) = (p 1*p (-1)) * (-(s : ℂ)*I) := by ring
        _ = _ := by rw [pm10, one_mul]
    have h₁ : ‖p 1 * (X-(c : ℂ)*w)‖ = ‖X-(c : ℂ)*w‖ := by rw [norm_mul, pn, one_mul]
    have h₂ : p 1 * (X-(c : ℂ)*w) = -(s : ℂ)*I-(c : ℂ)*(p 1*w) := by
      rw [mul_sub,hX]
      ring
    have h₃ : ‖p 1*w‖ = ‖w‖ := by rw [norm_mul,pn,one_mul]
    have calcNorm (v : ℂ) : ‖-(s : ℂ)*I-(c : ℂ)*v‖^2 =
        s^2+c^2*‖v‖^2+2*s*c*v.im := by
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [← h₁,h₂,calcNorm,h₃]
  have inside (w : ℂ) (hn : ‖w‖ ≤ 1) (hi : (p 1*w).im ≤ Real.sin (2*δ)) :
      ‖X-(c : ℂ)*w‖ ≤ 1 := by
    have hn' : ‖w‖^2 ≤ 1 := by nlinarith [norm_nonneg w]
    have hl := mul_le_mul_of_nonneg_left hn' (sq_nonneg c)
    have hr := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*s*c)
    have hh := hcalc w
    nlinarith [norm_nonneg (X-(c : ℂ)*w)]
  have outside (w : ℂ) (hn : 1 ≤ ‖w‖) (hi : Real.sin (2*δ) < (p 1*w).im) :
      1 < ‖X-(c : ℂ)*w‖ := by
    have hn' : 1 ≤ ‖w‖^2 := by nlinarith [norm_nonneg w]
    have hl := mul_le_mul_of_nonneg_left hn' (sq_nonneg c)
    have hr := mul_lt_mul_of_pos_left hi (by positivity : 0 < 2*s*c)
    have hh := hcalc w
    nlinarith [norm_nonneg (X-(c : ℂ)*w)]
  have hi0 : ‖X‖ ≤ 1 := by
    simpa using inside 0 (by simp) (by simpa using (hsin1.trans hsin12).le)
  have hi1 : ‖X-(c : ℂ)*1‖ ≤ 1 := by
    apply inside _ (by simp)
    rw [mul_one,pim,one_mul]
    exact hsin12.le
  have hi2 : ‖X-(c : ℂ)*(-p (-3))‖ ≤ 1 := by
    apply inside _ (by rw [norm_neg,pn])
    rw [mul_neg,pm]
    norm_num [Complex.neg_im,pim,Real.sin_neg]
  have subnorm : ‖p 2-1‖^2 = 4 * (Real.sin δ)^2 := by
    have h11 : p 1*p 1=p 2 := by rw [pm]; norm_num
    have eq : p 2-1 = p 1*(p 1-p (-1)) := by rw [mul_sub,h11,pm10]
    rw [eq,norm_mul,pn,one_mul]
    simp [Complex.sq_norm, Complex.normSq_apply, pre,pim,Real.cos_neg,Real.sin_neg] <;> ring
  have hi3 : ‖X-(c : ℂ)*(p (-2)-p (-4))‖ ≤ 1 := by
    apply inside
    · have eq : p (-2)-p (-4)=p (-4)*(p 2-1) := by
        rw [mul_sub,pm,mul_one]
        norm_num
      rw [eq,norm_mul,pn,one_mul]
      nlinarith [subnorm,norm_nonneg (p 2-1)]
    · rw [mul_sub,pm,pm]
      norm_num [Complex.sub_im,pim,Real.sin_neg]
      linarith [hsin3]
  have addnorm (a : ℝ) (ha : 0 ≤ a) (ha' : a*δ ≤ Real.pi/2) : 1 ≤ ‖1+p a‖ := by
    have hcos := Real.cos_nonneg_of_mem_Icc (x := a*δ) ⟨by nlinarith [Real.pi_pos],ha'⟩
    have eq : ‖1+p a‖^2 = 2+2*Real.cos (a*δ) := by
      simp [Complex.sq_norm, Complex.normSq_apply, pre,pim]
      nlinarith [Real.sin_sq_add_cos_sq (a*δ)]
    nlinarith [norm_nonneg (1+p a)]
  have ho1 : 1 < ‖X-(c : ℂ)*(1+p 1)‖ := by
    apply outside _ (addnorm 1 (by norm_num) (by linarith))
    rw [mul_add, mul_one,pm]
    norm_num [Complex.add_im,pim]
    linarith
  have ho2 : 1 < ‖X-(c : ℂ)*(1+p 3)‖ := by
    apply outside _ (addnorm 3 (by norm_num) (by linarith))
    rw [mul_add, mul_one,pm]
    norm_num [Complex.add_im,pim]
    linarith
  have ho3 : 1 < ‖X-(c : ℂ)*(-p (-3)-p (-2))‖ := by
    apply outside
    · have eq : -p (-3)-p (-2)=-(p (-3)*(1+p 1)) := by
        rw [mul_add,mul_one,pm]
        ring_nf
      rw [eq,norm_neg,norm_mul,pn,one_mul]
      exact addnorm 1 (by norm_num) (by linarith)
    · rw [mul_sub,mul_neg,pm,pm]
      norm_num [Complex.sub_im,Complex.neg_im,pim,Real.sin_neg]
      linarith
  have ho4 : 1 < ‖X-(c : ℂ)*(-p (-3)-p (-4))‖ := by
    apply outside
    · have eq : -p (-3)-p (-4)=-(p (-4)*(1+p 1)) := by
        rw [mul_add,mul_one,pm]
        ring_nf
      rw [eq,norm_neg,norm_mul,pn,one_mul]
      exact addnorm 1 (by norm_num) (by linarith)
    · rw [mul_sub,mul_neg,pm,pm]
      norm_num [Complex.sub_im,Complex.neg_im,pim,Real.sin_neg]
      linarith
  have ho5 : 1 < ‖X-(c : ℂ)*(p (-2)-p (-4)-p (-3))‖ := by
    apply outside
    · have eq : p (-2)-p (-4)-p (-3)=p (-3)*(p 1-p (-1)-1) := by
        rw [mul_sub,mul_sub,pm,pm,mul_one]
        ring_nf
      rw [eq,norm_mul,pn,one_mul]
      have h : ‖p 1-p (-1)-1‖^2 = 1+4*(Real.sin δ)^2 := by
        simp [Complex.sq_norm,Complex.normSq_apply,pre,pim,Real.cos_neg,Real.sin_neg]
        ring
      nlinarith [norm_nonneg (p 1-p (-1)-1),sq_nonneg (Real.sin δ)]
    · rw [mul_sub,mul_sub,pm,pm,pm]
      norm_num [Complex.sub_im,pim,Real.sin_neg]
      linarith
  have ho6 : 1 < ‖X-(c : ℂ)*(p (-2)-p (-4)-p (-5))‖ := by
    apply outside
    · have eq : p (-2)-p (-4)-p (-5)=p (-4)*(p 2-1-p (-1)) := by
        rw [mul_sub,mul_sub,pm,pm,mul_one]
        ring_nf
      rw [eq,norm_mul,pn,one_mul]
      have hh : ‖p 2-1-p (-1)‖^2 = ‖p 2-1‖^2 + 1 - 2*(Real.cos (3*δ)-Real.cos δ) := by
        rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
        simp [pre,pim,Real.cos_neg,Real.sin_neg,Real.cos_add,show 3*δ = 2*δ+δ by ring]
        nlinarith [Real.sin_sq_add_cos_sq δ]
      have hl : Real.cos (3*δ) ≤ Real.cos δ :=
        Real.antitoneOn_cos (by constructor <;> linarith [Real.pi_pos])
          (by constructor <;> linarith [Real.pi_pos]) (by linarith)
      nlinarith [subnorm,norm_nonneg (p 2-1-p (-1)),sq_nonneg (Real.sin δ)]
    · rw [mul_sub,mul_sub,pm,pm,pm]
      norm_num [Complex.sub_im,pim,Real.sin_neg]
      linarith
  have first (a : ℂ) : ‖p (-2) * ((c : ℂ)-X) + a‖ =
      ‖X-(c : ℂ)+ -(p 2*a)‖ := by
    have eq : p (-2)*((c : ℂ)-X)+a =
        -(p (-2)*(X-(c : ℂ)+ -(p 2*a))) := by
      have hh : p (-2)*p 2=1 := by rw [pm]; norm_num [pp0]
      simp only [mul_add,mul_sub,mul_neg,← mul_assoc,hh,one_mul]
      ring
    rw [eq,norm_neg,norm_mul,pn,one_mul]
  have second (a : ℂ) : ‖(c : ℂ)+p 3*X+a‖ =
      ‖X+p (-3)*(c : ℂ)+p (-3)*a‖ := by
    have eq : (c : ℂ)+p 3*X+a =
        p 3*(X+p (-3)*(c : ℂ)+p (-3)*a) := by
      have hh : p 3*p (-3)=1 := by rw [pm]; norm_num [pp0]
      simp only [mul_add,← mul_assoc,hh,one_mul]
      ring
    rw [eq,norm_mul,pn,one_mul]
  have third (a : ℂ) : ‖(1-p 2)*(c : ℂ)+p 4*X+a‖ =
      ‖X-(c : ℂ)*(p (-2)-p (-4))+p (-4)*a‖ := by
    have eq : (1-p 2)*(c : ℂ)+p 4*X+a =
        p 4*(X-(c : ℂ)*(p (-2)-p (-4))+p (-4)*a) := by
      have h₀ : p 4*p (-4)=1 := by rw [pm]; norm_num [pp0]
      have h₂ : p 4*p (-2)=p 2 := by rw [pm]; norm_num
      simp only [mul_add,mul_sub,← mul_assoc,h₀,one_mul]
      linear_combination (c : ℂ)*(h₂-h₀)
    rw [eq,norm_mul,pn,one_mul]
  refine ⟨X,hi0,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [← add_zero (p (-2)*((c : ℂ)-X)),first]; simpa using hi1
  · rw [first,← mul_assoc,pm]; norm_num; convert ho2 using 1 <;> ring
  · rw [first,← mul_assoc,pm]; norm_num; convert ho1 using 1 <;> ring
  · rw [← add_zero ((c : ℂ)+p 3*X),second]; convert hi2 using 1 <;> ring
  · rw [second,← mul_assoc,pm]; norm_num; convert ho3 using 1 <;> ring
  · rw [second,← mul_assoc,pm]; norm_num; convert ho4 using 1 <;> ring
  · rw [← add_zero ((1-p 2)*(c : ℂ)+p 4*X),third]; simpa using hi3
  · rw [third,← mul_assoc,pm]; norm_num; convert ho5 using 1 <;> ring
  · rw [third,← mul_assoc,pm]; norm_num; convert ho6 using 1 <;> ring

end M119
end

/-! ## Orientation preserving: large tie -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

theorem halfturnHigh (d : Raw) (g : Good d) (hs : d.flip = false)
    (he : d.θ = d.B) (hh : 5 * Real.pi / 6 ≤ d.θ) : False := by
  let δ := Real.pi - d.θ
  let p := rotPow δ
  have hd : 0 < δ := sub_pos.mpr g.tp
  have hu : δ ≤ Real.pi/6 := by dsimp [δ]; linarith
  have hp : d.φ = Real.pi-2*δ := by dsimp [Raw.B] at he; dsimp [δ]; linarith
  have pm (a b : ℝ) : p a*p b=p (a+b) := rotPow.mul _ _ _
  have hnegπ : U (-Real.pi) = -1 := by
    have h := U_mul_neg Real.pi
    rw [U_pi] at h
    linear_combination -h
  have hUθ : U d.θ = -p (-1) := by
    change U d.θ = -U ((-1)*δ)
    rw [show d.θ = Real.pi+(-1)*δ by dsimp [δ]; ring,U_add,U_pi]
    ring
  have hrθ : U (-d.θ) = -p 1 := by
    change U (-d.θ) = -U (1*δ)
    rw [show -d.θ = -Real.pi+1*δ by dsimp [δ]; ring,U_add,hnegπ]
    ring
  have hUφ : U d.φ = -p (-2) := by
    change U d.φ = -U ((-2)*δ)
    rw [show d.φ = Real.pi+(-2)*δ by linarith,U_add,U_pi]
    ring
  have hhφ : U (-d.φ) = -p 2 := by
    change U (-d.φ) = -U (2*δ)
    rw [show -d.φ = -Real.pi+2*δ by linarith,U_add,hnegπ]
    ring
  have hH (x : ℂ) : d.H x = p (-2)*((d.c : ℂ)-x) := by
    dsimp [Raw.H]; rw [hs,rev_false,hUφ]; ring
  have hHinv (x : ℂ) : d.h x = (d.c : ℂ)-p 2*x := by
    dsimp [Raw.h]; rw [hs,rev_false,hhφ]; ring
  have hhinvr (x : ℂ) : d.h (d.r x) = (d.c : ℂ)+p 3*x := by
    rw [hHinv]
    dsimp [Raw.r]
    rw [hrθ]
    have h23 : p 2*p 1=p 3 := by rw [pm]; norm_num
    linear_combination x*h23
  have hhinvh (x : ℂ) : d.h (d.h x) = (1-p 2)*(d.c : ℂ)+p 4*x := by
    rw [hHinv,hHinv]
    have h24 : p 2*p 2=p 4 := by rw [pm]; norm_num
    linear_combination x*h24
  have force (u : ℂ) (hi : ‖u‖ ≤ 1)
      (hout1 : 1 < ‖u+p 1*(d.c : ℂ)‖) (hout2 : 1 < ‖u+p (-1)*(d.c : ℂ)‖) : d.A u := by
    have houtR : 1 < ‖d.R u-(d.c : ℂ)‖ := by
      have eq : d.R u-(d.c : ℂ) = U d.θ*(u+p 1*(d.c : ℂ)) := by
        dsimp [Raw.R]
        rw [hUθ]
        have hm : p (-1)*p 1=1 := by rw [pm]; norm_num; exact rotPow.zero δ
        linear_combination (d.c : ℂ)*hm
      rwa [eq,norm_mul,norm_U,one_mul]
    have houtH : 1 < ‖d.R u+U d.φ*(d.c : ℂ)‖ := by
      have eq : d.R u+U d.φ*(d.c : ℂ) = U d.θ*(u+p (-1)*(d.c : ℂ)) := by
        dsimp [Raw.R]
        rw [hUθ,hUφ]
        have hm : p (-1)*p (-1)=p (-2) := by rw [pm]; norm_num
        linear_combination (d.c : ℂ)*hm
      rwa [eq,norm_mul,norm_U,one_mul]
    have ht := d.takeR (x := d.R u) (by simpa using hi) (d.notA houtR) (d.notH houtH)
    simpa using ht
  obtain ⟨X,hX,⟨h1,h1o,h1o'⟩,⟨h2,h2o,h2o'⟩,⟨h3,h3o,h3o'⟩⟩ := halfGeom δ d.c hd hu d.hc g.c1
  have hA1 : d.A (d.H X) := force _ (by rwa [hH]) (by rwa [hH]) (by rwa [hH])
  have hA2 : d.A (d.h (d.r X)) :=
    force _ (by rwa [hhinvr]) (by rwa [hhinvr]) (by rwa [hhinvr])
  have hA3 : d.A (d.h (d.h X)) :=
    force _ (by rwa [hhinvh]) (by rwa [hhinvh]) (by rwa [hhinvh])
  rcases d.cover hX with hA | hR | hH'
  · exact d.noH hA hA1
  · exact d.noH' hR hA2
  · exact d.noH' hH' hA3

end M119
end

/-! ## Iterating the relative motion -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119.Raw
variable (d : Raw)

abbrev T (z : ℂ) := d.r (d.H z)

theorem notT {x : ℂ} (ha : d.A x) : ¬d.A (d.T x) :=
  fun h => d.noRH h ha (d.Rr _)

theorem Tin {x : ℂ} (ha : d.A x) : ‖d.T x‖ ≤ 1 := by
  rw [T, norm_r]
  exact d.H_in ha

theorem Tstep {x : ℂ} (ha : d.A x) (hd : ‖d.T (d.T x)‖ ≤ 1)
    (ho : 1 < ‖d.R (d.T (d.T x)) - d.c‖) : d.A (d.T (d.T x)) := by
  have hz : ¬d.A (d.h (d.R (d.T (d.T x)))) := by
    rw [T, Rr, hH]
    exact d.notT ha
  have h := d.takeR (by rw [norm_R]; exact hd) (d.notA ho) hz
  rwa [rR] at h

theorem Teq {l : ℝ} (hs : d.flip = false) (hk : d.θ - d.φ = Real.pi-2*l)
    (x : ℂ) : d.T x = -U (2*l)*(x-d.c) := by
  rw [T, r, H, hs, rev_false, ← mul_assoc, ← U_add,
    show -d.θ+d.φ = -Real.pi+2*l by linarith, U_add, ← conj_U, U_pi]
  simp

theorem T2eq {l : ℝ} (hs : d.flip = false) (hk : d.θ - d.φ = Real.pi-2*l)
    (x : ℂ) : d.T (d.T x) = U (4*l)*(x-d.c*(1-U (-2*l))) := by
  rw [d.Teq hs hk, d.Teq hs hk]
  have h : U (4*l) * U (-2*l) = U (2*l) := by
    rw [← U_add, show 4*l + -2*l = 2*l by ring]
  have h' : U (2*l)*U (2*l) = U (4*l) := by
    rw [← U_add, show 2*l+2*l=4*l by ring]
  linear_combination (x-d.c) * h' - d.c*h

theorem T2norm {l t : ℝ} (hs : d.flip = false) (hk : d.θ - d.φ = Real.pi-2*l)
    (hl : 0 < l) (hu : l < Real.pi) (ht : d.c * Real.sin l ≤ Real.sin (t+l)) :
    ‖d.T (d.T (U t))‖ ≤ 1 := by
  rw [d.T2eq hs hk, mulU_norm, show U t-d.c*(1-U (-2*l))=U t+d.c*(U (-2*l)-1) by ring]
  have hp := Real.sin_pos_of_pos_of_lt_pi hl hu
  have hsq : ‖U t + d.c*(U (-2*l)-1)‖^2 ≤ 1 := by
    rw [U_shift_sin, show -2*l/2 = -l by ring, Real.sin_neg, sub_neg_eq_add]
    have hc := d.hc
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by linarith))
  nlinarith
end M119.Raw
end
end

/-! ## Large mixed parameter: wide range -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

private theorem sine_difference_U (a : ℝ) :
    U a - U (-a) = 2 * I * (Real.sin a : ℂ) := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg,
      ← Complex.ofReal_sin] <;> ring

theorem fWide (d : Raw) (g : Good d) (hs : d.flip = false)
    (l b : ℝ) (he : d.θ = Real.pi-2*l+2*b) (hφ : d.φ = 2*b)
    (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l) (hlu : l ≤ Real.pi/6)
    (_hc : d.c ≤ 2*Real.sin b) (hB : d.B < d.θ)
    (h4 : Real.pi/2+b ≤ 4*l) : False := by
  have hk : d.θ-d.φ = Real.pi-2*l := by linarith
  have hls : 0 < Real.sin l := Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_pos])
  have hcl0 := mul_pos d.hc hls
  have hcl : d.c*Real.sin l < Real.sin l := by nlinarith [mul_pos (sub_pos.mpr g.c1) hls]
  let e : ℝ := Real.arcsin (d.c*Real.sin l)
  have he0 : 0 < e := Real.arcsin_pos.mpr hcl0
  have hel : e < l := by
    have hh := Real.arcsin_lt_arcsin (show -1 ≤ d.c*Real.sin l by linarith)
      hcl (Real.sin_le_one l)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hh
  have hes : Real.sin e = d.c*Real.sin l :=
    Real.sin_arcsin (by linarith) (hcl.le.trans (Real.sin_le_one l))
  let a : ℝ := -l+e
  let t : ℝ := 3*l-e
  have hA : d.A (U a) := by
    apply d.forceA (norm_U a).le
    · have hR : U d.θ = -U (d.θ-Real.pi) := by
        calc
          U d.θ = U ((d.θ-Real.pi)+Real.pi) := congrArg U (by ring)
          _ = -U (d.θ-Real.pi) := by rw [U_add,U_pi]; ring
      rw [hR, show U a - -U (d.θ-Real.pi)*(d.c : ℂ) =
        U a + (d.c : ℂ)*U (d.θ-Real.pi) by ring]
      apply shifted_gt d.hc
      rw [U_offset]
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> dsimp [a] <;> linarith [Real.pi_pos]
    · rw [mul_comm (U d.φ) (d.c : ℂ)]
      apply shifted_gt d.hc
      rw [U_offset]
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> dsimp [a] <;> linarith [Real.pi_pos]
  have hT : d.T (d.T (U a)) = U t := by
    have h₁ : U a-U (-l-e) = U (-l)*(U e-U (-e)) := by
      unfold a
      rw [U_add (-l) e, U_sub (-l) e]
      ring
    have h₂ : (1:ℂ)-U (-2*l) = U (-l)*(U l-U (-l)) := by
      rw [show -2*l = -l+ -l by ring,U_add]
      linear_combination -(U_neg_mul l)
    have hh : U a-d.c*(1-U (-2*l)) = U (-l-e) := by
      rw [h₂, sine_difference_U l]
      rw [sine_difference_U e, hes, Complex.ofReal_mul] at h₁
      linear_combination h₁
    rw [d.T2eq hs hk, hh, ← U_add]
    congr 1
    dsimp [t]
    ring
  have hAT : d.A (U t) := by
    rw [← hT]
    apply d.Tstep hA (by rw [hT,norm_U])
    rw [hT]
    change 1 < ‖U d.θ*U t-d.c‖
    rw [← U_add]
    apply d.unit_out <;> dsimp [t] <;> linarith [g.wp, Real.pi_pos]
  have hfor : 0 < Real.sin (t-d.θ/2) + d.c*Real.sin (d.θ/2) := by
    have h₀ : -e ≤ t-d.θ/2 := by dsimp [t]; linarith
    have h₁ : 0 ≤ Real.sin (t-d.θ/2)+d.c*Real.sin l := by
      have hsin := Real.monotoneOn_sin
        (show -e ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        (show t-d.θ/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
          ⟨by dsimp [t]; linarith [d.htp,Real.pi_pos], by dsimp [t]; linarith [d.ht,Real.pi_pos]⟩)
        h₀
      rw [Real.sin_neg,hes] at hsin
      linarith
    have h₂ : Real.sin l < Real.sin (d.θ/2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [d.htp]) (by linarith [Real.pi_pos])
    have h₃ := mul_pos d.hc (sub_pos.mpr h₂)
    linarith only [h₁, show 0 < d.c*Real.sin (d.θ/2)-d.c*Real.sin l by
      simpa only [mul_sub] using h₃]
  have hf := forwardCore d g hB (t:=t) (by dsimp [t]; linarith [Real.pi_pos])
      (by dsimp [t]; linarith [Real.pi_pos]) hfor
  rw [hs] at hf
  exact hf hAT

end M119
end

/-! ## Trigonometric bounds for the middle range -/

section
open scoped Real
noncomputable section
namespace M119

theorem fMidTrigs (l b c : ℝ) (hb : 0 < b) (hbl : b < l / 2)
    (hl : 0 < l) (hlu : l ≤ Real.pi / 6) (hc0 : 0 < c) (hc : c ≤ 2*Real.sin b)
    (h4 : 4*l < Real.pi/2+b) (h5 : Real.pi/2 ≤ 5*l-4*b) :
    (0 < Real.sin (2*l)+Real.sin (2*l-2*b)-Real.sin (4*l)) ∧
    c*Real.sin l < Real.cos (3*l) ∧
    Real.sin (2*l-2*b) < Real.sin (4*l-2*b) := by
  have hl7 : l < Real.pi / 7 := by linarith
  have hl10 : Real.pi / 10 < l := by linarith
  have hspos : 0 < Real.sin l := Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_pos])
  have hdiff : Real.sin (4*l)-Real.sin (2*l) = 2*Real.cos (3*l)*Real.sin l := by
    rw [show 4*l=3*l+l by ring, show 2*l=3*l-l by ring, Real.sin_add,Real.sin_sub]
    ring
  have hS : Real.sin (4*l)-Real.sin (2*l) < Real.sin (2*l-2*b) := by
    rw [hdiff]
    by_cases h9 : Real.pi/9 ≤ l
    · have hcos : Real.cos (3*l) ≤ 1/2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [Real.pi_pos]) (by linarith)
      have hs : Real.sin l < Real.sin (2*l-2*b) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr hcos) hspos.le]
    · have hcos : Real.cos (3*l) < 99/140 := by
        have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤Real.pi/4 by positivity)
           (show 3*l≤Real.pi by linarith [Real.pi_pos]) (show Real.pi/4<3*l by linarith)
        rw [Real.cos_pi_div_four] at hh
        have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
        have hp : Real.sqrt 2 < 99/70 := by
          by_contra! h
          nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤Real.sqrt 2 + 99/70 by positivity)]
        linarith
      have hsin : Real.sin l < 22/63 := by
        have hh := Real.sin_lt (show 0<l from hl)
        linarith [Real.pi_lt_d4]
      have hb2 : Real.pi/6 < 2*l-2*b := by
        have hlow : Real.pi/4-l/2 ≤ 2*l-2*b := by linarith
        linarith [Real.pi_pos]
      have hgt : (1:ℝ)/2 < Real.sin (2*l-2*b) := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) hb2
      have hupper : 2*Real.cos (3*l)*Real.sin l < (1:ℝ)/2 := by
        nlinarith [mul_pos (sub_pos.mpr hcos) hspos,
          mul_pos (show (0:ℝ)<99/140 by norm_num) (sub_pos.mpr hsin)]
      linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 : Real.sin b < Real.sin (l/2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hbl
    have h2 : Real.sin l < 1/2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have h3 : Real.sin (l/2) < Real.cos (3*l) := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith)
    nlinarith [mul_pos hc0 (sub_pos.mpr h2)]
  · have hs : 0 < Real.cos (3*l-2*b) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have he : Real.sin (4*l-2*b)-Real.sin (2*l-2*b) =
        2*Real.cos (3*l-2*b)*Real.sin l := by
      rw [show 4*l-2*b=(3*l-2*b)+l by ring, show 2*l-2*b=(3*l-2*b)-l by ring]
      simp only [Real.sin_add,Real.sin_sub]
      ring
    linarith [mul_pos hs hspos]

end M119
end

/-! ## Large mixed parameter: middle range -/

section
open Complex
open scoped Real
noncomputable section
namespace M119

private theorem fmid_out (t c : ℝ) (Z : ℂ) (hc : 0 < c)
    (hp : (U (-t)*Z).re < 0) : 1 < ‖U t - c*Z‖ := by
  have hp' : 0 < (U (-t)*(-Z)).re := by simpa using neg_pos.mpr hp
  simpa [mul_neg,sub_eq_add_neg] using shifted_gt hc hp'

theorem fMiddle (d : Raw) (g : Good d) (hs : d.flip = false) (l b : ℝ)
    (he : d.θ = Real.pi-2*l+2*b) (hφ : d.φ = 2*b)
    (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l) (hlu : l ≤ Real.pi/6)
    (hc : d.c ≤ 2*Real.sin b) (h4 : 4*l < Real.pi/2+b)
    (h5 : Real.pi/2 ≤ 5*l-4*b) : False := by
  let t := Real.pi/2-4*l
  let x := U t
  have hk : d.θ-d.φ = Real.pi-2*l := by linarith
  obtain ⟨hS, hSin, hSin8⟩ := fMidTrigs l b d.c hb hbl hl hlu d.hc hc h4 h5
  have hA : d.A x := by
    apply d.halfA _ _ g
    · dsimp [t]; linarith [Real.pi_pos]
    · dsimp [t]; linarith
  have hP (a : ℝ) : (U (-t)*U a).re = Real.sin (a+4*l) := by
    rw [U_offset, show a-t=(a+4*l)-Real.pi/2 by dsimp[t]; ring,
      Real.cos_sub,Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hP1 : (U (-t)*1).re = Real.sin (4*l) := by
    simpa only [U_zero,zero_add] using hP 0
  have hP2 : (U (-t)*U (-2*l)).re = Real.sin (2*l) := by
    rw [hP, show -2*l+4*l=2*l by ring]
  have hP4 : (U (-t)*U (-4*l)).re = 0 := by
    rw [hP, show -4*l+4*l=0 by ring,Real.sin_zero]
  have hPi : (U (-t)*U (-2*l-2*b)).re = Real.sin (2*l-2*b) := by
    rw [hP, show -2*l-2*b+4*l=2*l-2*b by ring]
  have hP6 : (U (-t)*U (2*b-6*l)).re = -Real.sin (2*l-2*b) := by
    rw [hP, show 2*b-6*l+4*l=-(2*l-2*b) by ring, Real.sin_neg]
  have hP8 : (U (-t)*U (2*b-8*l)).re = -Real.sin (4*l-2*b) := by
    rw [hP, show 2*b-8*l+4*l=-(4*l-2*b) by ring, Real.sin_neg]
  let Z0 := 1-U (-2*l)-U (-2*l-2*b)
  let W := 1-U (-2*l)+U (-4*l)
  have hZ0 : (U (-t)*Z0).re < 0 := by
    simp only [Z0,mul_sub,Complex.sub_re,hP1,hP2,hPi]
    linarith
  have hZ6 : (U (-t)*(W+U (2*b-6*l))).re < 0 := by
    simp only [W,mul_add,mul_sub,Complex.add_re,Complex.sub_re,hP1,hP2,hP4,hP6]
    linarith
  have hZ8 : (U (-t)*(W+U (2*b-8*l))).re < 0 := by
    simp only [W,mul_add,mul_sub,Complex.add_re,Complex.sub_re,hP1,hP2,hP4,hP8]
    linarith
  have hRT : d.R (d.T (d.T x)) - d.c = -U (2*l+2*b)*(x-d.c*Z0) := by
    have hUU : U d.θ*U (4*l) = -U (2*l+2*b) := by
      rw [← U_add,show d.θ+4*l=Real.pi+(2*l+2*b) by linarith,U_add,U_pi]
      ring
    have h0 : U (2*l+2*b)*U (-2*l-2*b) = 1 := by
      rw [show -2*l-2*b=-(2*l+2*b) by ring,U_mul_neg]
    change U d.θ*(d.T (d.T x)) - d.c = _
    rw [d.T2eq hs hk,← mul_assoc,hUU]
    dsimp only [Z0]
    linear_combination (d.c:ℂ)*h0
  have hRT' : 1 < ‖d.R (d.T (d.T x))-d.c‖ := by
    rw [hRT,Complex.norm_mul,norm_neg,norm_U,one_mul]
    exact fmid_out t d.c Z0 d.hc hZ0
  have ht2 : ‖d.T (d.T x)‖ ≤ 1 := by
    apply d.T2norm hs hk hl (by linarith [Real.pi_pos])
    rw [show t+l=Real.pi/2-3*l by dsimp[t];ring,Real.sin_pi_div_two_sub]
    exact hSin.le
  have hA2 := d.Tstep hA ht2 hRT'
  let y := d.T (d.T (d.T x))
  have hyD : ‖y‖ ≤ 1 := d.Tin hA2
  have hyn : ¬ d.A y := d.notT hA2
  have hy : y = -U (6*l)*(x-d.c*W) := by
    have h1 : U (2*l)*U (4*l)=U (6*l) := by
      rw [← U_add,show 2*l+4*l=6*l by ring]
    change d.T (d.T (d.T x)) = _
    rw [d.Teq hs hk (d.T (d.T x)),d.T2eq hs hk,← h1]
    dsimp only [W]
    have h2 := U_mul_neg (4*l)
    rw [show -(4*l)=-4*l by ring] at h2
    linear_combination -(U (2*l)*(d.c:ℂ))*h2
  have hyH : y+U d.φ*d.c = -U (6*l)*(x-d.c*(W+U (2*b-6*l))) := by
    have hh : U (6*l)*U (2*b-6*l)=U d.φ := by
      rw [← U_add,show 6*l+(2*b-6*l)=d.φ by linarith]
    rw [hy]
    linear_combination -(d.c:ℂ)*hh
  have hyR : y-U d.θ*d.c = -U (6*l)*(x-d.c*(W+U (2*b-8*l))) := by
    have hh : U (6*l)*U (2*b-8*l) = -U d.θ := by
      have hh' : d.θ = Real.pi+(6*l+(2*b-8*l)) := by linarith
      rw [← U_add,hh',U_add Real.pi (6*l+(2*b-8*l)),U_pi]
      ring
    rw [hy]
    linear_combination -(d.c:ℂ)*hh
  apply hyn
  apply d.forceA hyD
  · rw [hyR,Complex.norm_mul,norm_neg,norm_U,one_mul]
    exact fmid_out t d.c _ d.hc hZ8
  · rw [hyH,Complex.norm_mul,norm_neg,norm_U,one_mul]
    exact fmid_out t d.c _ d.hc hZ6

end M119
end

/-! ## Large mixed parameter: narrow range -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119.Last

def V (l b : ℝ) : ℂ := U (4*l-2*b) - U (2*l-2*b) - 1
def Z (c l b t : ℝ) : ℂ := U t + c * V l b

lemma projectDiff (a b t : ℝ) :
    (U (-t)*(U a-U b)).re =
    -2 * Real.sin ((a+b)/2-t) * Real.sin ((a-b)/2) := by
  rw [mul_sub, sub_re, U_offset, U_offset, Real.cos_sub_cos,
    show (a-t+(b-t))/2 = (a+b)/2-t by ring, show (a-t-(b-t))/2=(a-b)/2 by ring]

lemma projPos {a b t : ℝ} (hab : b < a) (hab' : a-b < 2*Real.pi)
    (ht : (a+b)/2 < t) (ht' : t < (a+b)/2 + Real.pi) :
    0 < (U (-t)*(U a-U b)).re := by
  rw [projectDiff, show (a+b)/2-t = -(t-(a+b)/2) by ring, Real.sin_neg]
  have h1 := Real.sin_pos_of_pos_of_lt_pi (show 0 < t-(a+b)/2 by linarith) (by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (show 0 < (a-b)/2 by linarith) (by linarith)
  exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) (neg_neg_of_pos h1)) h2

lemma projEnd {l b v : ℝ} (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l)
    (hu : l < Real.pi/7) (h4 : 4*l < Real.pi/2 + b)
    (h5 : 5*l-4*b < Real.pi/2) (hv : 0 < v) (hv' : v ≤ 4*l) :
    0 < (U (-(Real.pi/2-2*l+2*b)) * (V l b+U v)).re := by
  let t := Real.pi/2-2*l+2*b
  have h₁ := projPos (a:=4*l-2*b) (b:=2*l-2*b) (t:=t)
    (by linarith) (by linarith) (by unfold t; linarith) (by unfold t; linarith)
  have h₂ := projPos (a:=v) (b:=0) (t:=t)
    hv (by linarith) (by unfold t; linarith) (by unfold t; linarith)
  rw [show V l b+U v = U (4*l-2*b)-U (2*l-2*b)+(U v-U 0) by rw [V,U_zero];ring,
    mul_add, add_re]
  exact add_pos h₁ h₂

lemma normV {l b : ℝ} (hl : 0 < l) (hu : l < Real.pi/7) : ‖V l b‖ < 2 := by
  have ht : 0 < Real.sin l := Real.sin_pos_of_pos_of_lt_pi hl (by linarith)
  have ht' : Real.sin l < 1/2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have he : U (4*l-2*b)-U (2*l-2*b) = U (2*l-2*b)*(U (2*l)-1) := by
    rw [mul_sub, ← U_add, show 2*l-2*b+2*l=4*l-2*b by ring, mul_one]
  rw [V, he]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [norm_one,mulU_norm]
  have h := U_diff_sq (2*l)
  rw [show 2*l/2=l by ring] at h
  nlinarith

lemma Vre {l b : ℝ} (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l)
    (hu : l < Real.pi/7) : (V l b).re < -1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 2*l-2*b by linarith)
    (show 4*l-2*b ≤ Real.pi by linarith) (by linarith)
  rw [V,sub_re,sub_re,U_re,U_re,one_re]
  linarith

lemma Vim {l b : ℝ} (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l)
    (hu : l < Real.pi/7) : 0 < (V l b).im := by
  rw [V,sub_im,sub_im,U_im,U_im,one_im,sub_zero,Real.sin_sub_sin,
    show (4*l-2*b-(2*l-2*b))/2=l by ring,
    show (4*l-2*b+(2*l-2*b))/2=3*l-2*b by ring]
  exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hl (by linarith)))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)

lemma lowerEnd {l b c : ℝ} (hc : 0 < c) (hcp : c ≤ 2 * Real.sin b)
    (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l) (hu : l < Real.pi/7) :
    ‖Z c l b l‖ ≤ 1 := by
  have hV : ‖V l b‖ < 2 := normV hl hu
  have hπ := Real.pi_lt_d4
  have hcos : 2*c < Real.cos l := by
    have ht : l < 449/1000 := by linarith
    nlinarith [Real.sin_lt hb, Real.one_sub_sq_div_two_le_cos (x:=l)]
  have hpro : (U (-l)*V l b).re < -Real.cos l := by
    have h₁ := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*l-2*b by linarith) (by linarith)
    have h₂ := Real.sin_pos_of_pos_of_lt_pi hl (by linarith)
    rw [V,mul_sub,sub_re,mul_one,U_re,Real.cos_neg,projectDiff,
      show (4*l-2*b+(2*l-2*b))/2-l=2*l-2*b by ring,
      show (4*l-2*b-(2*l-2*b))/2=l by ring]
    linarith [mul_pos h₁ h₂]
  have hq : ‖Z c l b l‖^2 < 1 := by
    rw [Z, shifted_sq]
    have ht : ‖V l b‖^2 < 4 := by nlinarith [norm_nonneg (V l b)]
    have hm : c*‖V l b‖^2 + 2*(U (-l)*V l b).re < 0 := by
      linarith [mul_lt_mul_of_pos_left ht hc]
    linarith [mul_neg_of_pos_of_neg hc hm]
  nlinarith

lemma sumBound {l b : ℝ} (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l)
    (hu : l < Real.pi/7) : 4*Real.sin b < Real.sin l + Real.sin (2*l) := by
  have hlo : 4/5 < Real.cos l := by
    have ht : l < 1/2 := by linarith [Real.pi_lt_d4]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=l)]
  have hhalf : 4/5 < Real.cos (l/2) :=
    lt_of_lt_of_le hlo (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
      (by linarith))
  have h₁ := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hbl
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (show 0 < l/2 by linarith) (by linarith)
  have h₃ := Real.sin_pos_of_pos_of_lt_pi hl (by linarith)
  have h₄ : Real.sin l = 2 * Real.sin (l/2) * Real.cos (l/2) := by
    nth_rw 1 [← show 2*(l/2)=l by ring]
    exact Real.sin_two_mul _
  rw [Real.sin_two_mul]
  linarith [mul_lt_mul_of_pos_left hhalf h₂, mul_lt_mul_of_pos_left hlo h₃]
end M119.Last
end


open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119.Last

lemma halfCircle {l b c t : ℝ} (hc : 0 < c) (hcp : c ≤ 2 * Real.sin b)
    (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l) (hu : l < Real.pi/7)
    (ht : l ≤ t) (ht' : t ≤ Real.pi/2-2*l+2*b)
    (hz : ‖Z c l b t‖ = 1) : ∃ α : ℝ, l ≤ α ∧ α ≤ Real.pi/2+2*l ∧
      Z c l b t = U α := by
  let z := Z c l b t
  have he : z = U (Complex.arg z) := by
    simpa only [show ‖z‖ = 1 from hz, ofReal_one, one_mul, U] using
      (Complex.norm_mul_exp_arg_mul_I z).symm
  have hp : 0 ≤ Complex.arg z := by
    apply Complex.arg_nonneg_iff.mpr
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < t by linarith)
      (by linarith)
    change 0 ≤ (U t + c * V l b).im
    rw [add_im,U_im,mul_im,ofReal_re,ofReal_im]
    linarith [mul_pos hc (Vim hb hbl hl hu)]
  have hh : Real.cos z.arg = Real.cos t + c*(V l b).re := by
    rw [← U_re,← he]
    change (U t + c * V l b).re = _
    rw [add_re,U_re,mul_re,ofReal_re,ofReal_im]
    ring
  refine ⟨z.arg,?_,?_,he⟩
  · by_contra! hbad
    have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi hp (show t ≤ Real.pi by linarith)
      (show z.arg < t by linarith)
    have h₂ := mul_neg_of_pos_of_neg hc (show (V l b).re < 0 by linarith [Vre hb hbl hl hu])
    linarith
  · by_contra! hbad
    have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ Real.pi/2+2*l by linarith)
      (Complex.arg_le_pi z) hbad
    rw [show Real.pi/2+2*l=Real.pi/2-(-(2*l)) by ring,
      Real.cos_pi_div_two_sub, Real.sin_neg] at h₁
    have h₂ := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ t by linarith)
      (show Real.pi/2-l ≤ Real.pi by linarith) (by linarith)
    rw [Real.cos_pi_div_two_sub] at h₂
    have h₃ : -2 < (V l b).re := by
      have hh' : |(V l b).re| < 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (normV hl hu)
      exact (abs_lt.mp hh').1
    linarith [sumBound hb hbl hl hu, mul_lt_mul_of_pos_left h₃ hc]

lemma reachOne {l b c : ℝ} (hc : 0 < c) (hcp : c ≤ 2 * Real.sin b)
    (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l) (hu : l < Real.pi/7)
    (hz : 1 < ‖Z c l b (Real.pi/2-2*l+2*b)‖) :
    ∃ t : ℝ, t ∈ Set.Icc l (Real.pi/2-2*l+2*b) ∧ ‖Z c l b t‖ = 1 := by
  have hU : Continuous U :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have h : Continuous (fun t => ‖Z c l b t‖) := (hU.add continuous_const).norm
  exact intermediate_value_Icc (show l ≤ Real.pi/2-2*l+2*b by linarith) h.continuousOn
    (show (1:ℝ) ∈ Set.Icc _ _ from ⟨lowerEnd hc hcp hb hbl hl hu,hz.le⟩)

end M119.Last
end


open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119.Last

variable (d : Raw) (g : Good d) (hs : d.flip = false)
    (l b : ℝ) (he : d.θ = Real.pi-2*l+2*b) (hφ : d.φ = 2*b)
    (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l) (hu : l < Real.pi/7)

include hs he hφ in
lemma hR (x : ℂ) : d.h (d.R x) = d.c-U (-2*l)*x := by
  rw [Raw.h,Raw.R,hs,rev_false,← mul_assoc,← U_add,
    show -d.φ + d.θ=Real.pi+ -2*l by linarith,U_add,U_pi]
  ring

include hs he hφ in
lemma hR_twice (x : ℂ) :
    d.h (d.R (d.h (d.R (d.H x)))) = U (-4*l+2*b)*(x+d.c*V l b) := by
  have e := hR d hs l b he hφ
  rw [e, e, Raw.H,hs,rev_false,hφ,V]
  have h1 : U (-2*l) * U (-2*l) * U (2*b) = U (-4*l+2*b) := by
    rw [← U_add,← U_add, show -2*l + -2*l+2*b= -4*l+2*b by ring]
  have h2 : U (-4*l+2*b)*U (4*l-2*b)=1 := by
    rw [← U_add,show -4*l+2*b+(4*l-2*b)=0 by ring,U_zero]
  have h3 : U (-4*l+2*b)*U (2*l-2*b)=U (-2*l) := by
    rw [← U_add,show -4*l+2*b+(2*l-2*b)= -2*l by ring]
  linear_combination (x-d.c)*h1 - d.c*h2 + d.c*h3

include hs he hφ hb hbl hl hu in
lemma Houtside {t : ℝ} (ht : l ≤ t) (ht' : t ≤ Real.pi/2-2*l+2*b) :
    1 < ‖d.R (d.H (U t)) - d.c‖ := by
  have hp : 0 < (U (-t)*(U (2*l-4*b) - 1)).re := by
    rw [← U_zero]
    exact projPos (by linarith) (by linarith) (by linarith) (by linarith)
  have e : d.R (d.H (U t))-d.c =
      -(U (-2*l+4*b)*(U t+d.c*(U (2*l-4*b)-1))) := by
    rw [Raw.R,Raw.H,hs,rev_false,← mul_assoc,← U_add,
      show d.θ+d.φ=Real.pi+(-2*l+4*b) by linarith,U_add,U_pi]
    have h : U (-2*l+4*b)*U (2*l-4*b)=1 := by
      rw [← U_add,show -2*l+4*b+(2*l-4*b)=0 by ring,U_zero]
    linear_combination d.c*h
  rw [e,norm_neg,mulU_norm]
  exact shifted_gt d.hc hp

include g hs he hφ hb hbl hl hu in
lemma notZ {t : ℝ} (ht : l ≤ t) (ht' : t ≤ Real.pi/2-2*l+2*b) :
    ¬d.A (U (-4*l+2*b)*Z d.c l b t) := by
  have ha := d.halfA (t:=t) (by linarith) (by linarith) g
  have hH := d.takeH (x:=d.R (d.H (U t)))
    (by rw [Raw.norm_R]; exact d.H_in ha)
    (d.notA (Houtside d hs l b he hφ hb hbl hl hu ht ht'))
    (by rw [Raw.rR];exact d.noH ha)
  have h := d.noRH' (x:=d.R (d.h (d.R (d.H (U t))))) (by rwa [Raw.rR])
  rw [hR_twice d hs l b he hφ] at h
  exact h

include g he hφ hb hbl hl hu in
lemma forceEnd (h4 : 4*l < Real.pi/2+b) (h5 : 5*l-4*b < Real.pi/2)
    (hz : ‖Z d.c l b (Real.pi/2-2*l+2*b)‖ ≤ 1) :
    d.A (U (-4*l+2*b)*Z d.c l b (Real.pi/2-2*l+2*b)) := by
  let t := Real.pi/2-2*l+2*b
  let z := Z d.c l b t
  have hot : ∀ v : ℝ, 0 < v → v ≤ 4*l →
      1 < ‖U (-4*l+2*b)*(z + d.c*U v)‖ := by
    intro v hv hv'
    rw [mulU_norm,show z+d.c*U v=U t+d.c*(V l b+U v) by unfold z Z;ring]
    exact shifted_gt d.hc (projEnd hb hbl hl hu h4 h5 hv hv')
  refine d.forceA (by rwa [mulU_norm]) ?_ ?_
  · have h : U (-4*l+2*b) * U (2*l) = -U d.θ := by
      rw [← U_add, show d.θ=Real.pi+(-4*l+2*b+2*l) by linarith,U_add Real.pi,U_pi]
      ring
    have e : U (-4*l+2*b)*z - U d.θ*d.c =
        U (-4*l+2*b)*(z + d.c*U (2*l)) := by
      linear_combination -d.c*h
    change 1 < ‖U (-4*l+2*b)*z - U d.θ*d.c‖
    rw [e]
    exact hot (2*l) (by linarith) (by linarith)
  · have h : U (-4*l+2*b)*U (4*l) = U d.φ := by
      rw [← U_add, show -4*l+2*b+4*l=d.φ by linarith]
    have e : U (-4*l+2*b)*z + U d.φ*d.c =
        U (-4*l+2*b)*(z + d.c*U (4*l)) := by
      linear_combination -d.c*h
    change 1 < ‖U (-4*l+2*b)*z + U d.φ*d.c‖
    rw [e]
    exact hot (4*l) (by linarith) le_rfl

end M119.Last

namespace M119
open Last

theorem fNarrow (d : Raw) (g : Good d) (hs : d.flip = false)
    (l b : ℝ) (he : d.θ = Real.pi-2*l+2*b) (hφ : d.φ = 2*b)
    (hb : 0 < b) (hbl : b < l/2) (hl : 0 < l) (_hlu : l ≤ Real.pi/6)
    (hc : d.c ≤ 2*Real.sin b) (h4 : 4*l < Real.pi/2+b)
    (h5 : 5*l-4*b < Real.pi/2) : False := by
  have hu : l < Real.pi/7 := by linarith
  by_cases hz : ‖Z d.c l b (Real.pi/2-2*l+2*b)‖ ≤ 1
  · exact notZ d g hs l b he hφ hb hbl hl hu (by linarith) le_rfl
      (forceEnd d g l b he hφ hb hbl hl hu h4 h5 hz)
  obtain ⟨t,⟨ht,ht'⟩,h⟩ := reachOne d.hc hc hb hbl hl hu (lt_of_not_ge hz)
  obtain ⟨α,ha,ha',e⟩ := halfCircle d.hc hc hb hbl hl hu ht ht' h
  apply notZ d g hs l b he hφ hb hbl hl hu ht ht'
  rw [e, ← U_add]
  exact d.halfA (by linarith) (by linarith) g
end M119
end
end

/-! ## Assembly over all three gaps and both orientations -/

section
open Complex
open scoped ComplexConjugate Real
noncomputable section
namespace M119

theorem preservingMixed (d : Raw) (g : Good d) (hs : d.flip = false)
    (hB : d.B < d.θ) (hC : d.θ ≤ d.C) : False := by
  rcases lt_or_ge (d.θ-d.φ) (2*Real.pi/3) with hk|hk
  · exact endpoint d g hs (Or.inr ⟨hB,hC,hk⟩)
  rcases hC.eq_or_lt with ec|hc
  · apply halfturnHigh (d.mirror g) (d.mirrorGood g) hs
    · rw [Raw.mirrorB]
      exact ec
    · change 5*Real.pi/6 ≤ d.θ
      unfold Raw.C at ec
      linarith
  let l := (Real.pi-d.θ+d.φ)/2
  let b := d.φ/2
  have he : d.θ = Real.pi-2*l+2*b := by unfold l b; ring
  have hφ : d.φ = 2*b := by unfold b; ring
  have hp := g.p0
  have hb : 0 < b := by linarith
  have hbl : b < l/2 := by unfold Raw.C at hc; linarith
  have hl : 0 < l := by linarith
  have hlu : l ≤ Real.pi/6 := by linarith
  have hr : d.c ≤ 2*Real.sin b := by
    have h := g.c2
    unfold Raw.C at h
    have t : Real.cos d.w ≤ Real.cos (Real.pi/2-b) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [g.pt,g.tp]) (by linarith [g.wp])
        (by linarith)
    rw [Real.cos_pi_div_two_sub] at t
    have e : Real.cos d.w = d.c/2 :=
      Real.cos_arccos (by linarith [d.hc]) (by linarith [d.hc1])
    linarith
  rcases lt_or_ge (4*l) (Real.pi/2+b) with h4|h4
  · rcases lt_or_ge (5*l-4*b) (Real.pi/2) with h5|h5
    · exact fNarrow d g hs l b he hφ hb hbl hl hlu hr h4 h5
    · exact fMiddle d g hs l b he hφ hb hbl hl hlu hr h4 h5
  · exact fWide d g hs l b he hφ hb hbl hl hlu hr hB h4

theorem onEitherSide (d : Raw) (g : Good d)
    (hb : d.B < d.θ) (hc : d.θ ≤ d.C) : False := by
  cases hs : d.flip with
  | false => exact preservingMixed d g hs hb hc
  | true =>
    rcases hc.eq_or_lt with h|h
    · apply reversing (d.mirror g) (d.mirrorGood g) hs
      left
      rw [Raw.mirrorB, Raw.mirrorC]
      exact ⟨h,hb.ne'⟩
    exact reversing d g hs (Or.inr ⟨hb,h⟩)

theorem tieBelow (d : Raw) (g : Good d) (he : d.θ = d.B) (hc : d.θ < d.C) : False := by
  cases hs : d.flip with
  | false => exact endpoint d g hs (Or.inl ⟨he,hc⟩)
  | true => exact reversing d g hs (Or.inl ⟨he,hc.ne⟩)

theorem noRaw (d : Raw) : False := by
  have g := good_of_ne3 d (noThird d)
  have ht : Real.pi-d.w ≤ d.θ :=
    le_of_not_gt (noMiddle d g (lt_of_not_ge (noTiny d g)))
  have hw : d.w < d.θ := by linarith [g.wp]
  rcases lt_trichotomy d.B d.θ with hb|hb|hb
  · rcases lt_or_ge d.C d.θ with hc|hc
    · exact d.notMax g hb hc
    exact onEitherSide d g hb hc
  · rcases lt_trichotomy d.C d.θ with hc|hc|hc
    · apply onEitherSide (d.mirror g) (d.mirrorGood g)
      · rw [Raw.mirrorB];exact hc
      · rw [Raw.mirrorC];exact hb.symm.le
    · unfold Raw.B at hb
      unfold Raw.C at hc
      exact g.ne3 (by linarith)
    · exact tieBelow d g hb.symm hc
  · rcases lt_trichotomy d.C d.θ with hc|hc|hc
    · apply onEitherSide (d.mirror g) (d.mirrorGood g)
      · rw [Raw.mirrorB];exact hc
      · rw [Raw.mirrorC];exact hb.le
    · apply tieBelow (d.mirror g) (d.mirrorGood g)
      · rw [Raw.mirrorB];exact hc.symm
      · rw [Raw.mirrorC];exact hb
    · exact d.notMin g hb hc hw

end M119
end
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119892.main) :=
  M119.not_partition M119.noRaw
