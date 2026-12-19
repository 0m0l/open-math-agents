import OMAStatements.S_mo_341772

/-!
Credit: @bigdegenenergy

The difference of an ordered subsolution/supersolution pair has nonpositive
initial data and residual. If that difference is spatially constant on the
cylinder, its Laplacian vanishes and the comparison reduces to a scalar ODE
inequality (H1). Otherwise we leave the weak maximum principle to H2. The
other part of H2 is strict interior positivity for inhomogeneous solutions;
positive interior data need not have positive infimum on an open domain.

Once comparison is available, spatially constant exponential barriers at the
initial infimum and supremum give both quantitative bounds. For a homogeneous
solution the initial range is a singleton and the lower barrier is strictly
positive. Comparing two solutions in both orders gives uniqueness.
-/

namespace OMA.R_mo_341772_R1

open Set Filter OMA.S_mo_341772
open scoped Topology Laplacian

/-- Scalar maximum principle for a spatially homogeneous difference. A bound
from above on the coefficient suffices; no regularity of the coefficient is
needed. -/
def H1 : Prop :=
  ∀ (T C : ℝ) (a w : ℝ → ℝ), 0 < T → ContinuousOn w (Ico 0 T) →
    (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ w t) → w 0 ≤ 0 →
    (∀ t ∈ Ioo 0 T, a t ≤ C) →
    (∀ t ∈ Ioo 0 T, deriv w t ≤ a t * w t) →
    ∀ t ∈ Ico 0 T, w t ≤ 0

/-- The two PDE inputs in the inhomogeneous case: the weak principle for one
subsolution, and strict interior positivity for solutions. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω → Bornology.IsBounded Ω → HasC1Boundary Ω →
    ∀ (T D C : ℝ) (c : ℝ → Space n → ℝ), 0 < T → 0 < D → 0 ≤ C →
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |c t x| ≤ C) →
    (∀ w : ℝ → Space n → ℝ, ClassicalNeumann Ω T w →
      (¬ ∃ a : ℝ → ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, w t x = a t) →
      (∀ x ∈ Ω, w 0 x ≤ 0) →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, residual D c w t x ≤ 0) →
      ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, w t x ≤ 0) ∧
    (∀ (ρ : Space n → ℝ) (u : ℝ → Space n → ℝ),
      (∀ x ∈ Ω, 0 < ρ x) → IsSolution Ω T D c ρ u →
      (¬ ∃ a : ℝ → ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x = a t) →
      ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, 0 < u t x)

/-- If a positive value occurs, start at the last preceding nonpositive value.
On the intervening interval the exponentially weighted function cannot increase. -/
theorem scalar_case : H1 := by
  intro T C a w _hT hw hdiff hinit ha hine t ht
  by_contra! hpos
  have hsub : Icc (0 : ℝ) t ⊆ Ico 0 T := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  let S := Icc (0 : ℝ) t ∩ w ⁻¹' Iic 0
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hw.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨r, hr⟩ := hcompact.exists_isGreatest ⟨0, ⟨⟨le_rfl, ht.1⟩, hinit⟩⟩
  have hr0 : 0 ≤ r := hr.1.1.1
  have hrw : w r ≤ 0 := hr.1.2
  have hrt : r < t := lt_of_le_of_ne hr.1.1.2 (fun h => (not_le_of_gt hpos) (h ▸ hrw))
  let z := fun s : ℝ => Real.exp (-C * s) * w s
  have hsub' : Icc r t ⊆ Ico 0 T := fun _ hs => hsub ⟨hr0.trans hs.1, hs.2⟩
  have hz : ContinuousOn z (Icc r t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hw.mono hsub')
  have hzder (s : ℝ) (hs : s ∈ Ioo r t) : deriv z s ≤ 0 := by
    have hsT : s ∈ Ioo 0 T := ⟨hr0.trans_lt hs.1, hs.2.trans ht.2⟩
    have hws : 0 < w s := by
      by_contra! h
      exact (not_le_of_gt hs.1) (hr.2 ⟨⟨hsT.1.le, hs.2.le⟩, h⟩)
    have hexp := ((hasDerivAt_id s).const_mul (-C)).exp
    have hd := (hexp.mul (hdiff s hsT).hasDerivAt).deriv
    change deriv z s = _ at hd
    have hle : deriv w s ≤ C * w s :=
      (hine s hsT).trans (mul_le_mul_of_nonneg_right (ha s hsT) hws.le)
    rw [hd]
    simp only [id_eq, mul_one]
    calc
      Real.exp (-C * s) * -C * w s + Real.exp (-C * s) * deriv w s ≤
          Real.exp (-C * s) * -C * w s + Real.exp (-C * s) * (C * w s) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le)
      _ = 0 := by ring
  have hzDiff : DifferentiableOn ℝ z (Ioo r t) := by
    intro s hs
    have hexp := ((hasDerivAt_id s).const_mul (-C)).exp
    have hd := hexp.mul (hdiff s ⟨hr0.trans_lt hs.1, hs.2.trans ht.2⟩).hasDerivAt
    exact hd.differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn z (Icc r t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r t) hz
    · simpa only [interior_Icc] using hzDiff
    · simpa only [interior_Icc] using hzder
  have hzle := hanti (left_mem_Icc.mpr hrt.le) (right_mem_Icc.mpr hrt.le) hrt.le
  exact (not_le_of_gt (mul_pos (Real.exp_pos _) hpos))
    (hzle.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hrw))

private theorem slice_time {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {u : ℝ → Space n → ℝ} (hu : ClassicalNeumann Ω T u) {x : Space n}
    (hx : x ∈ closure Ω) : ContinuousOn (fun s => u s x) (Ico 0 T) :=
  hu.1.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, hx⟩)

private theorem slice_space {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {u : ℝ → Space n → ℝ} (hu : ClassicalNeumann Ω T u) {t : ℝ}
    (ht : t ∈ Ico 0 T) : ContinuousOn (u t) (closure Ω) :=
  hu.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht, hx⟩)

private theorem homogeneous_subsolution {n : ℕ} {Ω : Set (Space n)} {T D C : ℝ}
    {c w : ℝ → Space n → ℝ} (h1 : H1) (hΩ : IsOpen Ω) (hT : 0 < T)
    (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |c t x| ≤ C)
    (hw : ClassicalNeumann Ω T w)
    (hflat : ∃ a : ℝ → ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, w t x = a t)
    (hinit : ∀ x ∈ Ω, w 0 x ≤ 0)
    (hres : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, residual D c w t x ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, w t x ≤ 0 := by
  intro t ht x hx
  have ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨a, ha⟩ := hflat
  have hslice (s : ℝ) (hs : s ∈ Ioo 0 T) : deriv (fun q => w q y) s ≤ c s y * w s y := by
    have heq : w s =ᶠ[𝓝 y] (fun _ => a s) := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      exact ha s ⟨hs.1.le, hs.2⟩ z (subset_closure hz)
    have hlam : Δ (w s) y = 0 := by
      have he := (InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds
      rw [InnerProductSpace.laplacian_const] at he
      exact he
    have hr := hres s hs y hy
    simpa [S_mo_341772.residual, hlam, sub_nonpos] using hr
  rw [ha t ht x hx, ← ha t ht y (subset_closure hy)]
  exact h1 T C (fun s => c s y) (fun s => w s y) hT (slice_time hw (subset_closure hy))
    (fun s hs => (hw.2 s hs).2.1 y hy) (hinit y hy)
    (fun s hs => (abs_le.mp (hc s hs y hy)).2) hslice t ht

private theorem neumann_sub {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {u v : ℝ → Space n → ℝ} (hu : ClassicalNeumann Ω T u)
    (hv : ClassicalNeumann Ω T v) : ClassicalNeumann Ω T (fun t x => u t x - v t x) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  intro t ht
  obtain ⟨huS, huT, huN⟩ := hu.2 t ht
  obtain ⟨hvS, hvT, hvN⟩ := hv.2 t ht
  refine ⟨huS.sub hvS, fun x hx => (huT x hx).sub (hvT x hx), ?_⟩
  intro x hx φ hφ
  simpa only [sub_zero] using (huN x hx φ hφ).fun_sub (hvN x hx φ hφ)

private theorem residual_sub {n : ℕ} {Ω : Set (Space n)} {T D : ℝ}
    {c u v : ℝ → Space n → ℝ} (hΩ : IsOpen Ω) (hu : ClassicalNeumann Ω T u)
    (hv : ClassicalNeumann Ω T v) {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Space n} (hx : x ∈ Ω) :
    residual D c (fun s y => u s y - v s y) t x =
      residual D c u t x - residual D c v t x := by
  have hdu := (hu.2 t ht).2.1 x hx
  have hdv := (hv.2 t ht).2.1 x hx
  have hsu := (hu.2 t ht).1.contDiffAt (hΩ.mem_nhds hx)
  have hsv := (hv.2 t ht).1.contDiffAt (hΩ.mem_nhds hx)
  unfold S_mo_341772.residual
  rw [deriv_fun_sub hdu hdv]
  change _ - D * Δ (u t - v t) x - _ = _
  rw [hsu.laplacian_sub hsv]
  ring

private theorem exp_slice_deriv (k m t : ℝ) :
    HasDerivAt (fun s => Real.exp (k * s) * m) (k * (Real.exp (k * t) * m)) t := by
  have h := (((hasDerivAt_id t).const_mul k).exp).mul_const m
  simp only [id_eq, mul_one] at h
  rw [show k * (Real.exp (k * t) * m) = Real.exp (k * t) * k * m by ring]
  exact h

private theorem exp_neumann {n : ℕ} (Ω : Set (Space n)) (T k m : ℝ) :
    ClassicalNeumann Ω T (fun t _ => Real.exp (k * t) * m) := by
  have htime : Continuous (fun t => Real.exp (k * t) * m) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  refine ⟨(htime.comp continuous_fst).continuousOn, ?_⟩
  intro t _
  refine ⟨contDiff_const.contDiffOn, fun _ _ => (exp_slice_deriv k m t).differentiableAt, ?_⟩
  intro x _ φ _
  exact hasDerivWithinAt_const _ _ _

private theorem exp_residual {n : ℕ} (D : ℝ) (c : ℝ → Space n → ℝ) (k m t : ℝ)
    (x : Space n) :
    residual D c (fun s _ => Real.exp (k * s) * m) t x =
      (k - c t x) * (Real.exp (k * t) * m) := by
  simp only [S_mo_341772.residual, (exp_slice_deriv k m t).deriv, InnerProductSpace.laplacian_const,
    Pi.zero_apply, mul_zero, sub_zero]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_341772.main := by
  classical
  intro h1 h2 n Ω hΩ hb hbd T D C c hT hD hC hc
  obtain ⟨hweak, hstrict⟩ := h2 n Ω hΩ hb hbd T D C c hT hD hC hc
  have hcompare (u v : ℝ → Space n → ℝ) (hu : ClassicalNeumann Ω T u)
      (hv : ClassicalNeumann Ω T v) (hinit : ∀ x ∈ Ω, u 0 x ≤ v 0 x)
      (hres : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, residual D c u t x ≤ residual D c v t x) :
      ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x := by
    let w := fun t x => u t x - v t x
    have hw := neumann_sub hu hv
    have hi : ∀ x ∈ Ω, w 0 x ≤ 0 := fun x hx => sub_nonpos.mpr (hinit x hx)
    have hr : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, residual D c w t x ≤ 0 := by
      intro t ht x hx
      rw [residual_sub hΩ hu hv ht hx]
      exact sub_nonpos.mpr (hres t ht x hx)
    have hmax : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, w t x ≤ 0 := by
      by_cases hf : ∃ a : ℝ → ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, w t x = a t
      · exact homogeneous_subsolution h1 hΩ hT hc hw hf hi hr
      · exact hweak w hw hf hi hr
    exact fun t ht x hx => sub_nonpos.mp (hmax t ht x hx)
  refine ⟨hcompare, ?_⟩
  intro ρ hρ u hu
  have hzero : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hrange : ρ '' Ω = u 0 '' Ω := hu.2.1.image_eq.symm
  have hnneg (r : ℝ) (hr : r ∈ ρ '' Ω) : 0 ≤ r := by
    obtain ⟨x, hx, rfl⟩ := hr
    exact (hρ x hx).le
  have hlow : BddBelow (ρ '' Ω) := ⟨0, hnneg⟩
  have hupp : BddAbove (ρ '' Ω) := by
    rw [hrange]
    exact (hb.isCompact_closure.bddAbove_image (slice_space hu.1 hzero)).mono
      (image_mono subset_closure)
  have hbds : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω,
      Real.exp (-C * t) * sInf (ρ '' Ω) ≤ u t x ∧
      u t x ≤ Real.exp (C * t) * sSup (ρ '' Ω) := by
    intro t ht x hx
    have hne : (ρ '' Ω).Nonempty := (closure_nonempty_iff.mp ⟨x, hx⟩).image ρ
    have hmin : 0 ≤ sInf (ρ '' Ω) := le_csInf hne hnneg
    have hmax : 0 ≤ sSup (ρ '' Ω) := by
      obtain ⟨r, hr⟩ := hne
      exact (hnneg r hr).trans (le_csSup hupp hr)
    constructor
    · apply hcompare _ u (exp_neumann Ω T (-C) _) hu.1 _ _ t ht x hx
      · intro y hy
        simpa [hu.2.1 hy] using csInf_le hlow (mem_image_of_mem ρ hy)
      · intro s hs y hy
        rw [exp_residual, hu.2.2 s hs y hy]
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (abs_le.mp (hc s hs y hy)).1)
          (mul_nonneg (Real.exp_pos _).le hmin)
    · apply hcompare u _ hu.1 (exp_neumann Ω T C _) _ _ t ht x hx
      · intro y hy
        simpa [hu.2.1 hy] using le_csSup hupp (mem_image_of_mem ρ hy)
      · intro s hs y hy
        rw [exp_residual, hu.2.2 s hs y hy]
        exact mul_nonneg (sub_nonneg.mpr (abs_le.mp (hc s hs y hy)).2)
          (mul_nonneg (Real.exp_pos _).le hmax)
  refine ⟨hbds, ?_, ?_⟩
  · by_cases hf : ∃ a : ℝ → ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x = a t
    · obtain ⟨a, ha⟩ := hf
      intro t ht x hx
      have hval (y : Space n) (hy : y ∈ Ω) : ρ y = a 0 :=
        (hu.2.1 hy).symm.trans (ha 0 hzero y (subset_closure hy))
      have heq : ρ '' Ω = {a 0} := by
        ext r
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact mem_singleton_iff.mpr (hval y hy)
        · intro hr
          exact ⟨x, hx, (hval x hx).trans (mem_singleton_iff.mp hr).symm⟩
      have hmin : 0 < sInf (ρ '' Ω) := by
        rw [heq, csInf_singleton, ← hval x hx]
        exact hρ x hx
      exact (mul_pos (Real.exp_pos _) hmin).trans_le (hbds t ht x (subset_closure hx)).1
    · exact hstrict ρ u hρ hu hf
  · intro v hv t ht x hx
    apply le_antisymm
    · exact hcompare u v hu.1 hv.1 (fun y hy => le_of_eq ((hu.2.1 hy).trans (hv.2.1 hy).symm))
        (fun s hs y hy => le_of_eq ((hu.2.2 s hs y hy).trans (hv.2.2 s hs y hy).symm)) t ht x hx
    · exact hcompare v u hv.1 hu.1 (fun y hy => le_of_eq ((hv.2.1 hy).trans (hu.2.1 hy).symm))
        (fun s hs y hy => le_of_eq ((hv.2.2 s hs y hy).trans (hu.2.2 s hs y hy).symm)) t ht x hx

end OMA.R_mo_341772_R1
