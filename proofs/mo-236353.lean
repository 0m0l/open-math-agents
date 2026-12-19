/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement: @evnsnclr (968c315ac311a7325630965a4547bf9da0734c7f).
Original problem: Eduardo Longa, https://mathoverflow.net/questions/236353.
Proof adapted from @evnsnclr, lefttosolve2/open-math-agents PR #227153.
PR commit credit: @evnsnclr.
Source: https://github.com/evnsnclr/open-math-agents/blob/f76e77c5613691b8d381a16911dfc0f06dcee230/proofs/mo-236353.lean
Source commit: f76e77c5613691b8d381a16911dfc0f06dcee230
Changes: added attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_236353

/- Crux. For every n : ℕ, every Type u M with a topology, a charted-space structure
modelled on Euc n, a smooth manifold structure, and compactness, and every
f : NorthernHypersurface n M, suppose that for every x : M the linear map
mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) f.normal x is injective.
Then there exists t : ℝ with 0 < t such that for every x : M and every
v : TangentSpace 𝓘(ℝ, Euc n) x with v ≠ 0,
  ‖d (x ↦ unit (A_t (f.toFun x)))_x v‖ <
  ‖d (x ↦ unit (B_t (f.normal x)))_x v‖.
Here d is the manifold differential into Euc (n + 2), unit z is ‖z‖⁻¹ • z,
A_t multiplies the first n + 1 coordinates by t and preserves the last,
and B_t preserves the first n + 1 coordinates and multiplies the last by t.

The projective compression is the one in Longa and Ripoll, arXiv:1609.02099,
proof of Theorem 1.4. -/

open OMA.S_mo_236353
open scoped Manifold ContDiff Topology Bundle
open Set Filter Bundle

namespace Compression

noncomputable section

variable {d : ℕ}

private def unitVec (z : Euc d) : Euc d := ‖z‖⁻¹ • z

private theorem norm_unitVec {z : Euc d} (hz : z ≠ 0) : ‖unitVec z‖ = 1 := by
  rw [unitVec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

private theorem unitVec_smul {a : ℝ} (ha : 0 < a) (z : Euc d) :
    unitVec (a • z) = unitVec z := by
  simp [unitVec, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_inv_rev, smul_smul, ha.ne']

private def unitDeriv (z : Euc d) : Euc d →L[ℝ] Euc d :=
  ‖z‖⁻¹ • (ContinuousLinearMap.id ℝ (Euc d) -
    (‖z‖ ^ 2)⁻¹ • (innerSL ℝ z).smulRight z)

private theorem unitDeriv_apply (z w : Euc d) :
    unitDeriv z w = ‖z‖⁻¹ • (w - ((‖z‖ ^ 2)⁻¹ * inner ℝ z w) • z) := by
  simp [unitDeriv, smul_smul]

private theorem unitDeriv_eq_zero_iff {z w : Euc d} (hz : z ≠ 0) :
    unitDeriv z w = 0 ↔ ∃ c : ℝ, w = c • z := by
  have hn := norm_ne_zero_iff.mpr hz
  rw [unitDeriv_apply, smul_eq_zero, inv_eq_zero, or_iff_right hn, sub_eq_zero]
  constructor
  · intro h
    exact ⟨_, h⟩
  · rintro ⟨c, rfl⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    congr 1
    field_simp

private theorem hasFDerivAt_unitVec {z : Euc d} (hz : z ≠ 0) :
    HasFDerivAt unitVec (unitDeriv z) z := by
  have hn := norm_ne_zero_iff.mpr hz
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  rw [show (fun w : Euc d => √(‖w‖ ^ 2)) = norm by
    funext w; exact Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg z)] at h
  have hi := (hasFDerivAt_inv hn).comp z h
  have hd := hi.smul (hasFDerivAt_id z)
  have he :
      unitDeriv z = ‖z‖⁻¹ • ContinuousLinearMap.id ℝ (Euc d) +
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(‖z‖ ^ 2)⁻¹)) ∘SL
          ((1 / (2 * ‖z‖)) • 2 • innerSL ℝ z)).smulRight z := by
    ext w : 1
    simp only [unitDeriv_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [smul_sub, sub_eq_add_neg, ← neg_smul, smul_smul]
    congr 1
    apply congrArg (fun r : ℝ => r • z)
    field_simp [hn]
    ring
  rw [he]
  exact hd

private theorem contDiffAt_unitVec {z : Euc d} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ unitVec z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

private theorem continuousAt_unitDeriv_apply {X : Type*} [TopologicalSpace X]
    {z w : X → Euc d} {x : X} (hz : ContinuousAt z x) (hw : ContinuousAt w x)
    (hn : z x ≠ 0) : ContinuousAt (fun y => unitDeriv (z y) (w y)) x := by
  simp only [unitDeriv_apply]
  have hx := norm_ne_zero_iff.mpr hn
  exact (hz.norm.inv₀ hx).smul
    (hw.sub ((((hz.norm.pow 2).inv₀ (pow_ne_zero 2 hx)).mul (hz.inner hw)).smul hz))

variable {n : ℕ}

private def pole : Euc (n + 2) := EuclideanSpace.single (Fin.last (n + 1)) 1

private theorem inner_pole (z : Euc (n + 2)) : inner ℝ pole z = z (Fin.last (n + 1)) := by
  simp [pole, EuclideanSpace.inner_single_left]

private theorem pole_last : (pole : Euc (n + 2)) (Fin.last (n + 1)) = 1 := by
  simp [pole, EuclideanSpace.single]

private def axisScale (a b : ℝ) : Euc (n + 2) →L[ℝ] Euc (n + 2) :=
  a • ContinuousLinearMap.id ℝ _ + (b - a) • (innerSL ℝ pole).smulRight pole

private theorem axisScale_apply (a b : ℝ) (z : Euc (n + 2)) :
    axisScale a b z = a • z + ((b - a) * z (Fin.last (n + 1))) • pole := by
  simp [axisScale, inner_pole, smul_smul]

private theorem axisScale_coord (a b : ℝ) (z : Euc (n + 2)) (i : Fin (n + 2)) :
    axisScale a b z i = (if i = Fin.last (n + 1) then b else a) * z i := by
  rw [axisScale_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst i
    rw [pole_last]
    ring
  · simp [pole, EuclideanSpace.single, h]

private theorem axisScale_mul (a b c e : ℝ) (z : Euc (n + 2)) :
    axisScale a b (axisScale c e z) = axisScale (a * c) (b * e) z := by
  apply PiLp.ext
  intro i
  simp only [axisScale_coord]
  split_ifs <;> ring

private theorem axisScale_one (z : Euc (n + 2)) : axisScale 1 1 z = z := by
  simp [axisScale_apply]

private theorem axisScale_injective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (axisScale (n := n) a b) := by
  apply Function.LeftInverse.injective (g := axisScale a⁻¹ b⁻¹)
  intro z
  simp only [axisScale_mul, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, axisScale_one]

private theorem axisScale_pair (t : ℝ) (p q : Euc (n + 2)) :
    inner ℝ (axisScale 1 t q) (axisScale t 1 p) = t * inner ℝ q p := by
  have hs (a b : ℝ) (u v : Euc (n + 2)) :
      inner ℝ (axisScale a b u) v = inner ℝ u (axisScale a b v) := by
    simp only [axisScale_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, inner_smul_right, inner_pole]
    rw [show inner ℝ u (pole : Euc (n + 2)) = u (Fin.last (n + 1)) from
      (real_inner_comm _ _).trans (inner_pole u)]
    ring
  rw [hs, axisScale_mul, one_mul, mul_one, axisScale_apply]
  simp [inner_smul_right]

private theorem axisScale_ne_zero_of_last (t : ℝ) {z : Euc (n + 2)}
    (hz : z (Fin.last (n + 1)) ≠ 0) : axisScale t 1 z ≠ 0 := by
  intro h
  apply hz
  have he := congrArg (fun v : Euc (n + 2) => v (Fin.last (n + 1))) h
  simpa [axisScale_coord] using he

private theorem axisScale_zero_imp {w : Euc (n + 2)} (h : axisScale 1 0 w = 0) :
    w = w (Fin.last (n + 1)) • pole := by
  rw [axisScale_apply] at h
  simp only [one_smul, zero_sub, neg_mul, one_mul, neg_smul, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

private theorem axisScale_normal_kernel {p w : Euc (n + 2)}
    (hp : p (Fin.last (n + 1)) ≠ 0) (hw : inner ℝ w p = 0)
    (t : ℝ) (ht : axisScale 1 t w = 0) : w = 0 := by
  have h := congrArg (axisScale 1 0 (n := n)) ht
  simp only [axisScale_mul, one_mul, zero_mul, map_zero] at h
  have he := axisScale_zero_imp h
  have hz : w (Fin.last (n + 1)) = 0 := by
    nth_rw 1 [he] at hw
    rw [real_inner_smul_left, inner_pole] at hw
    exact (mul_eq_zero.mp hw).resolve_right hp
  rwa [hz, zero_smul] at he

private theorem continuousAt_axisScale_apply {X : Type*} [TopologicalSpace X]
    {a b : X → ℝ} {z : X → Euc (n + 2)} {x : X}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hz : ContinuousAt z x) :
    ContinuousAt (fun y => axisScale (a y) (b y) (z y)) x := by
  simp only [axisScale_apply]
  have hc : ContinuousAt (fun y => z y (Fin.last (n + 1))) x := by
    simp_rw [← inner_pole]
    exact continuousAt_const.inner hz
  exact (ha.smul hz).add (((hb.sub ha).mul hc).smul continuousAt_const)


variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold 𝓘(ℝ, Euc n) ∞ M]

private abbrev TB := TangentBundle 𝓘(ℝ, Euc n) M
private abbrev TS (x : M) := TangentSpace 𝓘(ℝ, Euc n) x

/- Use the unit sphere in each tangent trivialization, then apply compactness on M. -/
private theorem eventually_unit_tangent [CompactSpace M]
    {P : ℝ → TB (n := n) (M := M) → Prop}
    (hP : IsOpen {p : ℝ × TB (n := n) (M := M) | P p.1 p.2})
    (hscale : ∀ (t : ℝ) (x : M) (v : TS (n := n) x) (c : ℝ), c ≠ 0 →
      P t ⟨x, c • v⟩ → P t ⟨x, v⟩)
    (h0 : ∀ (x : M) (v : TS (n := n) x), v ≠ 0 → P 0 ⟨x, v⟩) :
    ∃ t : ℝ, 0 < t ∧ ∀ (x : M) (v : TS (n := n) x), v ≠ 0 → P t ⟨x, v⟩ := by
  let G : Set (ℝ × M) := {p | ∀ (v : TS (n := n) p.2), v ≠ 0 → P p.1 ⟨p.2, v⟩}
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, x⟩ hx
    let e := trivializationAt (Euc n) (TangentSpace 𝓘(ℝ, Euc n)) x
    have hxe : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    let pull : (ℝ × M) × Euc n → ℝ × TB (n := n) (M := M) :=
      fun q => (q.1.1, ⟨q.1.2, e.symm q.1.2 q.2⟩)
    let D : Set ((ℝ × M) × Euc n) := {q | q.1.2 ∈ e.baseSet}
    have hD : IsOpen D := e.open_baseSet.preimage (continuous_snd.comp continuous_fst)
    have hpull : ContinuousOn pull D := by
      apply continuous_fst.fst.continuousOn.prodMk
      exact e.continuousOn_symm.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
        (fun q hq => ⟨hq, mem_univ _⟩)
    let S := D ∩ pull ⁻¹' {p | P p.1 p.2}
    have hS : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro q hq
      have hd := hD.mem_nhds hq.1
      exact inter_mem hd
        ((hpull.continuousAt hd).preimage_mem_nhds (hP.mem_nhds hq.2))
    have hST : ({(t, x)} : Set (ℝ × M)) ×ˢ Metric.sphere (0 : Euc n) 1 ⊆ S := by
      rintro ⟨⟨s, y⟩, w⟩ ⟨hy, hw⟩
      have heq : (s, y) = (t, x) := mem_singleton_iff.mp hy
      cases heq
      have hw0 : w ≠ 0 := by
        have h := mem_sphere_zero_iff_norm.mp hw
        exact fun he => by simp [he] at h
      refine ⟨hxe, ?_⟩
      change P t ⟨x, e.symm x w⟩
      apply hx
      rw [← e.linearEquivAt_symm_apply (R := ℝ) x hxe]
      exact fun h => hw0 ((e.linearEquivAt ℝ x hxe).symm.injective (h.trans (map_zero _).symm))
    obtain ⟨U, V, hU, _, htU, hV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : Euc n) 1) hS hST
    have hbase : {(q : ℝ × M) | q.2 ∈ e.baseSet} ∈ 𝓝 (t, x) :=
      (e.open_baseSet.preimage continuous_snd).mem_nhds hxe
    refine mem_of_superset (inter_mem (hU.mem_nhds (htU (mem_singleton _))) hbase) ?_
    rintro ⟨s, y⟩ ⟨hyU, hye⟩ v hv
    let L := e.linearEquivAt ℝ y hye
    let w := L v
    have hw : w ≠ 0 := fun h => hv (L.injective (h.trans (map_zero _).symm))
    have hn := norm_ne_zero_iff.mpr hw
    have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : Euc n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ hn
    have hh := hUV (show ((s, y), ‖w‖⁻¹ • w) ∈ U ×ˢ V from ⟨hyU, hV hunit⟩)
    apply hscale s y v ‖w‖⁻¹ (inv_ne_zero hn)
    have h := hh.2
    change P s ⟨y, e.symm y (‖w‖⁻¹ • w)⟩ at h
    rwa [← e.linearEquivAt_symm_apply (R := ℝ) y hye, map_smul,
      show (e.linearEquivAt ℝ y hye).symm w = v from L.symm_apply_apply v] at h
  have hzG : ({0} : Set ℝ) ×ˢ (univ : Set M) ⊆ G := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have : t = 0 := mem_singleton_iff.mp ht
    subst t
    exact h0 x
  obtain ⟨U, V, hU, _, h0U, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hG hzG
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0U (mem_singleton _)))
  have hε' : ε / 2 ∈ U := hεU (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  exact ⟨ε / 2, by positivity, fun x => hUV (show (ε / 2, x) ∈ U ×ˢ V from ⟨hε', hV (mem_univ x)⟩)⟩


private abbrev dvec (n : ℕ) {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (s : M → Euc d) (x : M) :
    TS (n := n) x →L[ℝ] Euc d := mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc d) s x

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem dvec_self_orthogonal {d : ℕ} {s : M → Euc d} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc d) s x)
    {c : ℝ} (hc : ∀ y, ‖s y‖ ^ 2 = c) (v : TS (n := n) x) :
    inner ℝ (s x) (dvec n s x v) = 0 := by
  have hd := (hasStrictFDerivAt_norm_sq (s x)).hasFDerivAt.hasMFDerivAt.comp x hs.hasMFDerivAt
  have he := hd.mfderiv
  have hc' : (fun y : M => ‖s y‖ ^ 2) = fun _ => c := funext hc
  change mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, ℝ) (fun y => ‖s y‖ ^ 2) x =
    (2 • innerSL ℝ (s x)).comp (dvec n s x) at he
  rw [hc', mfderiv_const] at he
  have hv : ((2 • innerSL ℝ (s x)).comp (dvec n s x)) v = 0 := by
    rw [← he]
    rfl
  rw [ContinuousLinearMap.comp_apply, two_smul, add_apply,
    innerSL_apply_apply] at hv
  linarith

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem dvec_sphere
    (f : NorthernHypersurface n M) (x : M) (v : TS (n := n) x) :
    inner ℝ (f.toFun x) (dvec n f.toFun x v) = 0 :=
  dvec_self_orthogonal (f.smooth.mdifferentiableAt (by simp))
    (fun y => by rw [f.onSphere y, one_pow]) v

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem dvec_normal_orthogonal
    (f : NorthernHypersurface n M) (x : M) (v : TS (n := n) x) :
    inner ℝ (dvec n f.normal x v) (f.toFun x) = 0 ∧
      inner ℝ (dvec n f.normal x v) (f.normal x) = 0 := by
  have hp := dvec_sphere f x v
  have hn : inner ℝ (f.normal x) (dvec n f.normal x v) = 0 :=
    dvec_self_orthogonal (f.normalSmooth.mdifferentiableAt (by simp))
      (fun y => by rw [f.normalUnit y, one_pow]) v
  have hs := f.smooth.mdifferentiableAt (x := x) (by simp)
  have ht := f.normalSmooth.mdifferentiableAt (x := x) (by simp)
  have hc : ∀ y, ‖f.normal y + f.toFun y‖ ^ 2 = (2 : ℝ) := by
    intro y
    rw [norm_add_sq_real, f.normalInSphere y, f.onSphere y, f.normalUnit y]
    norm_num
  have hh := dvec_self_orthogonal (ht.add hs) hc v
  change inner ℝ (f.normal x + f.toFun x) (dvec n (f.normal + f.toFun) x v) = 0 at hh
  have hd : dvec n (f.normal + f.toFun) x = dvec n f.normal x + dvec n f.toFun x :=
    (ht.hasMFDerivAt.add hs.hasMFDerivAt).mfderiv
  have hnf : inner ℝ (f.normal x) (dvec n f.toFun x v) = 0 := f.normalOrthogonal x v
  rw [hd, add_apply, inner_add_left, inner_add_right, inner_add_right,
    hp, hn, hnf] at hh
  exact ⟨(real_inner_comm _ _).trans (by simpa using hh),
    (real_inner_comm _ _).trans hn⟩

private def projective (a b : ℝ) (z : Euc (n + 2)) : Euc (n + 2) :=
  unitVec (axisScale a b z)

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem projective_smooth {s : M → Euc (n + 2)}
    (hs : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) ∞ s)
    (a b : ℝ) (h : ∀ x, axisScale a b (s x) ≠ 0) :
    ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) ∞ (projective a b ∘ s) := by
  intro x
  have hc : ContDiffAt ℝ ∞ (projective a b) (s x) :=
    (contDiffAt_unitVec (h x)).comp (s x) (axisScale a b).contDiff.contDiffAt
  exact hc.contMDiffAt.comp x (hs x)

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem dvec_projective {s : M → Euc (n + 2)} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) s x)
    {a b : ℝ} (h : axisScale a b (s x) ≠ 0) (v : TS (n := n) x) :
    dvec n (projective a b ∘ s) x v =
      unitDeriv (axisScale a b (s x)) (axisScale a b (dvec n s x v)) := by
  have h' : HasFDerivAt (projective a b) ((unitDeriv (axisScale a b (s x))).comp (axisScale a b))
      (s x) := (hasFDerivAt_unitVec h).comp (s x) (axisScale a b).hasFDerivAt
  exact DFunLike.congr_fun (h'.hasMFDerivAt.comp x hs.hasMFDerivAt).mfderiv v

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem axisScale_normal_ne_zero (f : NorthernHypersurface n M)
    (t : ℝ) (x : M) : axisScale 1 t (f.normal x) ≠ 0 := by
  intro h
  have hz := axisScale_normal_kernel (f.northern x).ne' (f.normalInSphere x) t h
  have hu := f.normalUnit x
  rw [hz, norm_zero] at hu
  exact zero_ne_one hu

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem compressed_normal_deriv_ne_zero (f : NorthernHypersurface n M) (t : ℝ)
    (x : M) {w : Euc (n + 2)} (hw : w ≠ 0) (hwp : inner ℝ w (f.toFun x) = 0)
    (hwn : inner ℝ w (f.normal x) = 0) :
    unitDeriv (axisScale 1 t (f.normal x)) (axisScale 1 t w) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (unitDeriv_eq_zero_iff (axisScale_normal_ne_zero f t x)).mp h
  have hz : axisScale 1 t (w - c • f.normal x) = 0 := by rw [map_sub, map_smul, hc, sub_self]
  have horth : inner ℝ (w - c • f.normal x) (f.toFun x) = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hwp, f.normalInSphere x, mul_zero, sub_zero]
  have he := sub_eq_zero.mp (axisScale_normal_kernel (f.northern x).ne' horth t hz)
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, f.normalUnit x, one_pow,
    mul_one] at hwn
  exact hw (by rw [he, hwn, zero_smul])

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem compressed_position_zero (f : NorthernHypersurface n M)
    (x : M) (w : Euc (n + 2)) :
    unitDeriv (axisScale 0 1 (f.toFun x)) (axisScale 0 1 w) = 0 := by
  apply (unitDeriv_eq_zero_iff (axisScale_ne_zero_of_last 0 (f.northern x).ne')).mpr
  refine ⟨w (Fin.last (n + 1)) / f.toFun x (Fin.last (n + 1)), ?_⟩
  simp only [axisScale_apply, zero_smul, zero_add, sub_zero, one_mul, smul_smul]
  rw [div_mul_cancel₀ _ (f.northern x).ne']

private theorem continuous_dvec {d : ℕ} {s : M → Euc d}
    (hs : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc d) ∞ s) :
    Continuous (fun p : TB (n := n) (M := M) => dvec n s p.1 p.2) := by
  exact (contMDiff_snd_tangentBundle_modelSpace (Euc d) 𝓘(ℝ, Euc d) (n := ∞)).continuous.comp
    (hs.continuous_tangentMap (by simp))


private def transformedDeriv (a b : ℝ) (s : M → Euc (n + 2)) (p : TB (n := n) (M := M)) :
    Euc (n + 2) :=
  unitDeriv (axisScale a b (s p.1)) (axisScale a b (dvec n s p.1 p.2))

private theorem continuous_transformedDeriv {s : M → Euc (n + 2)}
    (hs : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 2)) ∞ s)
    (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t x, axisScale (a t) (b t) (s x) ≠ 0) :
    Continuous (fun p : ℝ × TB (n := n) (M := M) =>
      transformedDeriv (a p.1) (b p.1) s p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply continuousAt_unitDeriv_apply
    (z := fun p : ℝ × TB (n := n) (M := M) => axisScale (a p.1) (b p.1) (s p.2.1))
    (w := fun p : ℝ × TB (n := n) (M := M) =>
      axisScale (a p.1) (b p.1) (dvec n s p.2.1 p.2.2))
  · have hproj := FiberBundle.continuous_proj (Euc n) (TangentSpace 𝓘(ℝ, Euc n) (M := M))
    exact continuousAt_axisScale_apply (ha.comp continuous_fst).continuousAt
      (hb.comp continuous_fst).continuousAt
      ((hs.continuous.comp (hproj.comp continuous_snd)).continuousAt)
  · exact continuousAt_axisScale_apply (ha.comp continuous_fst).continuousAt
      (hb.comp continuous_fst).continuousAt ((continuous_dvec hs).comp continuous_snd).continuousAt
  · exact h p.1 p.2.1

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem transformedDeriv_smul (a b : ℝ) (s : M → Euc (n + 2))
    (x : M) (v : TS (n := n) x) (c : ℝ) :
    transformedDeriv a b s ⟨x, c • v⟩ = c • transformedDeriv a b s ⟨x, v⟩ := by
  simp [transformedDeriv, map_smul]

private theorem projective_curvature_bound [CompactSpace M]
    (f : NorthernHypersurface n M)
    (hinj : ∀ x, Function.Injective (dvec n f.normal x)) :
    ∃ t : ℝ, 0 < t ∧ ∀ (x : M) (v : TS (n := n) x), v ≠ 0 →
      ‖dvec n (projective t 1 ∘ f.toFun) x v‖ <
      ‖dvec n (projective 1 t ∘ f.normal) x v‖ := by
  let hp (t : ℝ) (x : M) := axisScale_ne_zero_of_last t (f.northern x).ne'
  let hn (t : ℝ) (x : M) := axisScale_normal_ne_zero f t x
  let P (t : ℝ) (p : TB (n := n) (M := M)) :=
    ‖transformedDeriv t 1 f.toFun p‖ < ‖transformedDeriv 1 t f.normal p‖
  have hP : IsOpen {p : ℝ × TB (n := n) (M := M) | P p.1 p.2} :=
    isOpen_lt
      (continuous_transformedDeriv f.smooth id (fun _ => 1) continuous_id continuous_const hp).norm
      (continuous_transformedDeriv f.normalSmooth (fun _ => 1) id continuous_const continuous_id hn).norm
  have hscale (t : ℝ) (x : M) (v : TS (n := n) x) (c : ℝ) (hc : c ≠ 0)
      (h : P t ⟨x, c • v⟩) : P t ⟨x, v⟩ := by
    dsimp only [P] at h ⊢
    simp only [transformedDeriv_smul, norm_smul] at h
    exact (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hc)).mp h
  -- At zero the position is constant, and the normalized horizontal normal still has
  -- injective differential. Strict comparison then persists at a uniform positive scale.
  have h0 (x : M) (v : TS (n := n) x) (hv : v ≠ 0) : P 0 ⟨x, v⟩ := by
    change ‖unitDeriv (axisScale 0 1 (f.toFun x)) (axisScale 0 1 (dvec n f.toFun x v))‖ <
      ‖unitDeriv (axisScale 1 0 (f.normal x)) (axisScale 1 0 (dvec n f.normal x v))‖
    rw [compressed_position_zero, norm_zero]
    obtain ⟨hwp, hwn⟩ := dvec_normal_orthogonal f x v
    exact norm_pos_iff.mpr (compressed_normal_deriv_ne_zero f 0 x
      (fun he => hv (hinj x (he.trans (map_zero _).symm))) hwp hwn)
  obtain ⟨t, ht, h⟩ := eventually_unit_tangent hP hscale h0
  refine ⟨t, ht, fun x v hv => ?_⟩
  rw [dvec_projective (f.smooth.mdifferentiableAt (by simp)) (hp t x),
    dvec_projective (f.normalSmooth.mdifferentiableAt (by simp)) (hn t x)]
  exact h x v hv

private theorem projective_inverse {t : ℝ} (ht : 0 < t) {p : Euc (n + 2)} (hp : ‖p‖ = 1) :
    projective t⁻¹ 1 (projective t 1 p) = p := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hz : axisScale t 1 p ≠ 0 := fun h =>
    hp0 (axisScale_injective ht.ne' one_ne_zero (h.trans (map_zero _).symm))
  unfold projective
  rw [show unitVec (axisScale t 1 p) = ‖axisScale t 1 p‖⁻¹ • axisScale t 1 p from rfl,
    map_smul, unitVec_smul (inv_pos.mpr (norm_pos_iff.mpr hz)), axisScale_mul,
    inv_mul_cancel₀ ht.ne', one_mul, axisScale_one]
  simp [unitVec, hp]

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private theorem projective_immersion (f : NorthernHypersurface n M)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Function.Injective (dvec n (projective t 1 ∘ f.toFun) x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hp := axisScale_ne_zero_of_last t (f.northern x).ne'
  rw [dvec_projective (f.smooth.mdifferentiableAt (by simp)) hp] at hv
  obtain ⟨c, hc⟩ := (unitDeriv_eq_zero_iff hp).mp hv
  have he : dvec n f.toFun x v = c • f.toFun x :=
    axisScale_injective ht.ne' one_ne_zero (by rwa [map_smul])
  have ho := dvec_sphere f x v
  rw [he, inner_smul_right, real_inner_self_eq_norm_sq, f.onSphere x, one_pow, mul_one] at ho
  rw [ho, zero_smul] at he
  exact f.immersion x (he.trans (map_zero _).symm)

omit [IsManifold 𝓘(ℝ, Euc n) ∞ M] in
private def compress [CompactSpace M] (f : NorthernHypersurface n M)
    (t : ℝ) (ht : 0 < t) : NorthernHypersurface n M where
  toFun := projective t 1 ∘ f.toFun
  smooth := projective_smooth f.smooth t 1 (fun x => axisScale_ne_zero_of_last t (f.northern x).ne')
  embedding := by
    have hsm := projective_smooth f.smooth t 1 (fun x => axisScale_ne_zero_of_last t (f.northern x).ne')
    refine (hsm.continuous.isClosedEmbedding ?_).isEmbedding
    intro x y he
    apply f.embedding.injective
    simpa only [Function.comp_apply, projective_inverse ht (f.onSphere _)] using
      congrArg (projective t⁻¹ 1) he
  immersion := projective_immersion f ht
  onSphere := fun x => norm_unitVec (axisScale_ne_zero_of_last t (f.northern x).ne')
  northern := by
    intro x
    simp only [Function.comp_apply, projective, unitVec, PiLp.smul_apply, smul_eq_mul,
      axisScale_coord, if_true, one_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (axisScale_ne_zero_of_last t (f.northern x).ne')))
      (f.northern x)
  normal := projective 1 t ∘ f.normal
  normalSmooth := projective_smooth f.normalSmooth 1 t (axisScale_normal_ne_zero f t)
  normalUnit := fun x => norm_unitVec (axisScale_normal_ne_zero f t x)
  normalInSphere := by
    intro x
    simp only [Function.comp_apply, projective, unitVec, real_inner_smul_left, inner_smul_right,
      axisScale_pair, f.normalInSphere x, mul_zero]
  normalOrthogonal := by
    intro x v
    change inner ℝ (projective 1 t (f.normal x)) (dvec n (projective t 1 ∘ f.toFun) x v) = 0
    rw [dvec_projective (f.smooth.mdifferentiableAt (by simp))
      (axisScale_ne_zero_of_last t (f.northern x).ne')]
    have hnf : inner ℝ (f.normal x) (dvec n f.toFun x v) = 0 := f.normalOrthogonal x v
    simp only [projective, unitVec, unitDeriv_apply, real_inner_smul_left, inner_smul_right,
      inner_sub_right, axisScale_pair, hnf, f.normalInSphere x, mul_zero,
      sub_zero]

end

end Compression

theorem OMA.solution : type_of% @OMA.S_mo_236353.main := by
  intro n M _ _ _ _ _ f h
  have hi (x : M) : Function.Injective (Compression.dvec n f.normal x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hv'
    exact h x 0 ⟨v, hv', by
      change -(Compression.dvec n f.normal x v) = (0 : ℝ) • Compression.dvec n f.toFun x v
      rw [hv, neg_zero, zero_smul]⟩ rfl
  obtain ⟨t, ht, hbound⟩ := Compression.projective_curvature_bound f hi
  let g := Compression.compress f t ht
  refine ⟨g, fun x k hk => ?_⟩
  obtain ⟨v, hv, he⟩ := hk
  change -(Compression.dvec n g.normal x v) = k • Compression.dvec n g.toFun x v at he
  have hnorm := congrArg norm he
  rw [norm_neg, norm_smul, Real.norm_eq_abs] at hnorm
  have hb : ‖Compression.dvec n g.toFun x v‖ < ‖Compression.dvec n g.normal x v‖ := hbound x v hv
  rw [hnorm] at hb
  have hp : 0 < ‖Compression.dvec n g.toFun x v‖ :=
    norm_pos_iff.mpr (fun h => hv (g.immersion x (h.trans (map_zero _).symm)))
  exact (mul_lt_mul_iff_left₀ hp).mp (by simpa only [one_mul] using hb)
