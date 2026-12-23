import OMAStatements.S_mo_413716
import Mathlib
-- Credit: @pankajarm
/-!
Isometric copy of L1(0,1) in every predual of a type III von Neumann algebra.

Outline. The predual E is viewed as the space F of normal functionals inside the dual of M (structure PD).
Spectral projections and one-sided module properties of F are obtained from weak-star compactness.
In a GNS representation of a normal state without type I corner, the real subspaces attached to M and to its
commutant (Rieffel and van Daele) give small projections which almost commute with the state.
An exhaustion argument then splits every normal state into two halves of equal mass up to a small
norm perturbation, and iterating gives a normal state centralising a dyadic tree of projections.
The tree spans an isometric copy of L1(0,1). The route avoids modular theory.
-/
section PartA
open Filter Topology
namespace X413
universe u
section A
variable {M : Type u} [CStarAlgebra M]

lemma norm_orth {x c : M} (y : M) (h : x * c = 0) :
    ‖x + y * star c‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y * star c‖ ^ 2 := by
  have h' : star c * star x = 0 := by rw [← star_mul, h, star_zero]
  have e : (x + y * star c) * star (x + y * star c) = x * star x + (y * star c) * star (y * star c) := by
    simp only [star_add, star_mul, star_star, add_mul, mul_add]
    have e1 : x * (c * star y) = 0 := by rw [← mul_assoc, h, zero_mul]
    have e2 : y * star c * star x = 0 := by rw [mul_assoc, h', mul_zero]
    rw [e1, e2]; simp
  rw [sq, sq, sq, ← CStarRing.norm_self_mul_star, e, ← CStarRing.norm_self_mul_star (x := x),
    ← CStarRing.norm_self_mul_star (x := y * star c)]
  exact norm_add_le _ _

lemma ann_aux [PartialOrder M] [StarOrderedRing M] {a c : M} (hc : ‖c‖ ≤ 1)
    (h : ∀ y : M, ‖a + y * star c‖ ^ 2 ≤ 1 + ‖y * star c‖ ^ 2) : a * c = 0 := by
  set d := c * star c with hd
  have d0 : 0 ≤ d := mul_star_self_nonneg c
  have dsa : star d = d := (IsSelfAdjoint.of_nonneg d0).star_eq
  have d1 : d ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg d d0, hd, CStarRing.norm_self_mul_star]
    nlinarith [norm_nonneg c]
  have d2 : 0 ≤ d * (1 - d) := by
    refine Commute.mul_nonneg d0 (sub_nonneg.2 d1) ?_
    exact (Commute.one_right d).sub_right (Commute.refl d)
  have key : ∀ l : ℝ, 0 ≤ l → (1 + l) ^ 2 * ‖a * d‖ ^ 2 ≤ ‖a + (l • (a * d))‖ ^ 2 := by
    intro l hl
    have hpos : 0 ≤ (1 : M) - d + d * (1 - d) + (2 * l) • (d * (1 - d)) :=
      add_nonneg (add_nonneg (sub_nonneg.2 d1) d2) (smul_nonneg (by positivity) d2)
    have e1 : ((1 + l) • (a * d)) * star ((1 + l) • (a * d)) +
        a * ((1 : M) - d + d * (1 - d) + (2 * l) • (d * (1 - d))) * star a
        = (a + (l • (a * d))) * star (a + (l • (a * d))) := by
      simp only [star_add, star_smul, star_mul, dsa, star_trivial]
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        add_smul, one_smul, mul_one, ← mul_assoc, smul_add, smul_sub, two_mul]
      module
    have e2 : ((1 + l) • (a * d)) * star ((1 + l) • (a * d)) ≤
        (a + (l • (a * d))) * star (a + (l • (a * d))) := by
      rw [← e1]
      exact le_add_of_nonneg_right (star_right_conjugate_nonneg hpos a)
    have e3 := CStarAlgebra.norm_le_norm_of_nonneg_of_le (mul_star_self_nonneg _) e2
    rw [CStarRing.norm_self_mul_star, CStarRing.norm_self_mul_star, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at e3
    nlinarith [e3]
  have hN : ‖a * d‖ ^ 2 = 0 := by
    by_contra hne
    have hp : 0 < ‖a * d‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have k : ∀ l : ℝ, 0 ≤ l → (1 + 2 * l) * ‖a * d‖ ^ 2 ≤ 1 := by
      intro l hl
      have h1 := key l hl
      have h2 := h (l • (a * c))
      have h3 : (l • (a * c)) * star c = l • (a * d) := by rw [smul_mul_assoc, mul_assoc]
      rw [h3] at h2
      rw [norm_smul l, Real.norm_eq_abs, abs_of_nonneg hl] at h2
      nlinarith
    have := k (1 / ‖a * d‖ ^ 2) (by positivity)
    have h5 : 1 / ‖a * d‖ ^ 2 * ‖a * d‖ ^ 2 = 1 := one_div_mul_cancel hp.ne'
    nlinarith
  have h0 : a * d = 0 := by simpa using hN
  have h1 : (a * c) * star (a * c) = 0 := by
    rw [star_mul, mul_assoc, ← mul_assoc c, ← hd, ← mul_assoc, h0, zero_mul]
  exact (CStarRing.mul_star_self_eq_zero_iff _).1 h1

lemma ann1 [PartialOrder M] [StarOrderedRing M] {a c : M}
    (h : ∀ y : M, ‖a + y * star c‖ ^ 2 ≤ 1 + ‖y * star c‖ ^ 2) : a * c = 0 := by
  set t : ℝ := (‖c‖ + 1)⁻¹ with ht
  have tp : 0 < t := by positivity
  have h1 : a * (t • c) = 0 := by
    apply ann_aux
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos tp, ht, inv_mul_le_iff₀ (by positivity)]; linarith
    · intro y
      have := h (t • y)
      simpa [star_smul, mul_smul_comm, smul_mul_assoc] using this
  rw [mul_smul_comm] at h1
  exact (smul_eq_zero.1 h1).resolve_left tp.ne'

/-- abstract predual, seen inside the dual -/
structure PD (F : Submodule ℂ (M →L[ℂ] ℂ)) : Prop where
  closed : IsClosed (F : Set (M →L[ℂ] ℂ))
  cpt : ∀ (U : Ultrafilter M) (r : ℝ), (∀ᶠ x in (U : Filter M), ‖x‖ ≤ r) →
    ∃ a : M, ‖a‖ ≤ r ∧ ∀ f ∈ F, Tendsto f (U : Filter M) (𝓝 (f a))
  sep : ∀ a : M, (∀ f ∈ F, f a = 0) → a = 0
  mem : ∀ f : M →L[ℂ] ℂ, (∀ (U : Ultrafilter M) (a : M), (∀ᶠ x in (U : Filter M), ‖x‖ ≤ 1) →
    (∀ g ∈ F, Tendsto g (U : Filter M) (𝓝 (g a))) → Tendsto f (U : Filter M) (𝓝 (f a))) → f ∈ F

def WL (F : Submodule ℂ (M →L[ℂ] ℂ)) (U : Ultrafilter M) (a : M) : Prop :=
  ∀ f ∈ F, Tendsto f (U : Filter M) (𝓝 (f a))

variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

lemma PD.uniq (hF : PD F) {U : Ultrafilter M} {a b : M} (ha : WL F U a) (hb : WL F U b) : a = b := by
  rw [← sub_eq_zero]
  apply hF.sep
  intro f hf
  rw [map_sub, tendsto_nhds_unique (ha f hf) (hb f hf), sub_self]

lemma PD.norm_lim (hF : PD F) {U : Ultrafilter M} {a : M} {r : ℝ} (ha : WL F U a)
    (h : ∀ᶠ x in (U : Filter M), ‖x‖ ≤ r) : ‖a‖ ≤ r := by
  obtain ⟨b, hb, hb'⟩ := hF.cpt U r h
  rwa [hF.uniq ha hb']

lemma WL.map_affine {U : Ultrafilter M} {a : M} (ha : WL F U a) (b : M) (t : ℂ) :
    WL F (U.map (fun x => b + t • x)) (b + t • a) := by
  intro f hf
  rw [Ultrafilter.coe_map, tendsto_map'_iff]
  have : (f ∘ fun x => b + t • x) = fun x => f b + t * f x := by
    funext x; simp
  rw [this, map_add, map_smul, smul_eq_mul]
  exact ((ha f hf).const_mul t).const_add _

lemma PD.ann [PartialOrder M] [StarOrderedRing M] (hF : PD F) {U : Ultrafilter M} {a c : M}
    (ha : WL F U a) (h1 : ∀ᶠ x in (U : Filter M), ‖x‖ ≤ 1)
    (h2 : ∀ᶠ x in (U : Filter M), x * c = 0) : a * c = 0 := by
  apply ann1
  intro y
  have h3 := ha.map_affine (y * star c) 1
  have h4 := hF.norm_lim (r := √(1 + ‖y * star c‖ ^ 2)) h3 (by
    rw [Ultrafilter.coe_map, eventually_map]
    filter_upwards [h1, h2] with x hx hx'
    apply Real.le_sqrt_of_sq_le
    have := norm_orth y hx'
    rw [one_smul, add_comm]
    nlinarith [norm_nonneg x])
  rw [one_smul, add_comm] at h4
  have h5 := Real.sq_sqrt (show 0 ≤ 1 + ‖y * star c‖ ^ 2 by positivity)
  rw [← h5]
  exact pow_le_pow_left₀ (norm_nonneg _) h4 2

lemma ann1' [PartialOrder M] [StarOrderedRing M] {a c : M}
    (h : ∀ y : M, ‖a + star c * y‖ ^ 2 ≤ 1 + ‖star c * y‖ ^ 2) : c * a = 0 := by
  have : star a * star c = 0 := by
    apply ann1
    intro y
    have := h (star y)
    rw [← norm_star (a + _), ← norm_star (star c * _)] at this
    simpa [star_add, star_mul] using this
  rw [← star_mul] at this
  exact star_eq_zero.1 this

lemma PD.ann' [PartialOrder M] [StarOrderedRing M] (hF : PD F) {U : Ultrafilter M} {a c : M}
    (ha : WL F U a) (h1 : ∀ᶠ x in (U : Filter M), ‖x‖ ≤ 1)
    (h2 : ∀ᶠ x in (U : Filter M), c * x = 0) : c * a = 0 := by
  apply ann1'
  intro y
  have h3 := ha.map_affine (star c * y) 1
  have h4 := hF.norm_lim (r := √(1 + ‖star c * y‖ ^ 2)) h3 (by
    rw [Ultrafilter.coe_map, eventually_map]
    filter_upwards [h1, h2] with x hx hx'
    apply Real.le_sqrt_of_sq_le
    have hx2 : star x * star c = 0 := by rw [← star_mul, hx', star_zero]
    have := norm_orth (star y) hx2
    rw [← norm_star (star x + _), ← norm_star (star y * _), norm_star x] at this
    simp only [star_add, star_mul, star_star] at this
    rw [one_smul, add_comm]
    nlinarith [norm_nonneg x])
  rw [one_smul, add_comm] at h4
  have h5 := Real.sq_sqrt (show 0 ≤ 1 + ‖star c * y‖ ^ 2 by positivity)
  rw [← h5]
  exact pow_le_pow_left₀ (norm_nonneg _) h4 2

lemma PD.limProj [PartialOrder M] [StarOrderedRing M] (hF : PD F) {ι : Type*} (l : Filter ι)
    [NeBot l] (e : ι → M) (hsa : ∀ i, star (e i) = e i) (h1 : ∀ i, ‖e i‖ ≤ 1)
    (h2 : ∀ i, ‖1 - e i‖ ≤ 1) (h3 : ∀ m, ∀ᶠ n in l, (1 - e n) * e m = 0) :
    ∃ p : M, IsStarProjection p ∧ (∀ c, (∀ᶠ n in l, e n * c = 0) → p * c = 0) ∧
      (∀ c, (∀ᶠ n in l, (1 - e n) * c = 0) → (1 - p) * c = 0) ∧
      (∀ f ∈ F, ∀ z, Tendsto (fun n => f (e n)) l (𝓝 z) → f p = z) := by
  set V := Ultrafilter.of l with hV
  have hVl : (V : Filter ι) ≤ l := Ultrafilter.of_le l
  set U := V.map e with hU
  obtain ⟨p, hp1, hp⟩ := hF.cpt U 1 (by
    rw [hU, Ultrafilter.coe_map, eventually_map]; exact Eventually.of_forall h1)
  have hUn : ∀ᶠ x in (U : Filter M), ‖x‖ ≤ 1 := by
    rw [hU, Ultrafilter.coe_map, eventually_map]; exact Eventually.of_forall h1
  have A : ∀ c, (∀ᶠ n in l, e n * c = 0) → p * c = 0 := by
    intro c hc
    refine hF.ann hp hUn ?_
    rw [hU, Ultrafilter.coe_map, eventually_map]; exact hVl hc
  have B : ∀ c, (∀ᶠ n in l, (1 - e n) * c = 0) → (1 - p) * c = 0 := by
    intro c hc
    have h3 := WL.map_affine hp 1 (-1)
    have h4 : (1 : M) + (-1 : ℂ) • p = 1 - p := by simp [sub_eq_add_neg]
    rw [h4] at h3
    refine hF.ann h3 ?_ ?_
    · rw [hU, Ultrafilter.map_map, Ultrafilter.coe_map, eventually_map]
      refine Eventually.of_forall fun i => ?_
      simpa [sub_eq_add_neg] using h2 i
    · rw [hU, Ultrafilter.map_map, Ultrafilter.coe_map, eventually_map]
      filter_upwards [hVl hc] with i hi
      simpa [sub_eq_add_neg] using hi
  have C : ∀ m, (1 - p) * e m = 0 := fun m => B _ (h3 m)
  have D : p * (1 - star p) = 0 := by
    apply A
    refine Eventually.of_forall fun n => ?_
    have := congrArg star (C n)
    rwa [star_mul, star_sub, star_one, star_zero, hsa] at this
  have E : p = p * star p := by
    rw [mul_sub, mul_one, sub_eq_zero] at D; exact D
  have Es : star p = p := by
    conv_lhs => rw [E]
    rw [star_mul, star_star, ← E]
  refine ⟨p, ⟨?_, Es⟩, A, B, ?_⟩
  · rw [Es] at E; exact E.symm
  · intro f hf z hz
    have := hp f hf
    rw [hU, Ultrafilter.coe_map, tendsto_map'_iff] at this
    exact tendsto_nhds_unique this (hz.mono_left hVl)

end A
end X413
end PartA

section PartB
open Filter Topology
namespace X413
universe u
section B0
variable {M : Type u} [CStarAlgebra M]
noncomputable def rampf (a : ℝ) (n : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (n * (t - a) - 1))

lemma rampf_cont (a : ℝ) (n : ℕ) : Continuous (rampf a n) := by unfold rampf; fun_prop
lemma rampf_nonneg (a : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ rampf a n t := le_max_left _ _
lemma rampf_le (a : ℝ) (n : ℕ) (t : ℝ) : rampf a n t ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma rampf_zero {a : ℝ} {n : ℕ} {t : ℝ} (h : n * (t - a) ≤ 1) : rampf a n t = 0 := by
  unfold rampf
  exact max_eq_left (min_le_of_right_le (by linarith))
lemma rampf_one {a : ℝ} {n : ℕ} {t : ℝ} (h : 2 ≤ n * (t - a)) : rampf a n t = 1 := by
  unfold rampf
  rw [min_eq_left (by linarith)]; simp

lemma cfc_prod_zero {h : M} (hh : IsSelfAdjoint h) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hfg : ∀ t, f t * g t = 0) : cfc f h * cfc g h = 0 := by
  rw [← cfc_mul f g h hf.continuousOn hg.continuousOn]
  have : (fun x => f x * g x) = fun _ => 0 := funext hfg
  rw [this]; simp

lemma cfc_norm_le_one {h : M} (hh : IsSelfAdjoint h) {f : ℝ → ℝ} (hf : ∀ t, |f t| ≤ 1) :
    ‖cfc f h‖ ≤ 1 := norm_cfc_le zero_le_one fun t _ => hf t

lemma one_sub_cfc {h : M} (hh : IsSelfAdjoint h) {f : ℝ → ℝ} (hf : Continuous f) :
    1 - cfc f h = cfc (fun t => 1 - f t) h := by
  rw [cfc_sub (fun _ => (1 : ℝ)) f h continuousOn_const hf.continuousOn, cfc_const_one ℝ h]

lemma cfc_shift {h : M} (hh : IsSelfAdjoint h) (a : ℝ) :
    cfc (fun t : ℝ => t - a) h = h - a • (1 : M) := by
  rw [cfc_sub (fun t => t) (fun _ => a) h (by fun_prop) (by fun_prop), cfc_id' ℝ h, cfc_const a h]
  simp [Algebra.algebraMap_eq_smul_one]

end B0
section B
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

/-- left and right multiplication on functionals -/
noncomputable def lm (b : M) (f : M →L[ℂ] ℂ) : M →L[ℂ] ℂ := f.comp (ContinuousLinearMap.mul ℂ M b)
noncomputable def rm (b : M) (f : M →L[ℂ] ℂ) : M →L[ℂ] ℂ :=
  f.comp ((ContinuousLinearMap.mul ℂ M).flip b)
@[simp] lemma lm_apply (b : M) (f : M →L[ℂ] ℂ) (x : M) : lm b f x = f (b * x) := rfl
@[simp] lemma rm_apply (b : M) (f : M →L[ℂ] ℂ) (x : M) : rm b f x = f (x * b) := rfl

lemma PD.idem (hF : PD F) (S : M →L[ℂ] M) (n1 : ∀ x, ‖x‖ ≤ 1 → ‖S x‖ ≤ 1)
    (n2 : ∀ x, ‖x‖ ≤ 1 → ‖x - S x‖ ≤ 1) (hS : ∀ x, S (S x) = S x)
    (c1 : ∀ (U : Ultrafilter M) (a : M), WL F U a → (∀ᶠ x in (U : Filter M), ‖x‖ ≤ 1) →
      (∀ᶠ x in (U : Filter M), S x = x) → S a = a)
    (c2 : ∀ (U : Ultrafilter M) (a : M), WL F U a → (∀ᶠ x in (U : Filter M), ‖x‖ ≤ 1) →
      (∀ᶠ x in (U : Filter M), S x = 0) → S a = 0)
    (f : M →L[ℂ] ℂ) (hf : f ∈ F) : f.comp S ∈ F := by
  apply hF.mem
  intro U a hU ha
  have k1 : ∀ᶠ x in ((U.map S : Ultrafilter M) : Filter M), ‖x‖ ≤ 1 := by
    rw [Ultrafilter.coe_map, eventually_map]; filter_upwards [hU] with x hx using n1 x hx
  have k2 : ∀ᶠ x in ((U.map (fun x => x - S x) : Ultrafilter M) : Filter M), ‖x‖ ≤ 1 := by
    rw [Ultrafilter.coe_map, eventually_map]; filter_upwards [hU] with x hx using n2 x hx
  obtain ⟨y, -, hy⟩ := hF.cpt _ 1 k1
  obtain ⟨z, -, hz⟩ := hF.cpt _ 1 k2
  have y1 : S y = y := c1 _ y hy k1 (by
    rw [Ultrafilter.coe_map, eventually_map]; exact Eventually.of_forall hS)
  have z1 : S z = 0 := c2 _ z hz k2 (by
    rw [Ultrafilter.coe_map, eventually_map]
    exact Eventually.of_forall fun x => by rw [map_sub, hS, sub_self])
  have e : a = y + z := by
    rw [← sub_eq_zero]
    apply hF.sep
    intro g hg
    have t1 := hy g hg
    have t2 := hz g hg
    rw [Ultrafilter.coe_map, tendsto_map'_iff] at t1 t2
    have t3 := t1.add t2
    have : (fun x => (g ∘ S) x + (g ∘ fun x => x - S x) x) = g := by funext x; simp
    rw [this] at t3
    rw [map_sub, map_add, tendsto_nhds_unique (ha g hg) t3, sub_self]
  have e2 : S a = y := by rw [e, map_add, y1, z1, add_zero]
  have t1 := hy f hf
  rw [Ultrafilter.coe_map, tendsto_map'_iff] at t1
  have : (f.comp S) a = f y := by rw [ContinuousLinearMap.comp_apply, e2]
  rw [this]; exact t1

lemma proj_norm {p : M} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have h : ‖p‖ * ‖p‖ = ‖p‖ := by
    rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

lemma PD.lm_proj (hF : PD F) {p : M} (hp : IsStarProjection p) {f : M →L[ℂ] ℂ} (hf : f ∈ F) :
    lm p f ∈ F := by
  have pp := hp.isIdempotentElem.eq
  have hq := hp.one_sub
  refine hF.idem (ContinuousLinearMap.mul ℂ M p) ?_ ?_ ?_ ?_ ?_ f hf
  · intro x hx
    exact (norm_mul_le _ _).trans (mul_le_one₀ (proj_norm hp) (norm_nonneg _) hx)
  · intro x hx
    have : x - ContinuousLinearMap.mul ℂ M p x = (1 - p) * x := by simp [sub_mul]
    rw [this]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (proj_norm hq) (norm_nonneg _) hx)
  · intro x; simp [← mul_assoc, pp]
  · intro U a ha h1 h2
    have := hF.ann' (c := 1 - p) ha h1 (by
      filter_upwards [h2] with x hx
      rw [sub_mul, one_mul, sub_eq_zero]; exact hx.symm)
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  · intro U a ha h1 h2
    exact hF.ann' (c := p) ha h1 h2

lemma PD.rm_proj (hF : PD F) {p : M} (hp : IsStarProjection p) {f : M →L[ℂ] ℂ} (hf : f ∈ F) :
    rm p f ∈ F := by
  have pp := hp.isIdempotentElem.eq
  have hq := hp.one_sub
  refine hF.idem ((ContinuousLinearMap.mul ℂ M).flip p) ?_ ?_ ?_ ?_ ?_ f hf
  · intro x hx
    exact (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) (proj_norm hp))
  · intro x hx
    have : x - (ContinuousLinearMap.mul ℂ M).flip p x = x * (1 - p) := by simp [mul_sub]
    rw [this]
    exact (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) (proj_norm hq))
  · intro x; simp [mul_assoc, pp]
  · intro U a ha h1 h2
    have := hF.ann (c := 1 - p) ha h1 (by
      filter_upwards [h2] with x hx
      rw [mul_sub, mul_one, sub_eq_zero]; exact hx.symm)
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  · intro U a ha h1 h2
    exact hF.ann (c := p) ha h1 h2

/-- spectral projections -/
lemma PD.spec (hF : PD F) {h : M} (hh : IsSelfAdjoint h) (a : ℝ) :
    ∃ p : M, IsStarProjection p ∧
      (∀ g : ℝ → ℝ, Continuous g → (∀ t, a < t → g t = 0) → p * cfc g h = 0) ∧
      (∀ g : ℝ → ℝ, Continuous g → (∀ t, t ≤ a → g t = 0) → (1 - p) * cfc g h = 0) ∧
      (∀ z, 0 ≤ a → h * z = 0 → p * z = 0) ∧
      (∀ z, a < 0 → h * z = 0 → (1 - p) * z = 0) ∧
      (∀ c, (∀ g : ℝ → ℝ, Continuous g → (∀ t, t ≤ a → g t = 0) → c * cfc g h = 0) → c * p = 0) := by
  have hfa : ∀ n : ℕ, ∀ t, rampf a n t ≠ 0 → a < t := by
    intro n t h0
    by_contra hta
    push Not at hta
    apply h0
    apply rampf_zero
    have : (n : ℝ) * (t - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  obtain ⟨p, hp, h1, h2, -⟩ := hF.limProj (atTop : Filter ℕ) (fun n => cfc (rampf a n) h)
    (fun n => (cfc_predicate (R := ℝ) (rampf a n) h).star_eq)
    (fun n => cfc_norm_le_one hh fun t => by
      rw [abs_of_nonneg (rampf_nonneg _ _ _)]; exact rampf_le _ _ _)
    (fun n => by
      rw [one_sub_cfc hh (rampf_cont a n)]
      apply cfc_norm_le_one hh
      intro t
      rw [abs_of_nonneg (by linarith [rampf_le a n t])]; linarith [rampf_nonneg a n t])
    (fun m => by
      filter_upwards [eventually_ge_atTop (2 * m)] with n hn
      rw [one_sub_cfc hh (rampf_cont a n)]
      apply cfc_prod_zero hh (by have := rampf_cont a n; fun_prop) (rampf_cont a m)
      intro t
      by_cases h0 : rampf a m t = 0
      · rw [h0, mul_zero]
      · have k1 := hfa m t h0
        have k2 : 1 < (m : ℝ) * (t - a) := by
          by_contra h'
          exact h0 (rampf_zero (not_lt.1 h'))
        have k3 : (2 * m : ℝ) ≤ n := by exact_mod_cast hn
        rw [rampf_one (by nlinarith), sub_self, zero_mul])
  refine ⟨p, hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg hz
    apply h1
    refine Eventually.of_forall fun n => cfc_prod_zero hh (rampf_cont a n) hg ?_
    intro t
    by_cases h0 : rampf a n t = 0
    · rw [h0, zero_mul]
    · rw [hz t (hfa n t h0), mul_zero]
  · intro g hg hz
    have key : ∀ ε > 0, ‖(1 - p) * cfc g h‖ ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hg a ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
      have e0 : (1 - p) * cfc (rampf a m) h = 0 := by
        apply h2
        filter_upwards [eventually_ge_atTop (2 * m)] with n hn
        rw [one_sub_cfc hh (rampf_cont a n)]
        apply cfc_prod_zero hh (by have := rampf_cont a n; fun_prop) (rampf_cont a m)
        intro t
        by_cases h0 : rampf a m t = 0
        · rw [h0, mul_zero]
        · have k1 := hfa m t h0
          have k2 : 1 < (m : ℝ) * (t - a) := by
            by_contra h'
            exact h0 (rampf_zero (not_lt.1 h'))
          have k3 : (2 * m : ℝ) ≤ n := by exact_mod_cast hn
          rw [rampf_one (by nlinarith), sub_self, zero_mul]
      have e1 : (1 - p) * cfc g h = (1 - p) * cfc (fun t => (1 - rampf a m t) * g t) h := by
        have cm := rampf_cont a m
        rw [cfc_mul (fun t => 1 - rampf a m t) g h (by fun_prop) hg.continuousOn,
          ← one_sub_cfc hh cm]
        have : (1 - p) * ((1 - cfc (rampf a m) h) * cfc g h) =
          (1 - p) * cfc g h - ((1 - p) * cfc (rampf a m) h) * cfc g h := by noncomm_ring
        rw [this, e0, zero_mul, sub_zero]
      rw [e1]
      refine (norm_mul_le _ _).trans ?_
      have e2 : ‖cfc (fun t => (1 - rampf a m t) * g t) h‖ ≤ ε := by
        apply norm_cfc_le hε.le
        intro t _
        rw [Real.norm_eq_abs, abs_mul]
        rcases le_or_gt t a with hta | hta
        · rw [hz t hta]; simp [hε.le]
        · by_cases h3 : 2 ≤ (m : ℝ) * (t - a)
          · rw [rampf_one h3]; simp [hε.le]
          · have k4 : dist t a < δ := by
              rw [Real.dist_eq, abs_of_pos (by linarith)]
              push Not at h3
              have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm
              rw [div_lt_iff₀ hδ] at hm
              by_contra h'
              push Not at h'
              nlinarith
            have k5 := hd t k4
            rw [hz a le_rfl, Real.dist_eq, sub_zero] at k5
            have k6 : |1 - rampf a m t| ≤ 1 := by
              rw [abs_of_nonneg (by linarith [rampf_le a m t])]; linarith [rampf_nonneg a m t]
            nlinarith [abs_nonneg (g t), abs_nonneg (1 - rampf a m t)]
      nlinarith [proj_norm hp.one_sub, norm_nonneg (1 - p),
        norm_nonneg (cfc (fun t => (1 - rampf a m t) * g t) h)]
    exact norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => by simpa using key ε hε)
  · intro z ha hz
    apply h1
    refine Eventually.of_forall fun n => ?_
    -- rampf = k * t with k continuous
    have e : rampf a n = fun t => (rampf a n t / max t (a + 1 / (n + 1))) * t := by
      funext t
      by_cases h0 : rampf a n t = 0
      · simp [h0]
      · have k1 := hfa n t h0
        have k2 : 1 < (n : ℝ) * (t - a) := by
          by_contra h'
          exact h0 (rampf_zero (not_lt.1 h'))
        have k3 : a + 1 / ((n : ℝ) + 1) ≤ t := by
          have : 1 / ((n : ℝ) + 1) ≤ t - a := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
        rw [max_eq_left k3, div_mul_cancel₀ _ (by linarith : t ≠ 0)]
    have hc : Continuous (fun t => rampf a n t / max t (a + 1 / ((n : ℝ) + 1))) := by
      apply (rampf_cont a n).div (by fun_prop)
      intro t
      have : 0 < a + 1 / ((n : ℝ) + 1) := by positivity
      exact (lt_of_lt_of_le this (le_max_right _ _)).ne'
    rw [e, cfc_mul _ (fun t => t) h hc.continuousOn (by fun_prop), cfc_id' ℝ h, mul_assoc, hz,
      mul_zero]
  · intro z ha hz
    apply h2
    obtain ⟨m, hm⟩ := exists_nat_gt (4 / (-a))
    filter_upwards [eventually_ge_atTop m] with n hn
    have hn' : 4 < (n : ℝ) * (-a) := by
      rw [div_lt_iff₀ (by linarith)] at hm
      have : (m : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [one_sub_cfc hh (rampf_cont a n)]
    have e : (fun t => 1 - rampf a n t) = fun t => ((1 - rampf a n t) / min t (a / 2)) * t := by
      funext t
      by_cases h3 : 2 ≤ (n : ℝ) * (t - a)
      · rw [rampf_one h3]; simp
      · have k3 : t ≤ a / 2 := by
          by_contra h'
          push Not at h'
          have : (0 : ℝ) ≤ n := by positivity
          apply h3
          nlinarith
        rw [min_eq_left k3, div_mul_cancel₀ _ (by linarith : t ≠ 0)]
    have hc : Continuous (fun t => (1 - rampf a n t) / min t (a / 2)) := by
      have := rampf_cont a n
      apply Continuous.div (by fun_prop) (by fun_prop)
      intro t
      exact (lt_of_le_of_lt (min_le_right _ _) (by linarith)).ne
    rw [e, cfc_mul _ (fun t => t) h hc.continuousOn (by fun_prop), cfc_id' ℝ h, mul_assoc, hz,
      mul_zero]

  · intro c hc
    have : p * star c = 0 := by
      apply h1
      refine Eventually.of_forall fun n => ?_
      have := congrArg star (hc (rampf a n) (rampf_cont a n) (fun t ht => by
        by_contra h0
        exact absurd (hfa n t h0) (not_lt.2 ht)))
      rwa [star_mul, star_zero, (cfc_predicate (R := ℝ) (rampf a n) h).star_eq] at this
    have h3 := congrArg star this
    rwa [star_mul, star_star, star_zero, hp.isSelfAdjoint.star_eq] at h3

end B
end X413
end PartB

section PartC
open Filter Topology
namespace X413
universe u
section C
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

lemma pcx {p x : M} (hp : p * p = p) (hc : p * x = x * p) : p * x * p = p * x := by
  rw [mul_assoc, ← hc, ← mul_assoc, hp]

lemma comm_shift {p x : M} (hc : p * x = x * p) (r : ℝ) :
    p * (x - r • (1 : M)) = (x - r • (1 : M)) * p := by
  rw [mul_sub, sub_mul, hc]; simp

/-- spectral family -/
lemma PD.family (hF : PD F) {h : M} (hh : IsSelfAdjoint h) :
    ∃ E : ℝ → M, (∀ a, IsStarProjection (E a)) ∧ (∀ a b, a ≤ b → E a * E b = E b) ∧
      (∀ a, 0 ≤ E a * (h - a • (1 : M))) ∧ (∀ a, (1 - E a) * (h - a • (1 : M)) ≤ 0) ∧
      (∀ a, a < -‖h‖ → E a = 1) ∧ (∀ a, ‖h‖ < a → E a = 0) ∧
      (∀ z a, h * z = 0 → 0 ≤ a → E a * z = 0) ∧ (∀ z a, h * z = 0 → a < 0 → E a * z = z) ∧
      (∀ a, E a * h = h * E a) := by
  choose E hE h1 h2 h3 h4 h5 using fun a => hF.spec hh a
  have cd : ∀ a : ℝ, h - a • (1 : M) = cfc (fun t => max (t - a) 0) h + cfc (fun t => min (t - a) 0) h := by
    intro a
    rw [← cfc_add h _ _ (by fun_prop) (by fun_prop), ← cfc_shift hh a]
    congr 1; funext t; simp [max_add_min]
  have p1 : ∀ a, E a * (h - a • (1 : M)) = cfc (fun t => max (t - a) 0) h := by
    intro a
    have k1 := h1 a (fun t => min (t - a) 0) (by fun_prop) (fun t ht => min_eq_right (by linarith))
    have k2 := h2 a (fun t => max (t - a) 0) (by fun_prop) (fun t ht => max_eq_right (by linarith))
    rw [sub_mul, one_mul, sub_eq_zero] at k2
    rw [cd, mul_add, k1, ← k2, add_zero]
  have p2 : ∀ a, (1 - E a) * (h - a • (1 : M)) = cfc (fun t => min (t - a) 0) h := by
    intro a
    rw [sub_mul, one_mul, p1, cd]; abel
  have sp : ∀ t ∈ spectrum ℝ h, |t| ≤ ‖h‖ := by
    intro t ht
    have : Nontrivial M := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      simp [spectrum.of_subsingleton] at ht
    simpa using spectrum.norm_le_norm_of_mem ht
  refine ⟨E, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have := h5 b (1 - E a) (fun g hg hz => h2 a g hg (fun t ht => hz t (ht.trans hab)))
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  · intro a; rw [p1]; exact cfc_nonneg fun t _ => le_max_right _ _
  · intro a; rw [p2]; exact cfc_nonpos _ _ fun t _ => min_le_right _ _
  · intro a ha
    have hd : 0 < -‖h‖ - a := by linarith
    have k := h2 a (fun t => min 1 (max (t - a) 0 / (-‖h‖ - a))) (by fun_prop) (fun t ht => by
      rw [max_eq_right (by linarith)]; simp)
    have : cfc (fun t => min 1 (max (t - a) 0 / (-‖h‖ - a))) h = 1 := by
      rw [← cfc_const_one ℝ h]
      apply cfc_congr
      intro t ht
      have := neg_le_of_abs_le (sp t ht)
      simp only
      apply min_eq_left
      rw [le_div_iff₀ hd, max_eq_left (by linarith)]; linarith
    rw [this, mul_one, sub_eq_zero] at k
    exact k.symm
  · intro a ha
    have hd : 0 < a - ‖h‖ := by linarith
    have k := h1 a (fun t => min 1 (max (a - t) 0 / (a - ‖h‖))) (by fun_prop) (fun t ht => by
      rw [max_eq_right (by linarith)]; simp)
    have : cfc (fun t => min 1 (max (a - t) 0 / (a - ‖h‖))) h = 1 := by
      rw [← cfc_const_one ℝ h]
      apply cfc_congr
      intro t ht
      have := le_of_abs_le (sp t ht)
      simp only
      apply min_eq_left
      rw [le_div_iff₀ hd, max_eq_left (by linarith)]; linarith
    rwa [this, mul_one] at k
  · intro z a hz ha; exact h3 a z ha hz
  · intro z a hz ha
    have := h4 a z ha hz
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  · intro a
    have k1 := p1 a
    have k2 := congrArg star k1
    rw [star_mul, (cfc_predicate (R := ℝ) _ h).star_eq, ← k1, (hE a).isSelfAdjoint.star_eq, star_sub,
      hh.star_eq, star_smul, star_one, star_trivial, sub_mul, mul_sub, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one] at k2
    exact (sub_left_injective k2).symm

lemma PD.partition (hF : PD F) {h : M} (hh : IsSelfAdjoint h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (p : ℕ → M) (s : ℕ → ℝ) (i0 : ℕ), (∀ i, IsStarProjection (p i)) ∧
      (∀ i j, i ≠ j → p i * p j = 0) ∧ ∑ i ∈ Finset.range N, p i = 1 ∧
      ‖h - ∑ i ∈ Finset.range N, s i • p i‖ ≤ δ ∧
      (∀ z, h * z = 0 → ∀ i, i ≠ i0 → p i * z = 0) := by
  obtain ⟨E, hE, hm, hpos, hneg, h1, h0, hz0, hz1, hcomm⟩ := hF.family hh
  set R := ‖h‖ + 1 with hR
  have R0 : 0 < R := by positivity
  let s : ℕ → ℝ := fun i => -R + i * δ
  have smono : ∀ i j, i ≤ j → s i ≤ s j := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only [s]; nlinarith
  have ssucc : ∀ i, s (i + 1) = s i + δ := by intro i; simp only [s]; push_cast; ring
  have hm' : ∀ a b, a ≤ b → E b * E a = E b := by
    intro a b hab
    have := congrArg star (hm a b hab)
    rwa [star_mul, (hE a).isSelfAdjoint.star_eq, (hE b).isSelfAdjoint.star_eq] at this
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / δ)
  rw [div_lt_iff₀ hδ] at hN
  let p : ℕ → M := fun i => E (s i) - E (s (i + 1))
  have E1 : ∀ i, E (s i) * E (s i) = E (s i) := fun i => (hE _).isIdempotentElem.eq
  have hp : ∀ i, IsStarProjection (p i) := by
    intro i
    refine ⟨?_, ?_⟩
    · show (E (s i) - E (s (i + 1))) * (E (s i) - E (s (i + 1))) = E (s i) - E (s (i + 1))
      have h2 := hm _ _ (smono i (i + 1) (Nat.le_succ i))
      have h3 := hm' _ _ (smono i (i + 1) (Nat.le_succ i))
      rw [sub_mul, mul_sub, mul_sub, h2, h3, E1, E1]; abel
    · exact (hE _).isSelfAdjoint.sub (hE _).isSelfAdjoint
  have orth : ∀ i j, i < j → p i * p j = 0 := by
    intro i j hij
    show (E (s i) - E (s (i + 1))) * (E (s j) - E (s (j + 1))) = 0
    rw [sub_mul, mul_sub, mul_sub, hm _ _ (smono i j hij.le), hm _ _ (smono i (j + 1) (by omega)),
      hm _ _ (smono (i + 1) j hij), hm _ _ (smono (i + 1) (j + 1) (by omega))]; abel
  have orth' : ∀ i j, i ≠ j → p i * p j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact orth i j h
    · have := congrArg star (orth j i h)
      rwa [star_mul, (hp i).isSelfAdjoint.star_eq, (hp j).isSelfAdjoint.star_eq, star_zero] at this
  have sum1 : ∑ i ∈ Finset.range N, p i = 1 := by
    rw [Finset.sum_range_sub' (fun i => E (s i)) N, h1, h0, sub_zero]
    · simp only [s]; linarith
    · simp only [s, Nat.cast_zero, zero_mul]; linarith
  have comm : ∀ i, p i * h = h * p i := by
    intro i; show (E _ - E _) * h = h * (E _ - E _); rw [sub_mul, mul_sub, hcomm, hcomm]
  have lo : ∀ i, 0 ≤ p i * (h - s i • (1 : M)) := by
    intro i
    have e1 : p i * (h - s i • (1 : M)) = p i * (E (s i) * (h - s i • (1 : M))) * star (p i) := by
      have e2 : p i * E (s i) = p i := by
        show (E _ - E _) * E _ = E _ - E _
        rw [sub_mul, E1, hm' _ _ (smono i (i + 1) (Nat.le_succ i))]
      rw [← mul_assoc, e2, (hp i).isSelfAdjoint.star_eq]
      exact (pcx (hp i).isIdempotentElem.eq (comm_shift (comm i) _)).symm
    rw [e1]; exact star_right_conjugate_nonneg (hpos _) _
  have hi : ∀ i, p i * (h - s i • (1 : M)) ≤ δ • p i := by
    intro i
    have e1 : p i * (h - s (i + 1) • (1 : M)) =
        p i * ((1 - E (s (i + 1))) * (h - s (i + 1) • (1 : M))) * star (p i) := by
      have e2 : p i * (1 - E (s (i + 1))) = p i := by
        show (E _ - E _) * (1 - E _) = E _ - E _
        rw [mul_sub, mul_one, sub_mul, E1, hm _ _ (smono i (i + 1) (Nat.le_succ i))]; abel
      rw [← mul_assoc, e2, (hp i).isSelfAdjoint.star_eq]
      exact (pcx (hp i).isIdempotentElem.eq (comm_shift (comm i) _)).symm
    have e3 : p i * (h - s (i + 1) • (1 : M)) ≤ 0 := by
      rw [e1, ← neg_nonneg, ← neg_mul, ← mul_neg]
      exact star_right_conjugate_nonneg (neg_nonneg.2 (hneg _)) _
    have e4 : p i * (h - s i • (1 : M)) = p i * (h - s (i + 1) • (1 : M)) + δ • p i := by
      have gen : ∀ (q : M) (x : ℝ), q * (h - x • (1 : M)) = q * (h - (x + δ) • (1 : M)) + δ • q := by
        intro q x
        rw [add_smul]; simp only [mul_sub, mul_add, mul_smul_comm, mul_one]; abel
      rw [ssucc]; exact gen _ _
    rw [e4]; exact add_le_of_nonpos_left e3
  have split : h - ∑ i ∈ Finset.range N, s i • p i =
      ∑ i ∈ Finset.range N, p i * (h - s i • (1 : M)) := by
    conv_lhs => rw [← one_mul h, ← sum1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, mul_smul_comm, mul_one]
  have nn : ‖h - ∑ i ∈ Finset.range N, s i • p i‖ ≤ δ := by
    have ea : (algebraMap ℝ M) δ = ∑ i ∈ Finset.range N, δ • p i := by
      rw [Algebra.algebraMap_eq_smul_one, ← sum1, Finset.smul_sum]
    rw [split, CStarAlgebra.norm_le_iff_le_algebraMap _ hδ.le (Finset.sum_nonneg fun i _ => lo i), ea]
    exact Finset.sum_le_sum fun i _ => hi i
  have ez : ∀ z, h * z = 0 → ∀ i, E (s i) * z = if s i < 0 then z else 0 := by
    intro z hz i
    split_ifs with hc
    · exact hz1 z _ hz hc
    · exact hz0 z _ hz (not_lt.1 hc)
  by_cases hex : ∃ i, s i < 0 ∧ ¬ s (i + 1) < 0
  · obtain ⟨i0, hi0, hi0'⟩ := hex
    refine ⟨N, p, s, i0, hp, orth', sum1, nn, ?_⟩
    intro z hz i hne
    show (E _ - E _) * z = 0
    rw [sub_mul, ez z hz, ez z hz]
    rcases lt_or_gt_of_ne hne with h | h
    · have := smono (i + 1) i0 h
      have := smono i i0 h.le
      rw [if_pos (by linarith), if_pos (by linarith), sub_self]
    · have := smono (i0 + 1) i h
      have := smono (i0 + 1) (i + 1) (by omega)
      rw [if_neg (by linarith), if_neg (by linarith), sub_self]
  · push Not at hex
    refine ⟨N, p, s, 0, hp, orth', sum1, nn, ?_⟩
    intro z hz i _
    show (E _ - E _) * z = 0
    have hall : ∀ i, s i < 0 := by
      intro i
      induction i with
      | zero => simp only [s, Nat.cast_zero, zero_mul]; linarith
      | succ i ih => exact hex i ih
    rw [sub_mul, ez z hz, ez z hz, if_pos (hall _), if_pos (hall _), sub_self]

lemma PD.lm_sa (hF : PD F) {h : M} (hh : IsSelfAdjoint h) {f : M →L[ℂ] ℂ} (hf : f ∈ F) :
    lm h f ∈ F := by
  have hc : lm h f ∈ closure (F : Set (M →L[ℂ] ℂ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, p, s, -, hp, -, -, hn, -⟩ := hF.partition hh (δ := ε / (2 * (‖f‖ + 1))) (by positivity)
    refine ⟨lm (∑ i ∈ Finset.range N, s i • p i) f, ?_, ?_⟩
    · have : lm (∑ i ∈ Finset.range N, s i • p i) f = ∑ i ∈ Finset.range N, (s i : ℂ) • lm (p i) f := by
        ext x
        simp [Finset.sum_mul, ContinuousLinearMap.sum_apply, smul_mul_assoc]
      rw [this]
      exact F.sum_mem fun i _ => F.smul_mem _ (hF.lm_proj (hp i) hf)
    · rw [dist_eq_norm]
      have : lm h f - lm (∑ i ∈ Finset.range N, s i • p i) f
          = lm (h - ∑ i ∈ Finset.range N, s i • p i) f := by ext x; simp [sub_mul]
      rw [this]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := ε / 2) (by positivity) ?_) (by linarith)
      intro x
      rw [lm_apply]
      refine (f.le_opNorm _).trans ?_
      have h1 := (norm_mul_le (h - ∑ i ∈ Finset.range N, s i • p i) x).trans
        (mul_le_mul_of_nonneg_right hn (norm_nonneg x))
      have h2 : ‖f‖ * (ε / (2 * (‖f‖ + 1)) * ‖x‖) = (‖f‖ / (‖f‖ + 1)) * (ε / 2 * ‖x‖) := by
        field_simp
      have h3 : ‖f‖ / (‖f‖ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc _ ≤ ‖f‖ * (ε / (2 * (‖f‖ + 1)) * ‖x‖) := by gcongr
        _ = _ := h2
        _ ≤ 1 * (ε / 2 * ‖x‖) := by gcongr
        _ = _ := one_mul _
  rwa [hF.closed.closure_eq] at hc

lemma PD.rm_sa (hF : PD F) {h : M} (hh : IsSelfAdjoint h) {f : M →L[ℂ] ℂ} (hf : f ∈ F) :
    rm h f ∈ F := by
  have hc : rm h f ∈ closure (F : Set (M →L[ℂ] ℂ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, p, s, -, hp, -, -, hn, -⟩ := hF.partition hh (δ := ε / (2 * (‖f‖ + 1))) (by positivity)
    refine ⟨rm (∑ i ∈ Finset.range N, s i • p i) f, ?_, ?_⟩
    · have : rm (∑ i ∈ Finset.range N, s i • p i) f = ∑ i ∈ Finset.range N, (s i : ℂ) • rm (p i) f := by
        ext x
        simp [Finset.mul_sum, ContinuousLinearMap.sum_apply, mul_smul_comm]
      rw [this]
      exact F.sum_mem fun i _ => F.smul_mem _ (hF.rm_proj (hp i) hf)
    · rw [dist_eq_norm]
      have : rm h f - rm (∑ i ∈ Finset.range N, s i • p i) f
          = rm (h - ∑ i ∈ Finset.range N, s i • p i) f := by ext x; simp [mul_sub]
      rw [this]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := ε / 2) (by positivity) ?_) (by linarith)
      intro x
      rw [rm_apply]
      refine (f.le_opNorm _).trans ?_
      have h1 := (norm_mul_le x (h - ∑ i ∈ Finset.range N, s i • p i)).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg x))
      have h2 : ‖f‖ * (‖x‖ * (ε / (2 * (‖f‖ + 1)))) = (‖f‖ / (‖f‖ + 1)) * (ε / 2 * ‖x‖) := by
        field_simp
      have h3 : ‖f‖ / (‖f‖ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc _ ≤ ‖f‖ * (‖x‖ * (ε / (2 * (‖f‖ + 1)))) := by gcongr
        _ = _ := h2
        _ ≤ 1 * (ε / 2 * ‖x‖) := by gcongr
        _ = _ := one_mul _
  rwa [hF.closed.closure_eq] at hc

lemma PD.lm_mem (hF : PD F) (b : M) {f : M →L[ℂ] ℂ} (hf : f ∈ F) : lm b f ∈ F := by
  have e : lm b f = lm (realPart b : M) f + Complex.I • lm (imaginaryPart b : M) f := by
    ext x
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart b]
    simp [add_mul]
  rw [e]
  exact F.add_mem (hF.lm_sa (realPart b).2 hf) (F.smul_mem _ (hF.lm_sa (imaginaryPart b).2 hf))

lemma PD.rm_mem (hF : PD F) (b : M) {f : M →L[ℂ] ℂ} (hf : f ∈ F) : rm b f ∈ F := by
  have e : rm b f = rm (realPart b : M) f + Complex.I • rm (imaginaryPart b : M) f := by
    ext x
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart b]
    simp [mul_add]
  rw [e]
  exact F.add_mem (hF.rm_sa (realPart b).2 hf) (F.smul_mem _ (hF.rm_sa (imaginaryPart b).2 hf))
end C
end X413
end PartC

section PartD
open Filter Topology
open scoped InnerProductSpace
namespace X413
universe u
section D
variable {M : Type*} [CStarAlgebra M]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (π : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)

lemma pi_star_inner (a : M) (x y : H) : ⟪π a x, y⟫_ℂ = ⟪x, π (star a) y⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- commutant, self-adjoint part -/
noncomputable def CSA : Submodule ℝ (H →L[ℂ] H) where
  carrier := {T | star T = T ∧ ∀ a, T * π a = π a * T}
  add_mem' := by
    rintro S T ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [star_add, h1, h3], fun a => by rw [add_mul, mul_add, h2, h4]⟩
  zero_mem' := ⟨star_zero _, fun a => by simp⟩
  smul_mem' := by
    rintro r T ⟨h1, h2⟩
    exact ⟨by rw [star_smul, h1, star_trivial], fun a => by
      rw [smul_mul_assoc, mul_smul_comm, h2]⟩

noncomputable def evM : M →ₗ[ℝ] H where
  toFun a := π a ξ
  map_add' a b := by simp
  map_smul' r a := by
    have : r • a = (r : ℂ) • a := by simp
    rw [this, map_smul]; simp

noncomputable def evC : (H →L[ℂ] H) →ₗ[ℝ] H where
  toFun T := T ξ
  map_add' a b := by simp
  map_smul' r a := by simp

noncomputable def KR : Submodule ℝ H := ((selfAdjoint.submodule ℝ M).map (evM π ξ)).topologicalClosure
noncomputable def KC : Submodule ℝ H := ((CSA π).map (evC ξ)).topologicalClosure

instance : CompleteSpace (KR π ξ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
instance : CompleteSpace (KC π ξ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable {π ξ}

lemma KR_mem {h : M} (hh : IsSelfAdjoint h) : π h ξ ∈ KR π ξ :=
  Submodule.le_topologicalClosure _ ⟨h, hh, rfl⟩

lemma KC_mem {T : H →L[ℂ] H} (hT : T ∈ CSA π) : T ξ ∈ KC π ξ :=
  Submodule.le_topologicalClosure _ ⟨T, hT, rfl⟩

lemma KR_approx {k : H} (hk : k ∈ KR π ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : M, IsSelfAdjoint h ∧ ‖π h ξ - k‖ < ε := by
  have : k ∈ closure (((selfAdjoint.submodule ℝ M).map (evM π ξ) : Submodule ℝ H) : Set H) := hk
  rw [Metric.mem_closure_iff] at this
  obtain ⟨_, ⟨h, hh, rfl⟩, hd⟩ := this ε hε
  refine ⟨h, hh, ?_⟩
  rw [dist_comm, dist_eq_norm] at hd; exact hd

lemma KC_approx {k : H} (hk : k ∈ KC π ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ∈ CSA π, ‖T ξ - k‖ < ε := by
  have : k ∈ closure (((CSA π).map (evC ξ) : Submodule ℝ H) : Set H) := hk
  rw [Metric.mem_closure_iff] at this
  obtain ⟨_, ⟨h, hh, rfl⟩, hd⟩ := this ε hε
  refine ⟨h, hh, ?_⟩
  rw [dist_comm, dist_eq_norm] at hd; exact hd

/-- `M_sa ξ + i C_sa ξ` is dense -/
lemma dens (hcyc : Dense (Set.range fun a => π a ξ)) {z : H}
    (h1 : ∀ h : M, IsSelfAdjoint h → (⟪z, π h ξ⟫_ℂ).im = 0)
    (h2 : ∀ T ∈ CSA π, (⟪z, T ξ⟫_ℂ).re = 0) : z = 0 := by
  let J := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let D : M → (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := fun a =>
    (J.symm : (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L ((π a).prodMap (π a)) ∘L
      (J : WithLp 2 (H × H) →L[ℂ] (H × H))
  have hD : ∀ a x y, D a (J.symm (x, y)) = J.symm (π a x, π a y) := by
    intro a x y; simp [D]
  have hin : ∀ x y x' y' : H, ⟪J.symm (x, y), J.symm (x', y')⟫_ℂ = ⟪x, x'⟫_ℂ + ⟪y, y'⟫_ℂ := by
    intro x y x' y'; simp [J, WithLp.prod_inner_apply]
  have hsurj : ∀ w, ∃ x y, w = J.symm (x, y) := fun w =>
    ⟨(J w).1, (J w).2, by simp⟩
  have hadj : ∀ a v w, ⟪D a v, w⟫_ℂ = ⟪v, D (star a) w⟫_ℂ := by
    intro a v w
    obtain ⟨x, y, rfl⟩ := hsurj v
    obtain ⟨x', y', rfl⟩ := hsurj w
    rw [hD, hD, hin, hin, pi_star_inner, pi_star_inner]
  let g : M →ₗ[ℂ] WithLp 2 (H × H) :=
    { toFun := fun a => J.symm (π a ξ, π a z)
      map_add' := fun a b => by rw [← map_add]; simp
      map_smul' := fun a b => by rw [RingHom.id_apply, ← map_smul]; simp }
  let S := (LinearMap.range g).topologicalClosure
  haveI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hgS : ∀ a, g a ∈ S := fun a => Submodule.le_topologicalClosure _ ⟨a, rfl⟩
  let e := S.starProjection
  have hSD : ∀ a, ∀ s ∈ S, D a s ∈ S := by
    intro a s hs
    have : S ≤ S.comap (D a : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) := by
      apply Submodule.topologicalClosure_minimal
      · rintro _ ⟨b, rfl⟩
        have : D a (g b) = g (a * b) := by
          show D a (J.symm (π b ξ, π b z)) = J.symm (π (a * b) ξ, π (a * b) z)
          rw [hD, map_mul]; rfl
        show D a (g b) ∈ S
        rw [this]; exact hgS _
      · exact (Submodule.isClosed_topologicalClosure _).preimage (D a).continuous
    exact this hs
  have eself : ∀ v w, ⟪e v, w⟫_ℂ = ⟪v, e w⟫_ℂ := fun v w =>
    Submodule.inner_starProjection_left_eq_right S v w
  have eD : ∀ a v, e (D a v) = D a (e v) := by
    intro a v
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hSD a _ (Submodule.starProjection_apply_mem _ _)
    · intro w hw
      rw [← map_sub, hadj]
      exact Submodule.starProjection_inner_eq_zero _ _ (hSD _ _ hw)
  have esq : ∀ v, e (e v) = e v := fun v =>
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
  have e1 : e (J.symm (ξ, z)) = J.symm (ξ, z) := by
    apply Submodule.starProjection_eq_self_iff.2
    have := hgS 1
    simpa [g] using this
  -- symmetry
  have sy : ∀ a, ⟪π a ξ, z⟫_ℂ = ⟪π a z, ξ⟫_ℂ := by
    have sa : ∀ h : M, IsSelfAdjoint h → ⟪π h ξ, z⟫_ℂ = ⟪π h z, ξ⟫_ℂ := by
      intro h hh
      rw [pi_star_inner π h z, hh.star_eq, ← inner_conj_symm]
      exact Complex.conj_eq_iff_im.2 (h1 h hh)
    intro a
    have := realPart_add_I_smul_imaginaryPart a
    rw [← this]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      inner_add_left, inner_smul_left]
    rw [sa _ (realPart a).2, sa _ (imaginaryPart a).2]
  have e2 : e (J.symm (z, -ξ)) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff _).2
    rw [Submodule.mem_orthogonal]
    intro u hu
    have : S ≤ (LinearMap.ker (innerSL ℂ (J.symm (z, -ξ)) : WithLp 2 (H × H) →ₗ[ℂ] ℂ)) := by
      apply Submodule.topologicalClosure_minimal
      · rintro _ ⟨b, rfl⟩
        show ⟪J.symm (z, -ξ), J.symm (π b ξ, π b z)⟫_ℂ = 0
        rw [hin, inner_neg_left, ← inner_conj_symm, sy b, inner_conj_symm]; simp
      · exact ContinuousLinearMap.isClosed_ker (innerSL ℂ (J.symm (z, -ξ)))
    have h3 : ⟪J.symm (z, -ξ), u⟫_ℂ = 0 := this hu
    rw [← inner_conj_symm, h3, map_zero]
  let β : H →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H) ∘L (J : WithLp 2 (H × H) →L[ℂ] (H × H)) ∘L e
    ∘L (J.symm : (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L (ContinuousLinearMap.inl ℂ H H)
  have hβ : ∀ x y, ⟪β x, y⟫_ℂ = ⟪e (J.symm (x, 0)), J.symm (0, y)⟫_ℂ := by
    intro x y
    obtain ⟨x', y', h⟩ := hsurj (e (J.symm (x, 0)))
    have : β x = y' := by simp [β, h]
    rw [h, hin, this]; simp
  have hβc : ∀ a, β * π a = π a * β := by
    intro a
    ext x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hβ, pi_star_inner, hβ]
    have h3 : J.symm (π a x, (0 : H)) = D a (J.symm (x, 0)) := by rw [hD, map_zero]
    have h4 : D (star a) (J.symm ((0 : H), y)) = J.symm (0, π (star a) y) := by rw [hD, map_zero]
    rw [h3, eD, hadj, h4]
  have hβs : ∀ a, star β * π a = π a * star β := by
    intro a
    have := congrArg star (hβc (star a))
    rw [star_mul, star_mul, ← map_star, star_star] at this
    exact this.symm
  have hT : β + star β ∈ CSA π := ⟨by rw [star_add, star_star, add_comm], fun a => by
    rw [add_mul, mul_add, hβc, hβs]⟩
  have key := h2 _ hT
  have es : J.symm (z, 0) = J.symm (z, -ξ) + J.symm (0, ξ) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, neg_add_cancel]
  have es2 : J.symm (ξ, z) = J.symm (ξ, 0) + J.symm (0, z) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have k1 : ⟪z, star β ξ⟫_ℂ = ((‖e (J.symm (0, ξ))‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hβ, es,
      map_add, e2, zero_add]
    nth_rw 1 [← esq]
    rw [eself, inner_self_eq_norm_sq_to_K]; simp
  have k2 : ⟪β ξ, z⟫_ℂ = ((‖J.symm (ξ, 0) - e (J.symm (ξ, 0))‖ ^ 2 : ℝ) : ℂ) := by
    have h3 : J.symm (0, z) = J.symm (ξ, z) - J.symm (ξ, 0) := by rw [es2]; abel
    have h5 : (((‖J.symm (ξ, 0) - e (J.symm (ξ, 0))‖ ^ 2 : ℝ) : ℂ)) =
      ⟪J.symm (ξ, 0) - e (J.symm (ξ, 0)), J.symm (ξ, 0) - e (J.symm (ξ, 0))⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hβ, eself, h5]
    have h6 : e (J.symm (0, z)) = J.symm (0, z) + (J.symm (ξ, 0) - e (J.symm (ξ, 0))) := by
      rw [h3, map_sub, e1]; abel
    rw [h6, inner_add_right, hin]
    have h7 : ⟪e (J.symm (ξ, 0)), J.symm (ξ, 0) - e (J.symm (ξ, 0))⟫_ℂ = 0 := by
      rw [eself, map_sub, esq, sub_self, inner_zero_right]
    rw [inner_sub_left, h7]; simp
  have k3 : (⟪z, β ξ⟫_ℂ).re = ‖J.symm (ξ, 0) - e (J.symm (ξ, 0))‖ ^ 2 := by
    rw [← inner_conj_symm, k2, Complex.conj_re, Complex.ofReal_re]
  rw [ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re, k3, k1, Complex.ofReal_re] at key
  have n1 : e (J.symm (0, ξ)) = 0 := by
    have : ‖e (J.symm (0, ξ))‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖e (J.symm (0, ξ))‖, sq_nonneg ‖J.symm (ξ, 0) - e (J.symm (ξ, 0))‖]
    simpa using this
  have n2 : J.symm (ξ, 0) - e (J.symm (ξ, 0)) = 0 := by
    have : ‖J.symm (ξ, 0) - e (J.symm (ξ, 0))‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖e (J.symm (0, ξ))‖, sq_nonneg ‖J.symm (ξ, 0) - e (J.symm (ξ, 0))‖]
    simpa using this
  have n3 : ∀ x : H, e (J.symm (0, x)) = 0 := by
    intro x
    have hc : IsClosed {x : H | e (J.symm (0, x)) = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have : closure (Set.range fun a => π a ξ) ⊆ {x : H | e (J.symm (0, x)) = 0} := by
      apply hc.closure_subset_iff.2
      rintro _ ⟨a, rfl⟩
      show e (J.symm (0, π a ξ)) = 0
      have h3 : J.symm ((0 : H), π a ξ) = D a (J.symm (0, ξ)) := by rw [hD, map_zero]
      rw [h3, eD, n1, map_zero]
    exact this (hcyc x)
  have fin : J.symm (ξ, z) = J.symm (ξ, 0) := by
    rw [← e1, es2, map_add, n3, add_zero]; exact (sub_eq_zero.1 n2).symm
  have := J.symm.injective fin
  exact (Prod.mk.inj this).2

end D
end X413
end PartD

section PartE
open Filter Topology
open scoped InnerProductSpace
namespace X413
universe u
noncomputable instance (priority := 50) realInner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

section E
variable {M : Type*} [CStarAlgebra M]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H}

lemma approx_eig {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {l : ℝ} (hl : l ∈ spectrum ℝ T)
    {ε : ℝ} (hε : 0 < ε) : ∃ u : H, ‖u‖ = 1 ∧ ‖T u - (l : ℂ) • u‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  apply hl
  rw [spectrum.mem_resolventSet_iff]
  have e0 : algebraMap ℝ (H →L[ℂ] H) l - T = -(T - (l : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [Algebra.algebraMap_eq_smul_one]; simp
  rw [e0, IsUnit.neg_iff]
  set S := T - (l : ℂ) • (1 : H →L[ℂ] H) with hS
  have Sa : ∀ u, S u = T u - (l : ℂ) • u := fun u => by simp [hS]
  have bd : ∀ u, ε * ‖u‖ ≤ ‖S u‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
      have := hcon (((‖u‖⁻¹ : ℝ) : ℂ) • u) (by
        rw [norm_smul]; simp [hn])
      rw [← Sa, map_smul, norm_smul] at this
      simp only [Complex.norm_real, norm_inv, norm_norm] at this
      have hp : 0 < ‖u‖ := norm_pos_iff.2 hu
      rw [lt_inv_mul_iff₀ hp] at this
      linarith
  have Ssa : ContinuousLinearMap.adjoint S = S := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hS, star_sub, star_smul, star_one, hT.star_eq]
    simp
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  constructor
  · rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range, Ssa]
    rw [Submodule.eq_bot_iff]
    intro u hu
    have h0 : S u = 0 := hu
    have := bd u
    rw [h0, norm_zero] at this
    have : ‖u‖ ≤ 0 := by nlinarith [norm_nonneg u]
    simpa using this
  · refine ⟨⟨ε⁻¹, by positivity⟩, ?_⟩
    apply AddMonoidHomClass.antilipschitz_of_bound
    intro u
    show ‖u‖ ≤ ε⁻¹ * ‖S u‖
    rw [le_inv_mul_iff₀ hε]; exact bd u

omit [CompleteSpace H] in
lemma cplx_aux (c : ℂ) (x y : H) : (c.re : ℂ) • x + (c.im : ℂ) • (-y) +
    Complex.I • ((c.re : ℂ) • y + (c.im : ℂ) • x) = c • (x + Complex.I • y) := by
  conv_rhs => rw [← Complex.re_add_im c]
  match_scalars
  · ring
  · linear_combination (-(c.im : ℂ)) * Complex.I_mul_I

variable (π ξ)
noncomputable def PP : H →L[ℝ] H := (KR π ξ).starProjection

noncomputable def Rop : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => PP π ξ v + Complex.I • PP π ξ (-Complex.I • v)
      map_add' := fun v w => by simp only [smul_add, map_add]; abel
      map_smul' := fun c v => by
        have h1 : ∀ (r : ℝ) (w : H), PP π ξ ((r : ℂ) • w) = (r : ℂ) • PP π ξ w := by
          intro r w
          have := (PP π ξ).map_smul r w
          simpa using this
        have h2 : c • v = (c.re : ℂ) • v + (c.im : ℂ) • (Complex.I • v) := by
          rw [smul_smul, ← add_smul, Complex.re_add_im]
        have h3 : -Complex.I • (c • v) = (c.re : ℂ) • (-Complex.I • v) + (c.im : ℂ) • v := by
          rw [h2, smul_add, smul_comm, smul_comm _ ((c.im : ℂ)), smul_smul (-Complex.I)]; simp
        have h4 : PP π ξ (Complex.I • v) = - PP π ξ (-Complex.I • v) := by
          rw [neg_smul, map_neg, neg_neg]
        rw [h3, h2, map_add, map_add, h1, h1, h1, h1, h4]
        exact cplx_aux c _ _ }
    2 (fun v => by
      have h1 : ∀ w, ‖PP π ξ w‖ ≤ ‖w‖ := fun w => (KR π ξ).norm_starProjection_apply_le w
      show ‖PP π ξ v + Complex.I • PP π ξ (-Complex.I • v)‖ ≤ 2 * ‖v‖
      refine (norm_add_le _ _).trans ?_
      have h2 := h1 (-Complex.I • v)
      rw [norm_smul] at h2 ⊢
      simp only [norm_neg, Complex.norm_I, one_mul] at h2 ⊢
      linarith [h1 v])

variable {π ξ}
lemma Rop_apply (v : H) : Rop π ξ v = PP π ξ v + Complex.I • PP π ξ (-Complex.I • v) := rfl

lemma PP_mem (v : H) : PP π ξ v ∈ KR π ξ := Submodule.starProjection_apply_mem _ _
lemma PP_orth (v : H) {k : H} (hk : k ∈ KR π ξ) : (⟪v - PP π ξ v, k⟫_ℂ).re = 0 := by
  have := Submodule.starProjection_inner_eq_zero (K := KR π ξ) v k hk
  rwa [real_inner_eq_re_inner ℂ] at this
lemma PP_sym (v w : H) : (⟪PP π ξ v, w⟫_ℂ).re = (⟪v, PP π ξ w⟫_ℂ).re := by
  have := Submodule.inner_starProjection_left_eq_right (KR π ξ) v w
  rwa [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ] at this

lemma re_I (x y : H) : (⟪Complex.I • x, y⟫_ℂ).re = (⟪x, -Complex.I • y⟫_ℂ).re := by
  rw [inner_smul_left, inner_smul_right]; simp

lemma Rop_sa : IsSelfAdjoint (Rop π ξ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hre : ∀ v w, (⟪Rop π ξ v, w⟫_ℂ).re = (⟪v, Rop π ξ w⟫_ℂ).re := by
    intro v w
    rw [Rop_apply, Rop_apply, inner_add_left, inner_add_right, Complex.add_re, Complex.add_re,
      PP_sym, re_I, PP_sym]
    congr 1
    rw [inner_smul_left, inner_smul_right]; simp
  intro v w
  apply Complex.ext
  · exact hre v w
  · have := hre v (Complex.I • w)
    show (⟪Rop π ξ v, w⟫_ℂ).im = (⟪v, Rop π ξ w⟫_ℂ).im
    rw [map_smul, inner_smul_right, inner_smul_right] at this
    simpa using this

lemma im_sa {h : M} (hh : IsSelfAdjoint h) (x : H) : (⟪x, π h x⟫_ℂ).im = 0 := by
  have h1 : ⟪π h x, x⟫_ℂ = ⟪x, π h x⟫_ℂ := by rw [pi_star_inner, hh.star_eq]
  rw [← inner_conj_symm] at h1
  exact Complex.conj_eq_iff_im.1 h1

lemma im_TA {h : M} (hh : IsSelfAdjoint h) {T : H →L[ℂ] H} (hT : T ∈ CSA π) (x : H) :
    (⟪T x, π h x⟫_ℂ).im = 0 := by
  have h2 : ∀ y z, ⟪T y, z⟫_ℂ = ⟪y, T z⟫_ℂ := by
    intro y z
    have := hT.1
    rw [ContinuousLinearMap.star_eq_adjoint] at this
    nth_rw 2 [← this]; rw [ContinuousLinearMap.adjoint_inner_right]
  have h3 : T (π h x) = π h (T x) := congrArg (fun S : H →L[ℂ] H => S x) (hT.2 h)
  have h1 : ⟪π h x, T x⟫_ℂ = ⟪T x, π h x⟫_ℂ := by
    rw [pi_star_inner, hh.star_eq, ← h3, ← h2]
  rw [← inner_conj_symm] at h1
  exact Complex.conj_eq_iff_im.1 h1

lemma KR_KC {k k' : H} (hk : k ∈ KR π ξ) (hk' : k' ∈ KC π ξ) : (⟪k', k⟫_ℂ).im = 0 := by
  have h1 : ∀ T ∈ CSA π, ∀ k ∈ KR π ξ, (⟪T ξ, k⟫_ℂ).im = 0 := by
    intro T hT k hk
    have : (KR π ξ : Set H) ⊆ {k | (⟪T ξ, k⟫_ℂ).im = 0} := by
      apply closure_minimal
      · rintro _ ⟨h, hh, rfl⟩; exact im_TA hh hT ξ
      · exact isClosed_eq (by fun_prop) continuous_const
    exact this hk
  have : (KC π ξ : Set H) ⊆ {k' | (⟪k', k⟫_ℂ).im = 0} := by
    apply closure_minimal
    · rintro _ ⟨T, hT, rfl⟩; exact h1 T hT k hk
    · exact isClosed_eq (by fun_prop) continuous_const
  exact this hk'

/-- `K' = (iK)ᗮ` -/
lemma KC_of (hcyc : Dense (Set.range fun a => π a ξ)) (v : H) :
    v - Complex.I • PP π ξ (-Complex.I • v) ∈ KC π ξ := by
  set w := v - Complex.I • PP π ξ (-Complex.I • v) with hw
  have hz : w - (KC π ξ).starProjection w = 0 := by
    apply dens hcyc
    · intro h hh
      rw [inner_sub_left, Complex.sub_im, KR_KC (KR_mem hh) (Submodule.starProjection_apply_mem (KC π ξ) w),
        sub_zero]
      have h1 := PP_orth (π := π) (ξ := ξ) (-Complex.I • v) (KR_mem hh)
      have h2 : w = Complex.I • (-Complex.I • v - PP π ξ (-Complex.I • v)) := by
        rw [hw, smul_sub, smul_smul]; simp
      rw [h2, inner_smul_left, Complex.mul_im, h1]; simp
    · intro T hT
      have := Submodule.starProjection_inner_eq_zero (K := KC π ξ) w _ (KC_mem hT)
      rwa [real_inner_eq_re_inner ℂ] at this
  rw [sub_eq_zero] at hz
  rw [hz]; exact Submodule.starProjection_apply_mem _ _

lemma PP_xi : PP π ξ ξ = ξ := by
  apply Submodule.starProjection_eq_self_iff.2
  have := KR_mem (π := π) (ξ := ξ) (IsSelfAdjoint.one M)
  simpa using this

lemma PP_I_xi : PP π ξ (-Complex.I • ξ) = 0 := by
  apply (Submodule.starProjection_apply_eq_zero_iff _).2
  rw [Submodule.mem_orthogonal']
  intro k hk
  rw [real_inner_eq_re_inner ℂ]
  have : (KR π ξ : Set H) ⊆ {k | (⟪-Complex.I • ξ, k⟫_ℂ).re = 0} := by
    apply closure_minimal
    · rintro _ ⟨h, hh, rfl⟩
      show (⟪-Complex.I • ξ, π h ξ⟫_ℂ).re = 0
      rw [inner_smul_left]
      simp [im_sa (π := π) hh ξ]
    · exact isClosed_eq (by fun_prop) continuous_const
  exact this hk

lemma Rop_xi : Rop π ξ ξ = ξ := by rw [Rop_apply, PP_xi, PP_I_xi]; simp

lemma Rop_num (v : H) : (⟪v, Rop π ξ v⟫_ℂ).re = ‖PP π ξ v‖ ^ 2 + ‖PP π ξ (-Complex.I • v)‖ ^ 2 := by
  have h1 : ∀ w, (⟪w, PP π ξ w⟫_ℂ).re = ‖PP π ξ w‖ ^ 2 := by
    intro w
    have := PP_orth (π := π) (ξ := ξ) w (PP_mem w)
    rw [inner_sub_left, Complex.sub_re, sub_eq_zero] at this
    rw [this, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [Rop_apply, inner_add_right, Complex.add_re, h1, ← h1 (-Complex.I • v)]
  congr 1
  rw [inner_smul_left, inner_smul_right]; simp

lemma Rop_inj (hcyc : Dense (Set.range fun a => π a ξ)) {v : H} (hv : Rop π ξ v = 0) : v = 0 := by
  have h1 := Rop_num (π := π) (ξ := ξ) v
  rw [hv, inner_zero_right, Complex.zero_re] at h1
  have h2 : PP π ξ v = 0 := by
    have : ‖PP π ξ v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖PP π ξ v‖, sq_nonneg ‖PP π ξ (-Complex.I • v)‖]
    simpa using this
  have h3 : PP π ξ (-Complex.I • v) = 0 := by
    have : ‖PP π ξ (-Complex.I • v)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖PP π ξ v‖, sq_nonneg ‖PP π ξ (-Complex.I • v)‖]
    simpa using this
  have h4 : ∀ h : M, IsSelfAdjoint h → ⟪v, π h ξ⟫_ℂ = 0 := by
    intro h hh
    have k1 := PP_orth (π := π) (ξ := ξ) v (KR_mem hh)
    have k2 := PP_orth (π := π) (ξ := ξ) (-Complex.I • v) (KR_mem hh)
    rw [h2, sub_zero] at k1
    rw [h3, sub_zero, inner_smul_left] at k2
    apply Complex.ext
    · exact k1
    · simpa using k2
  have h5 : ∀ a : M, ⟪v, π a ξ⟫_ℂ = 0 := by
    intro a
    rw [← realPart_add_I_smul_imaginaryPart a]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      inner_add_right, inner_smul_right]
    rw [h4 _ (realPart a).2, h4 _ (imaginaryPart a).2]; simp
  have h6 : ∀ w, ⟪v, w⟫_ℂ = 0 := by
    intro w
    have : closure (Set.range fun a => π a ξ) ⊆ {w | ⟪v, w⟫_ℂ = 0} := by
      apply closure_minimal
      · rintro _ ⟨a, rfl⟩; exact h5 a
      · exact isClosed_eq (by fun_prop) continuous_const
    exact this (hcyc w)
  exact inner_self_eq_zero.1 (h6 v)

end E
end X413
end PartE

section PartF
open Filter Topology
open scoped InnerProductSpace
namespace X413
section F
variable {M : Type*} [CStarAlgebra M]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H}

lemma Rop_symm (v w : H) : ⟪Rop π ξ v, w⟫_ℂ = ⟪v, Rop π ξ w⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 Rop_sa) v w

lemma dich (hcyc : Dense (Set.range fun a => π a ξ)) (hξ : ‖ξ‖ = 1) :
    (∀ v, ⟪ξ, v⟫_ℂ = 0 → Rop π ξ v = (2 : ℂ) • v) ∨
    ∃ l : ℝ, 0 < l ∧ l < 2 ∧ ∀ ε > 0, ∃ v, ‖v‖ = 1 ∧ ⟪ξ, v⟫_ℂ = 0 ∧
      ‖Rop π ξ v - (l : ℂ) • v‖ ≤ ε := by
  let E0 : H →L[ℂ] H := (ContinuousLinearMap.toSpanSingleton ℂ ξ) ∘L (innerSL ℂ ξ)
  have hE : ∀ v, E0 v = ⟪ξ, v⟫_ℂ • ξ := fun v => by simp [E0]
  let T := Rop π ξ + E0
  have hTa : ∀ v, T v = Rop π ξ v + ⟪ξ, v⟫_ℂ • ξ := fun v => by simp [T, hE]
  have hT : IsSelfAdjoint T := by
    refine Rop_sa.add ?_
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    show ⟪E0 v, w⟫_ℂ = ⟪v, E0 w⟫_ℂ
    rw [hE, hE, inner_smul_left, inner_smul_right, inner_conj_symm]; ring
  have hxx : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  by_cases hl : ∃ l ∈ spectrum ℝ T, l ≠ 0 ∧ l ≠ 2
  · right
    obtain ⟨l, hl, l0, l2⟩ := hl
    have A : ∀ ε > 0, ∃ v, ‖v‖ = 1 ∧ ⟪ξ, v⟫_ℂ = 0 ∧ ‖Rop π ξ v - (l : ℂ) • v‖ ≤ ε := by
      intro ε hε
      have hl2 : 0 < |2 - l| := abs_pos.2 (sub_ne_zero.2 (Ne.symm l2))
      set δ := min (|2 - l| / 2) (ε / 4) with hδ
      have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
      obtain ⟨u, hu, hu2⟩ := approx_eig hT hl δ0
      set c := ⟪ξ, u⟫_ℂ with hc
      have e1 : ⟪ξ, T u - (l : ℂ) • u⟫_ℂ = ((2 - l : ℝ) : ℂ) * c := by
        rw [hTa, inner_sub_right, inner_add_right, ← Rop_symm, Rop_xi, inner_smul_right,
          inner_smul_right, hxx, ← hc]; push_cast; ring
      have e2 : |2 - l| * ‖c‖ ≤ δ := by
        have := norm_inner_le_norm (𝕜 := ℂ) ξ (T u - (l : ℂ) • u)
        rw [e1, norm_mul, hξ, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
        exact this.trans hu2
      have e3 : ‖c‖ ≤ 1 / 2 := by
        have : δ ≤ |2 - l| / 2 := min_le_left _ _
        have : |2 - l| * ‖c‖ ≤ |2 - l| * (1 / 2) := by linarith
        exact le_of_mul_le_mul_left this hl2
      set v := u - c • ξ with hv
      have e4 : 1 / 2 ≤ ‖v‖ := by
        have := norm_sub_norm_le u (c • ξ)
        rw [hu, norm_smul, hξ, mul_one] at this
        linarith
      have e5 : Rop π ξ v - (l : ℂ) • v = (T u - (l : ℂ) • u) - (((2 - l : ℝ) : ℂ) * c) • ξ := by
        rw [hv, map_sub, map_smul, Rop_xi, hTa, ← hc]; push_cast; module
      have e6 : ‖Rop π ξ v - (l : ℂ) • v‖ ≤ 2 * δ := by
        rw [e5]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, hξ, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith
      have e7 : 0 < ‖v‖ := by linarith
      refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, ?_⟩
      · rw [norm_smul]; simp [e7.ne']
      · rw [inner_smul_right, hv, inner_sub_right, inner_smul_right, hxx, ← hc]; simp
      · rw [map_smul, smul_comm (l : ℂ), ← smul_sub, norm_smul]
        simp only [Complex.norm_real, norm_inv, norm_norm]
        rw [inv_mul_le_iff₀ e7]
        have : δ ≤ ε / 4 := min_le_right _ _
        nlinarith
    have B : ∀ ε > 0, -ε ≤ l ∧ l ≤ 2 + ε := by
      intro ε hε
      obtain ⟨v, hv, -, hv2⟩ := A ε hε
      have h1 := Rop_num (π := π) (ξ := ξ) v
      have h2 := abs_real_inner_le_norm v v
      have h3 : (⟪v, Rop π ξ v - (l : ℂ) • v⟫_ℂ).re = (⟪v, Rop π ξ v⟫_ℂ).re - l := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
      have h4 : |(⟪v, Rop π ξ v - (l : ℂ) • v⟫_ℂ).re| ≤ ε := by
        refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        rw [hv, one_mul]; exact hv2
      have h5 : ∀ w, ‖PP π ξ w‖ ≤ ‖w‖ := fun w => (KR π ξ).norm_starProjection_apply_le w
      have h6 := h5 v
      have h7 := h5 (-Complex.I • v)
      rw [norm_smul] at h7
      simp only [norm_neg, Complex.norm_I, one_mul] at h7
      rw [hv] at h6 h7
      rw [h3, h1] at h4
      have h8 := abs_le.1 h4
      constructor
      · nlinarith [sq_nonneg ‖PP π ξ v‖, sq_nonneg ‖PP π ξ (-Complex.I • v)‖]
      · have k1 : ‖PP π ξ v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (PP π ξ v)]
        have k2 : ‖PP π ξ (-Complex.I • v)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (PP π ξ (-Complex.I • v))]
        linarith
    refine ⟨l, ?_, ?_, A⟩
    · refine lt_of_le_of_ne ?_ (Ne.symm l0)
      exact le_of_forall_pos_le_add fun ε hε => by linarith [(B ε hε).1]
    · refine lt_of_le_of_ne ?_ l2
      exact le_of_forall_pos_le_add fun ε hε => by linarith [(B ε hε).2]
  · left
    push Not at hl
    have h0 : T * (T - (2 : ℝ) • (1 : H →L[ℂ] H)) = 0 := by
      have h1 : cfc (fun t : ℝ => t * (t - 2)) T = 0 := by
        have : cfc (fun t : ℝ => t * (t - 2)) T = cfc (fun _ : ℝ => (0 : ℝ)) T := by
          apply cfc_congr
          intro t ht
          by_cases h : t = 0
          · simp [h]
          · simp [hl t ht h]
        rw [this]; simp
      rw [cfc_mul (fun t => t) (fun t => t - 2) T (by fun_prop) (by fun_prop), cfc_id' ℝ T,
        cfc_shift hT] at h1
      exact h1
    intro v hv
    have h1 : ∀ w, ⟪ξ, w⟫_ℂ = 0 → T w = Rop π ξ w := fun w hw => by rw [hTa, hw]; simp
    have h2 : ⟪ξ, Rop π ξ v⟫_ℂ = 0 := by rw [← Rop_symm, Rop_xi, hv]
    have h3 : T (T v - (2 : ℂ) • v) = 0 := by
      have := congrArg (fun S : H →L[ℂ] H => S v) h0
      have e : (2 : ℂ) • v = (2 : ℝ) • v := by rw [← Complex.coe_smul]; norm_num
      rw [e]
      simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.zero_apply] using this
    rw [h1 v hv, h1 _ (by rw [inner_sub_right, inner_smul_right, h2, hv]; simp)] at h3
    exact sub_eq_zero.1 (Rop_inj hcyc h3)

/-- commuting operators, not nec. self-adjoint -/
def CM (π : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop := ∀ a, T * π a = π a * T

lemma CM.star {T : H →L[ℂ] H} (hT : CM π T) : CM π (star T) := by
  intro a
  have := congrArg Star.star (hT (Star.star a))
  rw [star_mul, star_mul, ← map_star, star_star] at this
  exact this.symm

lemma CSA_iff {T : H →L[ℂ] H} : T ∈ CSA π ↔ star T = T ∧ CM π T := Iff.rfl

lemma eigpair (hcyc : Dense (Set.range fun a => π a ξ)) {l : ℝ} (l0 : 0 < l) (l2 : l < 2)
    (hl : ∀ ε > 0, ∃ v, ‖v‖ = 1 ∧ ⟪ξ, v⟫_ℂ = 0 ∧ ‖Rop π ξ v - (l : ℂ) • v‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : M) (T : H →L[ℂ] H), CM π T ∧ ‖π x ξ - T ξ‖ ≤ ε ∧
      ‖π (star x) ξ - (((2 - l) / l : ℝ) : ℂ) • (star T) ξ‖ ≤ ε ∧
      ∃ v, ‖v‖ = 1 ∧ ⟪ξ, v⟫_ℂ = 0 ∧ ‖π x ξ - v‖ ≤ ε := by
  have l2' : 0 < 2 - l := by linarith
  set A := l⁻¹ with hA
  set B := (2 - l)⁻¹ with hB
  have A0 : 0 < A := by positivity
  have B0 : 0 < B := by positivity
  set δ := ε / (6 * (A + B)) with hδ
  have δ0 : 0 < δ := by positivity
  have hδA : 6 * (A + B) * δ = ε := by rw [hδ]; field_simp
  obtain ⟨v, hv1, hv2, hv3⟩ := hl δ δ0
  set y := PP π ξ v with hy
  set z := PP π ξ (-Complex.I • v) with hz
  obtain ⟨h1, hh1, e1⟩ := KR_approx (PP_mem (π := π) (ξ := ξ) v) δ0
  obtain ⟨h2, hh2, e2⟩ := KR_approx (PP_mem (π := π) (ξ := ξ) (-Complex.I • v)) δ0
  obtain ⟨T1, hT1, e3⟩ := KC_approx (KC_of hcyc v) δ0
  obtain ⟨T2, hT2, e4⟩ := KC_approx (KC_of hcyc (-Complex.I • v)) δ0
  have e4' : -Complex.I • v - Complex.I • PP π ξ (-Complex.I • -Complex.I • v) =
      -Complex.I • v + Complex.I • y := by
    have : -Complex.I • -Complex.I • v = -v := by rw [smul_smul]; simp
    rw [this, map_neg, smul_neg, sub_neg_eq_add]
  rw [e4'] at e4
  rw [← hz] at e2 e3
  rw [← hy] at e1
  rw [Rop_apply, ← hy, ← hz] at hv3
  let x : M := (A : ℂ) • (h1 + Complex.I • h2)
  let T : H →L[ℂ] H := (B : ℂ) • (T1 + Complex.I • T2)
  have hx : star x = (A : ℂ) • (h1 - Complex.I • h2) := by
    simp only [x, star_smul, star_add, hh1.star_eq, hh2.star_eq, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    rw [neg_smul, sub_eq_add_neg]
  have hTs : star T = (B : ℂ) • (T1 - Complex.I • T2) := by
    simp only [T, star_smul, star_add, hT1.1, hT2.1, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    rw [neg_smul, sub_eq_add_neg]
  have nA : ‖(A : ℂ)‖ = A := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos A0]
  have nB : ‖(B : ℂ)‖ = B := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos B0]
  have nI : ∀ w : H, ‖Complex.I • w‖ = ‖w‖ := fun w => by rw [norm_smul]; simp
  have Al : (A : ℂ) * l = 1 := by rw [hA]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast l0.ne')
  have Bl : (B : ℂ) * (2 - l) = 1 := by
    have h0 : ((2 - l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast l2'.ne'
    rw [hB]; push_cast at h0 ⊢; exact inv_mul_cancel₀ h0
  have f1 : ‖π x ξ - v‖ ≤ 3 * A * δ := by
    have : π x ξ - v = (A : ℂ) • ((π h1 ξ - y) + Complex.I • (π h2 ξ - z) +
        (y + Complex.I • z - (l : ℂ) • v)) := by
      have : v = ((A : ℂ) * l) • v := by rw [Al, one_smul]
      conv_lhs => rw [this]
      simp only [x, map_smul, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
      module
    rw [this, norm_smul, nA]
    have := norm_add_le ((π h1 ξ - y) + Complex.I • (π h2 ξ - z)) (y + Complex.I • z - (l : ℂ) • v)
    have h4 := norm_add_le (π h1 ξ - y) (Complex.I • (π h2 ξ - z))
    rw [nI] at h4
    nlinarith
  have f2 : ‖T ξ - v‖ ≤ 3 * B * δ := by
    have : T ξ - v = (B : ℂ) • ((T1 ξ - (v - Complex.I • z)) +
        Complex.I • (T2 ξ - (-Complex.I • v + Complex.I • y)) -
        (y + Complex.I • z - (l : ℂ) • v)) := by
      have : v = ((B : ℂ) * (2 - l)) • v := by rw [Bl, one_smul]
      conv_lhs => rw [this]
      simp only [T, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_sub, smul_add,
        smul_smul, mul_neg, neg_smul, Complex.I_mul_I]
      match_scalars <;> (ring_nf <;> simp only [Complex.I_sq] <;> ring)
    rw [this, norm_smul, nB]
    have := norm_sub_le ((T1 ξ - (v - Complex.I • z)) +
        Complex.I • (T2 ξ - (-Complex.I • v + Complex.I • y))) (y + Complex.I • z - (l : ℂ) • v)
    have h4 := norm_add_le (T1 ξ - (v - Complex.I • z)) (Complex.I • (T2 ξ - (-Complex.I • v + Complex.I • y)))
    rw [nI] at h4
    nlinarith
  have f3 : ‖π (star x) ξ - (((2 - l) / l : ℝ) : ℂ) • (star T) ξ‖ ≤ 4 * A * δ := by
    have hAB : (((2 - l) / l : ℝ) : ℂ) * (B : ℂ) = A := by
      rw [hA, hB]; push_cast
      have h0 : ((2 - l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast l2'.ne'
      push_cast at h0
      have : (l : ℂ) ≠ 0 := by exact_mod_cast l0.ne'
      field_simp
    have : π (star x) ξ - (((2 - l) / l : ℝ) : ℂ) • (star T) ξ =
        (A : ℂ) • ((π h1 ξ - y) - Complex.I • (π h2 ξ - z) - ((T1 ξ - (v - Complex.I • z)) -
        Complex.I • (T2 ξ - (-Complex.I • v + Complex.I • y)))) := by
      rw [hTs, hx, ContinuousLinearMap.smul_apply, smul_smul, hAB]
      simp only [map_smul, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        smul_sub, smul_add, smul_smul, mul_neg, neg_smul, Complex.I_mul_I]
      match_scalars <;> (ring_nf <;> simp only [Complex.I_sq] <;> ring)
    rw [this, norm_smul, nA]
    have := norm_sub_le ((π h1 ξ - y) - Complex.I • (π h2 ξ - z)) ((T1 ξ - (v - Complex.I • z)) -
        Complex.I • (T2 ξ - (-Complex.I • v + Complex.I • y)))
    have h4 := norm_sub_le (T1 ξ - (v - Complex.I • z)) (Complex.I • (T2 ξ - (-Complex.I • v + Complex.I • y)))
    have h5 := norm_sub_le (π h1 ξ - y) (Complex.I • (π h2 ξ - z))
    rw [nI] at h4 h5
    nlinarith
  refine ⟨x, T, ?_, ?_, ?_, v, hv1, hv2, ?_⟩
  · intro a
    simp only [T]
    rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hT1.2, hT2.2]
  · have : π x ξ - T ξ = (π x ξ - v) - (T ξ - v) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [mul_pos A0 δ0, mul_pos B0 δ0]
  · nlinarith [mul_pos A0 δ0, mul_pos B0 δ0]
  · nlinarith [mul_pos A0 δ0, mul_pos B0 δ0]

end F
end X413
end PartF

section PartG
open Filter Topology
open scoped InnerProductSpace
namespace X413
section G0
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma absE (y : A) : ∃ a : A, 0 ≤ a ∧ a * a = star y * y ∧
    ∀ z, Commute (star y * y) z → Commute a z := by
  have h0 : 0 ≤ star y * y := star_mul_self_nonneg y
  refine ⟨cfc Real.sqrt (star y * y), cfc_nonneg fun t _ => Real.sqrt_nonneg t, ?_, fun z hz => hz.cfc_real _⟩
  rw [← cfc_mul Real.sqrt Real.sqrt _ (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← cfc_id' ℝ (star y * y)]
  apply cfc_congr
  intro t ht
  exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 ht)

lemma polA {x a b : A} (ha : 0 ≤ a) (ha2 : a * a = star x * x) (hb : 0 ≤ b)
    (hb2 : b * b = x * star x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ri : A, star r = r ∧ star ri = ri ∧ r * r = a + δ • (1 : A) ∧ r * ri = 1 ∧
      (x * ri) * star (x * ri) ≤ b ∧ ∀ z, Commute a z → Commute r z ∧ Commute ri z := by
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  let f : ℝ → ℝ := fun t => √(max t 0 + δ)
  let g : ℝ → ℝ := fun t => (√(max t 0 + δ))⁻¹
  have hp : ∀ t : ℝ, 0 < max t 0 + δ := fun t => by positivity
  have hf : Continuous f := by simp only [f]; fun_prop
  have hg : Continuous g := by
    simp only [g]
    exact hf.inv₀ fun t => (Real.sqrt_pos.2 (hp t)).ne'
  have sp : ∀ t ∈ spectrum ℝ a, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg ha ht
  have e1 : cfc f a * cfc f a = a + δ • (1 : A) := by
    rw [← cfc_mul f f a hf.continuousOn hf.continuousOn]
    have : a + δ • (1 : A) = cfc (fun t : ℝ => t + δ) a := by
      rw [cfc_add a (fun t => t) (fun _ => δ) (by fun_prop) (by fun_prop), cfc_id' ℝ a, cfc_const δ a,
        Algebra.algebraMap_eq_smul_one]
    rw [this]
    apply cfc_congr
    intro t ht
    simp only [f]
    rw [Real.mul_self_sqrt (hp t).le, max_eq_left (sp t ht)]
  have e2 : cfc f a * cfc g a = 1 := by
    rw [← cfc_mul f g a hf.continuousOn hg.continuousOn, ← cfc_const_one ℝ a]
    congr 1; funext t
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hp t)).ne'
  have s2 : star (cfc g a) = cfc g a := (cfc_predicate (R := ℝ) g a).star_eq
  refine ⟨cfc f a, cfc g a, (cfc_predicate (R := ℝ) f a).star_eq, s2, e1, e2, ?_, fun z hz =>
    ⟨hz.cfc_real _, hz.cfc_real _⟩⟩
  set c := (x * cfc g a) * star (x * cfc g a) with hc
  have c0 : 0 ≤ c := mul_star_self_nonneg _
  have h1 : c * c ≤ b * b := by
    have k1 : c * c = x * (cfc g a * cfc g a * (a * a) * (cfc g a * cfc g a)) * star x := by
      rw [ha2, hc, star_mul, s2]; simp only [mul_assoc]
    have k2 : cfc g a * cfc g a * (a * a) * (cfc g a * cfc g a) ≤ 1 := by
      have k3 : cfc g a * cfc g a * (a * a) * (cfc g a * cfc g a) =
          cfc (fun t => (g t * g t) * (t * t) * (g t * g t)) a := by
        rw [cfc_mul (fun t => (g t * g t) * (t * t)) (fun t => g t * g t) a (by fun_prop) (by fun_prop),
          cfc_mul (fun t => g t * g t) (fun t => t * t) a (by fun_prop) (by fun_prop),
          cfc_mul g g a (by fun_prop) (by fun_prop), cfc_mul (fun t => t) (fun t => t) a (by fun_prop) (by fun_prop),
          cfc_id' ℝ a]
      rw [k3]
      apply cfc_le_one
      intro t ht
      have ht0 := sp t ht
      have hq : g t * g t = (t + δ)⁻¹ := by
        simp only [g]
        rw [← mul_inv, Real.mul_self_sqrt (hp t).le, max_eq_left ht0]
      simp only [hq]
      have : 0 < t + δ := by linarith
      rw [show (t + δ)⁻¹ * (t * t) * (t + δ)⁻¹ = (t / (t + δ)) ^ 2 by field_simp]
      have h5 : t / (t + δ) ≤ 1 := by rw [div_le_one this]; linarith
      have h6 : 0 ≤ t / (t + δ) := by positivity
      nlinarith
    rw [k1, hb2]
    have := star_right_conjugate_le_conjugate k2 x
    simpa using this
  have h2 := CFC.sqrt_le_sqrt _ _ h1
  rwa [CFC.sqrt_mul_self c c0, CFC.sqrt_mul_self b hb] at h2
end G0

section G
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma star_inner (T : H →L[ℂ] H) (x y : H) : ⟪T x, y⟫_ℂ = ⟪x, (star T) y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
lemma star_inner' (T : H →L[ℂ] H) (x y : H) : ⟪(star T) x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  rw [star_inner, star_star]

lemma nsq (S : H →L[ℂ] H) (ξ : H) : ‖S ξ‖ ^ 2 = (⟪(star S * S) ξ, ξ⟫_ℂ).re := by
  rw [ContinuousLinearMap.mul_apply, star_inner', inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma pos_re {S : H →L[ℂ] H} (hS : 0 ≤ S) (ξ : H) : 0 ≤ (⟪S ξ, ξ⟫_ℂ).re :=
  ((ContinuousLinearMap.nonneg_iff_isPositive S).1 hS).re_inner_nonneg_left ξ

lemma mono_re {S S' : H →L[ℂ] H} (hS : S ≤ S') (ξ : H) : (⟪S ξ, ξ⟫_ℂ).re ≤ (⟪S' ξ, ξ⟫_ℂ).re := by
  have := pos_re (sub_nonneg.2 hS) ξ
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, Complex.sub_re] at this
  linarith

lemma CS_pol {X T a b a' b' : H →L[ℂ] H} (ξ : H) (c1 : Commute X T) (c2 : Commute X (star T))
    (ha : 0 ≤ a) (ha2 : a * a = star X * X) (hb : 0 ≤ b) (hb2 : b * b = X * star X)
    (ha' : 0 ≤ a') (ha2' : a' * a' = star T * T) (hb' : 0 ≤ b') (hb2' : b' * b' = T * star T)
    (k1 : ∀ z, Commute (star X * X) z → Commute a z) (k2 : ∀ z, Commute (X * star X) z → Commute b z)
    (k1' : ∀ z, Commute (star T * T) z → Commute a' z) (k2' : ∀ z, Commute (T * star T) z → Commute b' z) :
    ‖⟪T ξ, X ξ⟫_ℂ‖ ^ 2 ≤ (⟪(a * b') ξ, ξ⟫_ℂ).re * (⟪(b * a') ξ, ξ⟫_ℂ).re := by
  have c3 : Commute (star X) T := by have := c2.star_star; rwa [star_star] at this
  have c4 : Commute (star X) (star T) := c1.star_star
  have aT : Commute a T := k1 _ (c3.mul_left c1)
  have aT' : Commute a (star T) := k1 _ (c4.mul_left c2)
  have bT : Commute b T := k2 _ (c1.mul_left c3)
  have bT' : Commute b (star T) := k2 _ (c2.mul_left c4)
  have b'a : Commute b' a := k2' _ (aT.symm.mul_left aT'.symm)
  have a'b : Commute a' b := k1' _ (bT'.symm.mul_left bT.symm)
  have b'X : Commute b' X := k2' _ (c1.symm.mul_left c2.symm)
  have b'X' : Commute b' (star X) := k2' _ (c3.symm.mul_left c4.symm)
  have key : ∀ δ : ℝ, 0 < δ → ‖⟪T ξ, X ξ⟫_ℂ‖ ^ 2 ≤
      ((⟪(a * b') ξ, ξ⟫_ℂ).re + δ * (⟪(a + b') ξ, ξ⟫_ℂ).re + δ ^ 2 * ‖ξ‖ ^ 2) * (⟪(b * a') ξ, ξ⟫_ℂ).re := by
    intro δ hδ
    obtain ⟨r, ri, rs, ris, rr, rri, hle, hc⟩ := polA ha ha2 hb hb2 hδ
    obtain ⟨q, qi, qs, qis, qq, qqi, hle', hc'⟩ := polA (x := star T) hb' (by rw [star_star]; exact hb2')
      ha' (by rw [star_star]; exact ha2') hδ
    have aq := (hc' a b'a)
    have rq : Commute r q := (hc _ aq.1.symm).1
    have riq : Commute ri q := (hc _ aq.1.symm).2
    have rqi : Commute r qi := (hc _ aq.2.symm).1
    have riqi : Commute ri qi := (hc _ aq.2.symm).2
    have qX := (hc' _ b'X').1
    have qiX := (hc' _ b'X').2
    have qiX2 := (hc' _ b'X).2
    have riT := (hc _ aT).2
    have riT' := (hc _ aT').2
    set S := ri * star X * (qi * T) with hS
    have e1 : (q * r) * S = star X * T := by
      calc (q * r) * S = q * ((r * ri) * star X) * qi * T := by rw [hS]; simp only [mul_assoc]
        _ = q * star X * qi * T := by rw [rri, one_mul]
        _ = star X * (q * qi) * T := by rw [qX.eq]; simp only [mul_assoc]
        _ = star X * T := by rw [qqi, mul_one]
    have e2 : ⟪T ξ, X ξ⟫_ℂ = ⟪S ξ, (r * q) ξ⟫_ℂ := by
      have h1 : ⟪(star X * T) ξ, ξ⟫_ℂ = ⟪T ξ, X ξ⟫_ℂ := by
        rw [ContinuousLinearMap.mul_apply, star_inner']
      rw [← h1, ← e1, ContinuousLinearMap.mul_apply, star_inner, star_mul, rs, qs]
    have e3 : ‖(r * q) ξ‖ ^ 2 = (⟪(a * b') ξ, ξ⟫_ℂ).re + δ * (⟪(a + b') ξ, ξ⟫_ℂ).re + δ ^ 2 * ‖ξ‖ ^ 2 := by
      have h1 : star (r * q) * (r * q) = a * b' + δ • (a + b') + (δ ^ 2) • (1 : H →L[ℂ] H) := by
        rw [star_mul, rs, qs]
        calc q * r * (r * q) = (r * r) * (q * q) := by
              rw [← rq.eq, mul_assoc, ← mul_assoc q r q, ← rq.eq]; simp only [mul_assoc]
          _ = _ := by
              rw [rr, qq]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
                smul_smul, smul_add, sq]; abel
      rw [nsq, h1]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
        Complex.add_re, ContinuousLinearMap.one_apply]
      have h2 : ∀ (t : ℝ) (w : H), (⟪t • w, ξ⟫_ℂ).re = t * (⟪w, ξ⟫_ℂ).re := by
        intro t w
        rw [← Complex.coe_smul, inner_smul_left]; simp
      rw [h2, h2, inner_add_left, Complex.add_re, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    have e4 : ‖S ξ‖ ^ 2 ≤ (⟪(b * a') ξ, ξ⟫_ℂ).re := by
      set c := (X * ri) * star (X * ri) with hcc
      set d := (star T * qi) * star (star T * qi) with hd
      have h1 : star S * S = c * d := by
        rw [hS, hcc, hd]; simp only [star_mul, ris, qis, star_star]
        calc star T * qi * (X * ri) * (ri * star X * (qi * T))
            = star T * (qi * X) * (ri * ri) * (star X * qi) * T := by simp only [mul_assoc]
          _ = star T * (X * qi) * (ri * ri) * (qi * star X) * T := by rw [qiX2.eq, qiX.eq]
          _ = (star T * X) * (qi * (ri * ri)) * qi * (star X * T) := by simp only [mul_assoc]
          _ = (X * star T) * ((ri * ri) * qi) * qi * (T * star X) := by
              rw [c2.symm.eq, c3.eq, (riqi.symm.mul_right riqi.symm).eq]
          _ = X * (star T * (ri * ri)) * (qi * qi * T) * star X := by simp only [mul_assoc]
          _ = X * ((ri * ri) * star T) * (qi * qi * T) * star X := by
              rw [(riT'.symm.mul_right riT'.symm).eq]
          _ = X * (ri * ri) * ((star T * (qi * qi) * T) * star X) := by simp only [mul_assoc]
          _ = X * (ri * ri) * (star X * (star T * (qi * qi) * T)) := by
              rw [((c4.mul_right (qiX.symm.mul_right qiX.symm)).mul_right c3).eq]
          _ = _ := by simp only [mul_assoc]
      have cX : ∀ z, Commute z a' → Commute z (star T) → True := fun _ _ _ => trivial
      have cd : Commute b d := by
        rw [hd, star_mul, star_star, qis]
        have hbq : Commute b qi := ((hc' _ (k2' _ (bT.symm.mul_left bT'.symm))).2).symm
        exact ((bT'.mul_right hbq).mul_right (hbq.mul_right bT))
      have cc : Commute c a' := by
        rw [hcc, star_mul, ris]
        have ha'X : Commute a' X := k1' _ (c2.symm.mul_left c1.symm)
        have ha'X' : Commute a' (star X) := k1' _ (c4.symm.mul_left c3.symm)
        have ha'a : Commute a' a := k1' _ (aT'.symm.mul_left aT.symm)
        have ha'r : Commute a' ri := ((hc _ ha'a.symm).2).symm
        exact ((ha'X.mul_right ha'r).mul_right (ha'r.mul_right ha'X')).symm
      have ca : Commute c d := by
        rw [hcc, hd, star_mul, star_mul, star_star, ris, qis]
        have x1 : Commute (X * ri) (star T * qi) :=
          (c2.mul_right qiX2.symm).mul_left (riT'.mul_right riqi)
        have x2 : Commute (X * ri) (qi * T) :=
          (qiX2.symm.mul_right c1).mul_left (riqi.mul_right riT)
        have x3 : Commute (ri * star X) (star T * qi) :=
          (riT'.mul_right riqi).mul_left (c4.mul_right qiX.symm)
        have x4 : Commute (ri * star X) (qi * T) :=
          (riqi.mul_right riT).mul_left (qiX.symm.mul_right c3)
        exact (x1.mul_right x2).mul_left (x3.mul_right x4)
      have h2 : c * d ≤ b * a' := by
        have p1 : 0 ≤ (b - c) * a' := Commute.mul_nonneg (sub_nonneg.2 hle) ha' (a'b.symm.sub_left cc)
        have p2 : 0 ≤ c * (a' - d) := Commute.mul_nonneg (mul_star_self_nonneg _) (sub_nonneg.2 hle')
          (cc.sub_right ca)
        have : b * a' - c * d = (b - c) * a' + c * (a' - d) := by noncomm_ring
        rw [← sub_nonneg, this]; exact add_nonneg p1 p2
      rw [nsq, h1]; exact mono_re h2 ξ
    calc ‖⟪T ξ, X ξ⟫_ℂ‖ ^ 2 ≤ (‖S ξ‖ * ‖(r * q) ξ‖) ^ 2 := by
          rw [e2]; gcongr; exact norm_inner_le_norm _ _
      _ = ‖(r * q) ξ‖ ^ 2 * ‖S ξ‖ ^ 2 := by ring
      _ ≤ _ := by rw [← e3]; gcongr
  have lim : Tendsto (fun δ : ℝ => ((⟪(a * b') ξ, ξ⟫_ℂ).re + δ * (⟪(a + b') ξ, ξ⟫_ℂ).re + δ ^ 2 * ‖ξ‖ ^ 2)
      * (⟪(b * a') ξ, ξ⟫_ℂ).re) (𝓝[>] 0) (𝓝 ((⟪(a * b') ξ, ξ⟫_ℂ).re * (⟪(b * a') ξ, ξ⟫_ℂ).re)) := by
    have : Continuous (fun δ : ℝ => ((⟪(a * b') ξ, ξ⟫_ℂ).re + δ * (⟪(a + b') ξ, ξ⟫_ℂ).re + δ ^ 2 * ‖ξ‖ ^ 2)
      * (⟪(b * a') ξ, ξ⟫_ℂ).re) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ)

end G
end X413
end PartG

section PartH
open Filter Topology
open scoped InnerProductSpace
namespace X413
section H1
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma nsq_eq {S W : H →L[ℂ] H} (h : star S * S = star W * W) (ξ : H) : ‖S ξ‖ = ‖W ξ‖ := by
  have : ‖S ξ‖ ^ 2 = ‖W ξ‖ ^ 2 := by rw [nsq, nsq, h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma nsub (x y : H) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 := by
  have := @norm_sub_sq ℂ H _ _ _ x y
  simpa using this

lemma PI_pol {X T a b a' b' : H →L[ℂ] H} (ξ : H) (c1 : Commute X T) (c2 : Commute X (star T))
    (ha : 0 ≤ a) (ha2 : a * a = star X * X) (hb : 0 ≤ b) (hb2 : b * b = X * star X)
    (ha' : 0 ≤ a') (ha2' : a' * a' = star T * T) (hb' : 0 ≤ b') (hb2' : b' * b' = T * star T)
    (k1 : ∀ z, Commute (star X * X) z → Commute a z) (k2 : ∀ z, Commute (X * star X) z → Commute b z)
    (k1' : ∀ z, Commute (star T * T) z → Commute a' z) (k2' : ∀ z, Commute (T * star T) z → Commute b' z)
    {s : ℝ} (hs : 0 < s) :
    ‖a ξ - (s : ℂ) • b' ξ‖ ^ 2 + (s ^ 2)⁻¹ * ‖b ξ - (s : ℂ) • a' ξ‖ ^ 2 ≤
      ‖X ξ - T ξ‖ ^ 2 + (s ^ 2)⁻¹ * ‖(star X) ξ - ((s ^ 2 : ℝ) : ℂ) • (star T) ξ‖ ^ 2 := by
  have h := CS_pol ξ c1 c2 ha ha2 hb hb2 ha' ha2' hb' hb2' k1 k2 k1' k2'
  have sa : ∀ {S : H →L[ℂ] H}, 0 ≤ S → star S = S := fun hS => (IsSelfAdjoint.of_nonneg hS).star_eq
  have na : ‖a ξ‖ = ‖X ξ‖ := nsq_eq (by rw [sa ha, ha2]) ξ
  have nb : ‖b ξ‖ = ‖(star X) ξ‖ := nsq_eq (by rw [sa hb, hb2, star_star]) ξ
  have na' : ‖a' ξ‖ = ‖T ξ‖ := nsq_eq (by rw [sa ha', ha2']) ξ
  have nb' : ‖b' ξ‖ = ‖(star T) ξ‖ := nsq_eq (by rw [sa hb', hb2', star_star]) ξ
  have c3 : Commute (star X) T := by have := c2.star_star; rwa [star_star] at this
  have c4 : Commute (star X) (star T) := c1.star_star
  have aT : Commute a T := k1 _ (c3.mul_left c1)
  have aT' : Commute a (star T) := k1 _ (c4.mul_left c2)
  have bT : Commute b T := k2 _ (c1.mul_left c3)
  have bT' : Commute b (star T) := k2 _ (c2.mul_left c4)
  have b'a : Commute b' a := k2' _ (aT.symm.mul_left aT'.symm)
  have a'b : Commute a' b := k1' _ (bT'.symm.mul_left bT.symm)
  have i1 : (⟪a ξ, b' ξ⟫_ℂ).re = (⟪(a * b') ξ, ξ⟫_ℂ).re := by
    rw [← b'a.eq, ContinuousLinearMap.mul_apply, star_inner b', sa hb']
  have i2 : (⟪b ξ, a' ξ⟫_ℂ).re = (⟪(b * a') ξ, ξ⟫_ℂ).re := by
    rw [← a'b.eq, ContinuousLinearMap.mul_apply, star_inner a', sa ha']
  have i3 : (⟪(star X) ξ, (star T) ξ⟫_ℂ).re = (⟪X ξ, T ξ⟫_ℂ).re := by
    rw [star_inner', ← ContinuousLinearMap.mul_apply, c2.eq, ContinuousLinearMap.mul_apply,
      ← star_inner, ← inner_conj_symm, Complex.conj_re]
  set p := (⟪(a * b') ξ, ξ⟫_ℂ).re
  set q := (⟪(b * a') ξ, ξ⟫_ℂ).re
  have p0 : 0 ≤ p := pos_re (Commute.mul_nonneg ha hb' b'a.symm) ξ
  have q0 : 0 ≤ q := pos_re (Commute.mul_nonneg hb ha' a'b.symm) ξ
  have hI : (⟪X ξ, T ξ⟫_ℂ).re ≤ (s * p + s⁻¹ * q) / 2 := by
    have h1 : (⟪X ξ, T ξ⟫_ℂ).re ≤ ‖⟪T ξ, X ξ⟫_ℂ‖ := by
      rw [← inner_conj_symm, Complex.conj_re]; exact Complex.re_le_norm _
    refine h1.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    refine h.trans ?_
    have : p * q = (s * p) * (s⁻¹ * q) := by field_simp
    rw [this]; nlinarith [sq_nonneg (s * p - s⁻¹ * q)]
  rw [nsub, nsub, nsub, nsub, inner_smul_right, inner_smul_right, inner_smul_right, norm_smul,
    norm_smul, norm_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    i1, i2, i3, na, nb, na', nb']
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (pow_pos hs 2)]
  have e1 : (s ^ 2)⁻¹ * (‖(star X) ξ‖ ^ 2 - 2 * (s * q) + (s * ‖T ξ‖) ^ 2) =
     (s ^ 2)⁻¹ * ‖(star X) ξ‖ ^ 2 - 2 * (s⁻¹ * q) + ‖T ξ‖ ^ 2 := by field_simp
  have e2 : (s ^ 2)⁻¹ * (‖(star X) ξ‖ ^ 2 - 2 * (s ^ 2 * (⟪X ξ, T ξ⟫_ℂ).re) + (s ^ 2 * ‖(star T) ξ‖) ^ 2) =
     (s ^ 2)⁻¹ * ‖(star X) ξ‖ ^ 2 - 2 * (⟪X ξ, T ξ⟫_ℂ).re + s ^ 2 * ‖(star T) ξ‖ ^ 2 := by field_simp
  rw [e1, e2]
  nlinarith

noncomputable def rs (A : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun t : ℝ => (1 + t ^ 2)⁻¹) A

lemma rs_cont : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
  Continuous.inv₀ (by fun_prop) fun t => by positivity

lemma rs_norm {A : H →L[ℂ] H} (x : H) : ‖rs A x‖ ≤ ‖x‖ := by
  have : ‖rs A‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  exact (rs A).le_of_opNorm_le this x |>.trans (by rw [one_mul])

lemma rs_mul {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) : rs A * (1 + A * A) = 1 ∧ (1 + A * A) * rs A = 1 := by
  have e : 1 + A * A = cfc (fun t : ℝ => 1 + t ^ 2) A := by
    rw [cfc_add A (fun _ => (1 : ℝ)) (fun t => t ^ 2) (by fun_prop) (by fun_prop), cfc_const_one ℝ A,
      cfc_pow (fun t => t) 2 A (by fun_prop), cfc_id' ℝ A, sq]
  have hc := rs_cont
  rw [e, rs]
  constructor
  · rw [← cfc_mul _ _ A hc.continuousOn (by fun_prop), ← cfc_const_one ℝ A]
    congr 1; funext t; exact inv_mul_cancel₀ (by positivity)
  · rw [← cfc_mul _ _ A (by fun_prop) hc.continuousOn, ← cfc_const_one ℝ A]
    congr 1; funext t; exact mul_inv_cancel₀ (by positivity)

lemma rs_near {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {s : ℝ} (hs : 0 ≤ s) (x : H) :
    ‖rs A x - (((1 + s ^ 2)⁻¹ : ℝ) : ℂ) • x‖ ≤ (s + 1) * ‖A x - (s : ℂ) • x‖ := by
  have hc := rs_cont
  let k : ℝ → ℝ := fun t => -((1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ * (s + t))
  have hk : Continuous k := by simp only [k]; fun_prop
  have e : rs A - (1 + s ^ 2)⁻¹ • (1 : H →L[ℂ] H) = cfc k A * (A - s • (1 : H →L[ℂ] H)) := by
    rw [rs, ← cfc_shift hA, ← cfc_mul _ _ A hk.continuousOn (by fun_prop)]
    have : (1 + s ^ 2)⁻¹ • (1 : H →L[ℂ] H) = cfc (fun _ : ℝ => (1 + s ^ 2)⁻¹) A := by
      rw [cfc_const _ A, Algebra.algebraMap_eq_smul_one]
    rw [this, ← cfc_sub _ _ A hc.continuousOn (by fun_prop)]
    congr 1; funext t
    simp only [k]
    have h1 : 1 + s ^ 2 ≠ 0 := by positivity
    have h2 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have n : ‖cfc k A‖ ≤ s + 1 := by
    apply norm_cfc_le (by linarith)
    intro t _
    simp only [k]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |s + t| ≤ (s + 1) * (1 + t ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1), mul_nonneg hs (sq_nonneg t)]
    have h2 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
    calc (1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ * |s + t| ≤ 1 * (1 + t ^ 2)⁻¹ * ((s + 1) * (1 + t ^ 2)) := by gcongr
      _ = s + 1 := by field_simp
  have e2 := congrArg (fun S : H →L[ℂ] H => S x) e
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply] at e2
  rw [Complex.coe_smul, Complex.coe_smul, e2]
  exact (cfc k A).le_of_opNorm_le n _

lemma near_scalar {ξ : H} (hξ : ‖ξ‖ = 1) {y : ℕ → H} {c : ℕ → ℂ} {r : ℝ}
    (h1 : Tendsto (fun n => y n - c n • ξ) atTop (𝓝 0)) (h2 : Tendsto (fun n => ‖y n‖) atTop (𝓝 r))
    (h3 : ∀ n, 0 ≤ (c n).re ∧ (c n).im = 0) : Tendsto y atTop (𝓝 ((r : ℂ) • ξ)) := by
  have hc : ∀ n, c n = (((c n).re : ℝ) : ℂ) := fun n => Complex.ext rfl (by simp [(h3 n).2])
  have h4 : Tendsto (fun n => (c n).re) atTop (𝓝 r) := by
    have : Tendsto (fun n => ‖y n‖ - (c n).re) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ (by simpa using h1.norm)
      intro n
      have := abs_norm_sub_norm_le (y n) (c n • ξ)
      rw [norm_smul, hξ, mul_one] at this
      have h5 : ‖c n‖ = (c n).re := by
        rw [hc n, Complex.norm_real, Real.norm_eq_abs]; simp [abs_of_nonneg (h3 n).1]
      rw [h5] at this
      exact this
    have := h2.sub this
    simpa using this
  have h5 : Tendsto (fun n => c n) atTop (𝓝 (r : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto r).comp h4
    refine this.congr fun n => (hc n).symm
  have := h1.add (h5.smul_const ξ)
  simpa using this
end H1
end X413
end PartH

section PartI
open Filter Topology
open scoped InnerProductSpace
namespace X413
section I1
variable {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H}

lemma pi_nonneg {a : M} (ha : 0 ≤ a) : 0 ≤ π a := by
  obtain ⟨d, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha
  rw [map_mul, map_star]; exact star_mul_self_nonneg _

lemma sq_unique {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {x y : A}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x = y * y) : x = y := by
  rw [← CFC.sqrt_mul_self x hx, h, CFC.sqrt_mul_self y hy]

lemma tz_norm {f : ℕ → H} {g : ℕ → ℝ} (h : ∀ n, ‖f n‖ ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := squeeze_zero_norm h hg

/-- one step of the eigen-pair analysis, all data at once -/
lemma step_data {l : ℝ} (l0 : 0 < l) (l2 : l < 2) (hcyc : Dense (Set.range fun a => π a ξ))
    (hl : ∀ ε > 0, ∃ v, ‖v‖ = 1 ∧ ⟪ξ, v⟫_ℂ = 0 ∧ ‖Rop π ξ v - (l : ℂ) • v‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (x a b : M) (T a' b' : H →L[ℂ] H) (v : H), CM π T ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ a' ∧ 0 ≤ b' ∧
      a' ∈ CSA π ∧ b' ∈ CSA π ∧
      a * a = star x * x ∧ b * b = x * star x ∧ a' * a' = star T * T ∧ b' * b' = T * star T ∧
      Commute (π a) (star T) ∧ Commute (π b) T ∧
      ‖v‖ = 1 ∧ ⟪ξ, v⟫_ℂ = 0 ∧ ‖π x ξ - v‖ ≤ ε ∧ ‖π x ξ - T ξ‖ ≤ ε ∧
      ‖π (star x) ξ - (((√((2 - l) / l)) ^ 2 : ℝ) : ℂ) • (star T) ξ‖ ≤ ε ∧
      ‖π a ξ - ((√((2 - l) / l) : ℝ) : ℂ) • b' ξ‖ ^ 2 +
        ((√((2 - l) / l)) ^ 2)⁻¹ * ‖π b ξ - ((√((2 - l) / l) : ℝ) : ℂ) • a' ξ‖ ^ 2 ≤
        ε ^ 2 + ((√((2 - l) / l)) ^ 2)⁻¹ * ε ^ 2 := by
  obtain ⟨x, T, hT, h1, h2, v, hv1, hv2, hv3⟩ := eigpair hcyc l0 l2 hl hε
  obtain ⟨a, ha, ha2, ka⟩ := absE x
  obtain ⟨b, hb, hb2, kb⟩ := absE (star x)
  obtain ⟨a', ha', ha2', ka'⟩ := absE T
  obtain ⟨b', hb', hb2', kb'⟩ := absE (star T)
  rw [star_star] at hb2 hb2'
  rw [star_star] at kb kb'
  have hν : 0 < (2 - l) / l := div_pos (by linarith) l0
  have hs2 : √((2 - l) / l) ^ 2 = (2 - l) / l := Real.sq_sqrt hν.le
  have hTs := CM.star hT
  have mA : a' ∈ CSA π := ⟨(IsSelfAdjoint.of_nonneg ha').star_eq, fun m =>
    (ka' (π m) (Commute.mul_left (hTs m) (hT m))).eq⟩
  have mB : b' ∈ CSA π := ⟨(IsSelfAdjoint.of_nonneg hb').star_eq, fun m =>
    (kb' (π m) (Commute.mul_left (hT m) (hTs m))).eq⟩
  have pa : π a * π a = star (π x) * π x := by rw [← map_mul, ha2, map_mul, map_star]
  have pb : π b * π b = π x * star (π x) := by rw [← map_mul, hb2, map_mul, map_star]
  have pXT : Commute (π x) T := (hT x).symm
  have pXT' : Commute (π x) (star T) := (hTs x).symm
  -- commuting with sqrt inside B(H): use uniqueness
  obtain ⟨A, hA, hA2, kA⟩ := absE (π x)
  obtain ⟨B, hB, hB2, kB⟩ := absE (star (π x))
  rw [star_star] at hB2 kB
  have eA : A = π a := sq_unique hA (pi_nonneg ha) (hA2.trans pa.symm)
  have eB : B = π b := sq_unique hB (pi_nonneg hb) (hB2.trans pb.symm)
  subst eA eB
  refine ⟨x, a, b, T, a', b', v, hT, ha, hb, ha', hb', mA, mB, ha2, hb2, ha2', hb2',
    (hTs a).symm, (hT b).symm, hv1, hv2, hv3, h1, ?_, ?_⟩
  · rw [hs2]; exact h2
  · have := PI_pol ξ pXT pXT' hA hA2 hB hB2 ha' ha2' hb' hb2' kA kB ka' kb' (Real.sqrt_pos.2 hν)
    refine this.trans ?_
    rw [← map_star, hs2]
    gcongr

lemma no_gap (hcyc : Dense (Set.range fun a => π a ξ)) (hξ : ‖ξ‖ = 1) (C : ℝ)
    (hG : ∀ h : M, IsSelfAdjoint h → ∀ T ∈ CSA π,
      ‖π h ξ - ⟪ξ, π h ξ⟫_ℂ • ξ‖ ≤ C * ‖π h ξ - T ξ‖) :
    ∀ v, ⟪ξ, v⟫_ℂ = 0 → Rop π ξ v = (2 : ℂ) • v := by
  rcases dich hcyc hξ with h | ⟨l, l0, l2, hl⟩
  · exact h
  exfalso
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have lε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x a b T a' b' v hT ha hb ha' hb' mA mB ha2 hb2 ha2' hb2' cA cB hv1 hv2 hv3 h1 h2 h3 using
    fun n : ℕ => step_data l0 l2 hcyc hl (hε n)
  have hν : 0 < (2 - l) / l := div_pos (by linarith) l0
  set s := √((2 - l) / l) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 hν
  have sc : (s : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  have hxx : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  have sa : ∀ {S : H →L[ℂ] H}, 0 ≤ S → star S = S := fun hS => (IsSelfAdjoint.of_nonneg hS).star_eq
  -- basic limits
  have t0 : Tendsto (fun n => π (x n) ξ - v n) atTop (𝓝 0) := tz_norm hv3 lε
  have t1 : Tendsto (fun n => π (x n) ξ - T n ξ) atTop (𝓝 0) := tz_norm h1 lε
  have t2 : Tendsto (fun n => π (star (x n)) ξ - ((s ^ 2 : ℝ) : ℂ) • (star (T n)) ξ) atTop (𝓝 0) :=
    tz_norm h2 lε
  have lK : ∀ K : ℝ, Tendsto (fun n : ℕ => √(K * (1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
    intro K
    have : Tendsto (fun n : ℕ => K * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (lε.pow 2).const_mul K
    have h := (Real.continuous_sqrt.tendsto 0).comp this
    rw [Real.sqrt_zero] at h
    exact h
  have t3 : Tendsto (fun n => π (a n) ξ - (s : ℂ) • b' n ξ) atTop (𝓝 0) := by
    refine tz_norm (g := fun n : ℕ => √((1 + (s ^ 2)⁻¹) * (1 / ((n : ℝ) + 1)) ^ 2)) (fun n => ?_) (lK _)
    apply Real.le_sqrt_of_sq_le
    have := h3 n
    have h0 : 0 ≤ (s ^ 2)⁻¹ * ‖π (b n) ξ - (s : ℂ) • a' n ξ‖ ^ 2 := by positivity
    linarith
  have t4 : Tendsto (fun n => π (b n) ξ - (s : ℂ) • a' n ξ) atTop (𝓝 0) := by
    refine tz_norm (g := fun n : ℕ => √((s ^ 2 + 1) * (1 / ((n : ℝ) + 1)) ^ 2)) (fun n => ?_) (lK _)
    apply Real.le_sqrt_of_sq_le
    have := h3 n
    have h0 : 0 ≤ ‖π (a n) ξ - (s : ℂ) • b' n ξ‖ ^ 2 := by positivity
    have h5 : (s ^ 2)⁻¹ * ‖π (b n) ξ - (s : ℂ) • a' n ξ‖ ^ 2 ≤
      (1 / ((n : ℝ) + 1)) ^ 2 + (s ^ 2)⁻¹ * (1 / ((n : ℝ) + 1)) ^ 2 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg s)
    have h7 : s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    rw [mul_add, ← mul_assoc, ← mul_assoc, h7, one_mul, one_mul] at h6
    linarith
  -- gap hypothesis
  have smulC : ∀ {S : H →L[ℂ] H}, S ∈ CSA π → s • S ∈ CSA π := fun h => (CSA π).smul_mem s h
  have gapt : ∀ (h : ℕ → M) (S : ℕ → H →L[ℂ] H), (∀ n, IsSelfAdjoint (h n)) → (∀ n, S n ∈ CSA π) →
      Tendsto (fun n => π (h n) ξ - S n ξ) atTop (𝓝 0) →
      Tendsto (fun n => π (h n) ξ - ⟪ξ, π (h n) ξ⟫_ℂ • ξ) atTop (𝓝 0) := by
    intro h S hh hS ht
    refine tz_norm (fun n => hG (h n) (hh n) (S n) (hS n)) ?_
    simpa using ht.norm.const_mul C
  have t5 := gapt a (fun n => s • b' n) (fun n => IsSelfAdjoint.of_nonneg (ha n)) (fun n => smulC (mB n))
    (by simpa using t3)
  have t6 := gapt b (fun n => s • a' n) (fun n => IsSelfAdjoint.of_nonneg (hb n)) (fun n => smulC (mA n))
    (by simpa using t4)
  -- norms
  have nx : Tendsto (fun n => ‖π (x n) ξ‖) atTop (𝓝 1) := by
    have : Tendsto (fun n => ‖π (x n) ξ‖ - 1) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ (by simpa using t0.norm)
      intro n
      have := abs_norm_sub_norm_le (π (x n) ξ) (v n)
      rwa [hv1] at this
    simpa using this.add_const 1
  have na : ∀ n, ‖π (a n) ξ‖ = ‖π (x n) ξ‖ := fun n => nsq_eq (by
    rw [sa (pi_nonneg (ha n)), ← map_mul, ha2, map_mul, map_star]) ξ
  have nb : ∀ n, ‖π (b n) ξ‖ = ‖π (star (x n)) ξ‖ := fun n => nsq_eq (by
    rw [sa (pi_nonneg (hb n)), ← map_mul, hb2, map_mul, map_star, star_star]) ξ
  have nb' : ∀ n, ‖b' n ξ‖ = ‖(star (T n)) ξ‖ := fun n => nsq_eq (by
    rw [sa (hb' n), hb2', star_star]) ξ
  have posc : ∀ {h : M}, 0 ≤ h → 0 ≤ (⟪ξ, π h ξ⟫_ℂ).re ∧ (⟪ξ, π h ξ⟫_ℂ).im = 0 := by
    intro h hh
    refine ⟨?_, im_sa (IsSelfAdjoint.of_nonneg hh) ξ⟩
    have := pos_re (pi_nonneg (π := π) hh) ξ
    rwa [← inner_conj_symm, Complex.conj_re]
  have l1 : Tendsto (fun n => π (a n) ξ) atTop (𝓝 ξ) := by
    have := near_scalar hξ t5 (by simpa [na] using nx) (fun n => posc (ha n))
    simpa using this
  have l2' : Tendsto (fun n => (s : ℂ) • b' n ξ) atTop (𝓝 ξ) := by simpa using l1.sub t3
  have l3 : Tendsto (fun n => b' n ξ) atTop (𝓝 ((s : ℂ)⁻¹ • ξ)) := by
    have := l2'.const_smul ((s : ℂ)⁻¹)
    refine this.congr fun n => ?_
    rw [smul_smul, inv_mul_cancel₀ sc, one_smul]
  have nTs : Tendsto (fun n => ‖(star (T n)) ξ‖) atTop (𝓝 s⁻¹) := by
    have := l3.norm
    simp only [nb'] at this
    rw [norm_smul, hξ, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s0] at this
    exact this
  have nxs : Tendsto (fun n => ‖π (star (x n)) ξ‖) atTop (𝓝 s) := by
    have h5 : Tendsto (fun n => ‖((s ^ 2 : ℝ) : ℂ) • (star (T n)) ξ‖) atTop (𝓝 s) := by
      have := nTs.const_mul (s ^ 2)
      have e : s ^ 2 * s⁻¹ = s := by field_simp
      rw [e] at this
      refine this.congr fun n => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Tendsto (fun n => ‖π (star (x n)) ξ‖ - ‖((s ^ 2 : ℝ) : ℂ) • (star (T n)) ξ‖) atTop (𝓝 0) := by
      have h6 := t2.norm
      rw [norm_zero] at h6
      refine squeeze_zero_norm (fun n => ?_) h6
      exact abs_norm_sub_norm_le _ _
    simpa using this.add h5
  have l4 : Tendsto (fun n => π (b n) ξ) atTop (𝓝 ((s : ℂ) • ξ)) :=
    near_scalar hξ t6 (by simpa [nb] using nxs) (fun n => posc (hb n))
  have l5 : Tendsto (fun n => a' n ξ) atTop (𝓝 ξ) := by
    have h5 : Tendsto (fun n => (s : ℂ) • a' n ξ) atTop (𝓝 ((s : ℂ) • ξ)) := by simpa using l4.sub t4
    have := h5.const_smul ((s : ℂ)⁻¹)
    simp only [smul_smul, inv_mul_cancel₀ sc, one_smul] at this
    exact this
  -- resolvents
  let Fn := fun n => rs (π (a n))
  let Gn := fun n => rs (π (b n))
  have isa : ∀ n, IsSelfAdjoint (π (a n)) := fun n => IsSelfAdjoint.of_nonneg (pi_nonneg (ha n))
  have isb : ∀ n, IsSelfAdjoint (π (b n)) := fun n => IsSelfAdjoint.of_nonneg (pi_nonneg (hb n))
  have lF : Tendsto (fun n => Fn n ξ) atTop (𝓝 ((((1 + (1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • ξ)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine tz_norm (fun n => rs_near (isa n) zero_le_one ξ) ?_
    have : Tendsto (fun n => π (a n) ξ - ((1 : ℝ) : ℂ) • ξ) atTop (𝓝 0) := by
      simpa using l1.sub_const ξ
    simpa using this.norm.const_mul ((1 : ℝ) + 1)
  have lG : Tendsto (fun n => Gn n ξ) atTop (𝓝 ((((1 + s ^ 2)⁻¹ : ℝ) : ℂ) • ξ)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine tz_norm (fun n => rs_near (isb n) s0.le ξ) ?_
    have : Tendsto (fun n => π (b n) ξ - (s : ℂ) • ξ) atTop (𝓝 0) := by
      simpa using l4.sub_const ((s : ℂ) • ξ)
    simpa using this.norm.const_mul (s + 1)
  have contr : ∀ (S : ℕ → H →L[ℂ] H) (y : ℕ → H) (w z : H), (∀ n u, ‖S n u‖ ≤ ‖u‖) →
      Tendsto y atTop (𝓝 w) → Tendsto (fun n => S n w) atTop (𝓝 z) → Tendsto (fun n => S n (y n)) atTop (𝓝 z) := by
    intro S y w z hS hy hz
    have h5 : Tendsto (fun n => S n (y n - w)) atTop (𝓝 0) :=
      tz_norm (fun n => hS n _) (by simpa using (hy.sub_const w).norm)
    have := h5.add hz
    simpa using this
  have hGX : ∀ n, Gn n * π (x n) = π (x n) * Fn n := by
    intro n
    have h5 := (rs_mul (isa n)).2
    have h6 := (rs_mul (isb n)).1
    have h7 : (1 + π (b n) * π (b n)) * π (x n) = π (x n) * (1 + π (a n) * π (a n)) := by
      rw [← map_mul, ← map_mul, hb2, ha2, map_mul, map_mul]; noncomm_ring
    calc Gn n * π (x n) = Gn n * (π (x n) * (1 + π (a n) * π (a n))) * Fn n := by
          rw [mul_assoc, mul_assoc (π (x n)), h5, mul_one]
      _ = (Gn n * (1 + π (b n) * π (b n))) * π (x n) * Fn n := by rw [← h7]; simp only [mul_assoc]
      _ = _ := by rw [h6, one_mul]
  -- first evaluation
  have nT : Tendsto (fun n => T n ξ - v n) atTop (𝓝 0) := by simpa using t0.sub t1
  have bT : ∀ n, ‖T n ξ‖ ≤ 3 := by
    intro n
    have e : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := by positivity
      linarith
    have h5 : T n ξ = v n + (π (x n) ξ - v n) - (π (x n) ξ - T n ξ) := by abel
    rw [h5]
    refine (norm_sub_le _ _).trans ?_
    have h6 := norm_add_le (v n) (π (x n) ξ - v n)
    linarith [hv1 n, hv3 n, h1 n]
  have E1 : Tendsto (fun n => ⟪Gn n (π (x n) ξ), T n ξ⟫_ℂ) atTop (𝓝 (((1 + s ^ 2)⁻¹ : ℝ) : ℂ)) := by
    have p1 : Tendsto (fun n => ⟪Gn n (π (x n) ξ - T n ξ), T n ξ⟫_ℂ) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => ‖π (x n) ξ - T n ξ‖ * 3) _ (by simpa using t1.norm.mul_const 3)
      intro n
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      · exact rs_norm _
      · exact bT n
    have p2 : Tendsto (fun n => ⟪Gn n (a' n ξ), a' n ξ⟫_ℂ) atTop (𝓝 (((1 + s ^ 2)⁻¹ : ℝ) : ℂ)) := by
      have := (contr Gn (fun n => a' n ξ) ξ _ (fun n u => rs_norm u) l5 lG).inner (𝕜 := ℂ) l5
      rw [inner_smul_left, hxx, mul_one, Complex.conj_ofReal] at this
      exact this
    have p3 := p1.add p2
    rw [zero_add] at p3
    refine p3.congr fun n => ?_
    have cG : Gn n * T n = T n * Gn n := ((cB n).cfc_real _).eq
    have ca' : Gn n * a' n = a' n * Gn n := by
      have : Commute (π (b n)) (a' n) := ((mA n).2 (b n)).symm
      exact (this.cfc_real _).eq
    have q1 : ⟪Gn n (a' n ξ), a' n ξ⟫_ℂ = ⟪Gn n (T n ξ), T n ξ⟫_ℂ := by
      have r1 : Gn n (a' n ξ) = a' n (Gn n ξ) := congrArg (fun S : H →L[ℂ] H => S ξ) ca'
      have r2 : Gn n (T n ξ) = T n (Gn n ξ) := congrArg (fun S : H →L[ℂ] H => S ξ) cG
      have r3 : a' n (a' n ξ) = (star (T n)) (T n ξ) := congrArg (fun S : H →L[ℂ] H => S ξ) (ha2' n)
      rw [r1, r2, star_inner (a' n), sa (ha' n), r3, ← star_inner]
    rw [q1, map_sub, inner_sub_left]; ring
  have E2 : Tendsto (fun n => ⟪Gn n (π (x n) ξ), T n ξ⟫_ℂ) atTop (𝓝 (((1 + (1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
    have p2 : Tendsto (fun n => ⟪Fn n (b' n ξ), ((s ^ 2 : ℝ) : ℂ) • b' n ξ⟫_ℂ) atTop
        (𝓝 (((1 + (1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
      have lF' : Tendsto (fun n => Fn n ((s : ℂ)⁻¹ • ξ)) atTop
          (𝓝 ((s : ℂ)⁻¹ • ((((1 + (1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • ξ))) := by
        simp only [map_smul]; exact lF.const_smul _
      have := (contr Fn (fun n => b' n ξ) _ _ (fun n u => rs_norm u) l3 lF').inner (𝕜 := ℂ)
        (l3.const_smul ((s ^ 2 : ℝ) : ℂ))
      rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hxx, map_inv₀,
        Complex.conj_ofReal, Complex.conj_ofReal] at this
      have e : (s : ℂ)⁻¹ * ((((1 + (1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (((s ^ 2 : ℝ) : ℂ) * ((s : ℂ)⁻¹ * 1))) =
          (((1 + (1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [e] at this
      exact this
    have bTs : ∃ K, ∀ n, ‖(star (T n)) ξ‖ ≤ K := by
      obtain ⟨K, hK⟩ := nTs.bddAbove_range
      exact ⟨K, fun n => hK ⟨n, rfl⟩⟩
    obtain ⟨K, hK⟩ := bTs
    have p1 : Tendsto (fun n => ⟪Fn n ((star (T n)) ξ), π (star (x n)) ξ - ((s ^ 2 : ℝ) : ℂ) • (star (T n)) ξ⟫_ℂ)
        atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => K * ‖π (star (x n)) ξ - ((s ^ 2 : ℝ) : ℂ) • (star (T n)) ξ‖) _
        (by simpa using t2.norm.const_mul K)
      intro n
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      exact (rs_norm _).trans (hK n)
    have p3 := p1.add p2
    rw [zero_add] at p3
    refine p3.congr fun n => ?_
    have cF : Fn n * star (T n) = star (T n) * Fn n := ((cA n).cfc_real _).eq
    have cb' : Fn n * b' n = b' n * Fn n := by
      have : Commute (π (a n)) (b' n) := ((mB n).2 (a n)).symm
      exact (this.cfc_real _).eq
    have r2 : Fn n ((star (T n)) ξ) = (star (T n)) (Fn n ξ) := congrArg (fun S : H →L[ℂ] H => S ξ) cF
    have q1 : ⟪Fn n (b' n ξ), b' n ξ⟫_ℂ = ⟪Fn n ((star (T n)) ξ), (star (T n)) ξ⟫_ℂ := by
      have r1 : Fn n (b' n ξ) = b' n (Fn n ξ) := congrArg (fun S : H →L[ℂ] H => S ξ) cb'
      have r3 : b' n (b' n ξ) = T n ((star (T n)) ξ) := congrArg (fun S : H →L[ℂ] H => S ξ) (hb2' n)
      rw [r1, r2, star_inner (b' n), sa (hb' n), r3, star_inner']
    rw [inner_smul_right, q1, ← inner_smul_right, ← inner_add_right, sub_add_cancel]
    have q2 : Gn n (π (x n) ξ) = π (x n) (Fn n ξ) := congrArg (fun S : H →L[ℂ] H => S ξ) (hGX n)
    have q3 : T n (π (star (x n)) ξ) = π (star (x n)) (T n ξ) :=
      congrArg (fun S : H →L[ℂ] H => S ξ) (hT n (star (x n)))
    rw [q2, r2, star_inner', q3, ← pi_star_inner]
  have es : s = 1 := by
    have h5 := tendsto_nhds_unique E1 E2
    have h6 : (1 + s ^ 2)⁻¹ = (1 + (1 : ℝ) ^ 2)⁻¹ := by exact_mod_cast h5
    have h7 := inv_injective h6
    nlinarith
  -- final contradiction
  have t2' : Tendsto (fun n => π (star (x n)) ξ - (star (T n)) ξ) atTop (𝓝 0) := by
    simpa [es] using t2
  have R1 := gapt (fun n => (realPart (x n) : M)) (fun n => (realPart (T n) : H →L[ℂ] H))
    (fun n => (realPart (x n)).2) (fun n => ⟨(realPart (T n)).2.star_eq, fun m => by
      rw [realPart_apply_coe, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hT n m, CM.star (hT n) m]⟩)
    (by
      have := (t1.add t2').const_smul ((2 : ℝ)⁻¹)
      rw [add_zero, smul_zero] at this
      refine this.congr fun n => ?_
      rw [realPart_apply_coe, realPart_apply_coe, ← Complex.coe_smul (2⁻¹ : ℝ) (x n + star (x n)), map_smul, map_add]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
      rw [Complex.coe_smul, ← smul_sub]; congr 1; abel)
  have R2 := gapt (fun n => (imaginaryPart (x n) : M)) (fun n => (imaginaryPart (T n) : H →L[ℂ] H))
    (fun n => (imaginaryPart (x n)).2) (fun n => ⟨(imaginaryPart (T n)).2.star_eq, fun m => by
      rw [imaginaryPart_apply_coe, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        sub_mul, mul_sub, hT n m, CM.star (hT n) m]⟩)
    (by
      have := ((t1.sub t2').const_smul ((2 : ℝ)⁻¹)).const_smul (-Complex.I)
      rw [sub_zero, smul_zero, smul_zero] at this
      refine this.congr fun n => ?_
      rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, ← Complex.coe_smul (2⁻¹ : ℝ) (x n - star (x n)),
        map_smul, map_smul, map_sub]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
      rw [Complex.coe_smul, ← smul_sub, ← smul_sub]; congr 2; abel)
  have R3 : Tendsto (fun n => π (x n) ξ - ⟪ξ, π (x n) ξ⟫_ℂ • ξ) atTop (𝓝 0) := by
    have := R1.add (R2.const_smul Complex.I)
    rw [smul_zero, add_zero] at this
    refine this.congr fun n => ?_
    have e : π (x n) ξ = π (realPart (x n) : M) ξ + Complex.I • π (imaginaryPart (x n) : M) ξ := by
      conv_lhs => rw [← realPart_add_I_smul_imaginaryPart (x n)]
      simp
    rw [e, inner_add_right, inner_smul_right]; module
  have R4 : Tendsto (fun n => ⟪ξ, π (x n) ξ⟫_ℂ) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := ξ)).inner (𝕜 := ℂ) t0
    rw [inner_zero_right] at this
    refine this.congr fun n => ?_
    rw [inner_sub_right, hv2, sub_zero]
  have R5 : Tendsto (fun n => π (x n) ξ) atTop (𝓝 0) := by
    have := R3.add (R4.smul_const ξ)
    simpa using this
  have := tendsto_nhds_unique R5.norm nx
  simp at this
end I1
end X413
end PartI

section PartJ
open Filter Topology MeasureTheory
namespace X413

lemma median (N : ℕ) (hN : 0 < N) (w s : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ m : ℝ, ∑ i ∈ (Finset.range N).filter (fun i => m < s i), w i ≤ (∑ i ∈ Finset.range N, w i) / 2 ∧
      ∑ i ∈ (Finset.range N).filter (fun i => s i < m), w i ≤ (∑ i ∈ Finset.range N, w i) / 2 := by
  set S := Finset.range N with hS
  set W := ∑ i ∈ S, w i with hW
  have W0 : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  have hne : S.Nonempty := ⟨0, by simp [hS, hN]⟩
  let Q := S.filter (fun j => ∑ i ∈ S.filter (fun i => s j < s i), w i ≤ W / 2)
  have hQ : Q.Nonempty := by
    obtain ⟨j, hj, hm⟩ := S.exists_max_image s hne
    refine ⟨j, Finset.mem_filter.2 ⟨hj, ?_⟩⟩
    rw [Finset.filter_false_of_mem (fun i hi => not_lt.2 (hm i hi))]; simp; positivity
  obtain ⟨j, hj, hm⟩ := Q.exists_min_image s hQ
  have hj' := Finset.mem_filter.1 hj
  refine ⟨s j, hj'.2, ?_⟩
  by_contra hc
  push Not at hc
  have hne2 : (S.filter (fun i => s i < s j)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hc
    linarith
  obtain ⟨k, hk, hkm⟩ := (S.filter (fun i => s i < s j)).exists_max_image s hne2
  have hk' := Finset.mem_filter.1 hk
  have e : S.filter (fun i => s i < s j) = S.filter (fun i => ¬ s k < s i) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hkm i (Finset.mem_filter.2 ⟨h1, h2⟩)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_lt h2 hk'.2⟩
  have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => s k < s i) w
  rw [← e] at h1
  have hkQ : k ∈ Q := Finset.mem_filter.2 ⟨hk'.1, by linarith⟩
  linarith [hm k hkQ, hk'.2]

lemma ind_int (x y : ℝ) : Integrable ((Set.Ico x y).indicator (fun _ => (1 : ℝ))) ∧
    ∫ a, (Set.Ico x y).indicator (fun _ => (1 : ℝ)) a = max (y - x) 0 := by
  constructor
  · rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)
  · rw [integral_indicator measurableSet_Ico]
    simp

lemma sqabs (x y : ℝ) : max (x * |x| - y * |y|) 0 ≤ |x - y| * (|x| + |y|) := by
  apply max_le _ (by positivity)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    calc x * x - y * y = (x - y) * (x + y) := by ring
      _ ≤ |x - y| * (x + y) := by gcongr; exact le_abs_self _
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith)]; nlinarith [mul_nonneg hx (neg_nonneg.2 hy)]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    have : 0 ≤ |x - y| * (-x + y) := mul_nonneg (abs_nonneg _) (by linarith)
    nlinarith [sq_nonneg x, sq_nonneg y]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    calc x * -x - y * -y = (x - y) * (-x + -y) := by ring
      _ ≤ |x - y| * (-x + -y) := by
        gcongr
        · linarith
        · exact le_abs_self _

lemma cheeger (N : ℕ) (W : ℕ → ℕ → ℝ) (s w : ℕ → ℝ) {κ : ℝ} (hκ : 0 < κ) (hW : ∀ i j, 0 ≤ W i j)
    (hsym : ∀ i j, W i j = W j i)
    (hw : ∀ i, w i = ∑ j ∈ Finset.range N, W i j)
    (hcut : ∀ U ⊆ Finset.range N, κ * min (∑ i ∈ U, w i) (∑ i ∈ Finset.range N \ U, w i) ≤
      ∑ i ∈ U, ∑ j ∈ Finset.range N \ U, W i j) :
    ∃ m : ℝ, κ ^ 2 * ∑ i ∈ Finset.range N, w i * (s i - m) ^ 2 ≤
      4 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * (s i - s j) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, by simp⟩
  have w0 : ∀ i, 0 ≤ w i := fun i => by rw [hw]; exact Finset.sum_nonneg fun j _ => hW i j
  obtain ⟨m, hm1, hm2⟩ := median N hN w s w0
  set S := Finset.range N with hS
  refine ⟨m, ?_⟩
  set x : ℕ → ℝ := fun i => s i - m with hx
  set t : ℕ → ℝ := fun i => x i * |x i| with ht
  have tpos : ∀ i, 0 < t i → m < s i := by
    intro i hi
    by_contra h
    push Not at h
    have : x i ≤ 0 := by simp only [hx]; linarith
    have : t i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (abs_nonneg _)
    linarith
  have tneg : ∀ i, t i < 0 → s i < m := by
    intro i hi
    by_contra h
    push Not at h
    have : 0 ≤ x i := by simp only [hx]; linarith
    have : 0 ≤ t i := mul_nonneg this (abs_nonneg _)
    linarith
  -- pointwise inequality
  have pt : ∀ a : ℝ, κ * ∑ i ∈ S, w i * ((Set.Ico 0 (t i)).indicator (fun _ => (1 : ℝ)) a +
      (Set.Ico (t i) 0).indicator (fun _ => (1 : ℝ)) a) ≤
      ∑ i ∈ S, ∑ j ∈ S, W i j * (Set.Ico (t j) (t i)).indicator (fun _ => (1 : ℝ)) a := by
    intro a
    set U := S.filter (fun i => a < t i) with hU
    have hUc : S \ U = S.filter (fun i => ¬ a < t i) := by
      rw [hU]; ext i; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    have r1 : ∑ i ∈ S, ∑ j ∈ S, W i j * (Set.Ico (t j) (t i)).indicator (fun _ => (1 : ℝ)) a =
        ∑ i ∈ U, ∑ j ∈ S \ U, W i j := by
      rw [hU, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hU, hUc, Finset.sum_filter]
      split_ifs with h
      · apply Finset.sum_congr rfl
        intro j _
        by_cases h2 : a < t j
        · simp [Set.indicator, h, h2, not_le.2 h2]
        · simp [Set.indicator, h, not_lt.1 h2, h2]
      · apply Finset.sum_eq_zero
        intro j _
        simp [Set.indicator, h]
    rw [r1]
    refine le_trans ?_ (hcut U (Finset.filter_subset _ _))
    apply mul_le_mul_of_nonneg_left _ hκ.le
    have tot : ∑ i ∈ U, w i + ∑ i ∈ S \ U, w i = ∑ i ∈ S, w i := by
      rw [add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
    rcases le_or_gt 0 a with ha | ha
    · have e1 : ∑ i ∈ S, w i * ((Set.Ico 0 (t i)).indicator (fun _ => (1 : ℝ)) a +
          (Set.Ico (t i) 0).indicator (fun _ => (1 : ℝ)) a) = ∑ i ∈ U, w i := by
        rw [hU, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : a < t i <;> simp [Set.indicator, h, ha, not_lt.2 ha]
      have e2 : ∑ i ∈ U, w i ≤ (∑ i ∈ S, w i) / 2 := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => w0 i) hm1
        intro i hi
        have := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨this.1, tpos i (lt_of_le_of_lt ha this.2)⟩
      rw [e1]
      exact le_min le_rfl (by linarith)
    · have e1 : ∑ i ∈ S, w i * ((Set.Ico 0 (t i)).indicator (fun _ => (1 : ℝ)) a +
          (Set.Ico (t i) 0).indicator (fun _ => (1 : ℝ)) a) = ∑ i ∈ S \ U, w i := by
        rw [hUc, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : a < t i
        · simp [Set.indicator, h, not_le.2 ha, not_le.2 h]
        · simp [Set.indicator, h, not_le.2 ha, not_lt.1 h, ha]
      have e2 : ∑ i ∈ S \ U, w i ≤ (∑ i ∈ S, w i) / 2 := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => w0 i) hm2
        intro i hi
        rw [hUc] at hi
        have := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨this.1, tneg i (lt_of_le_of_lt (not_lt.1 this.2) ha)⟩
      rw [e1]
      exact le_min (by linarith) le_rfl
  -- integrate
  have I1 : ∀ i, Integrable (fun a => w i * ((Set.Ico 0 (t i)).indicator (fun _ => (1 : ℝ)) a +
      (Set.Ico (t i) 0).indicator (fun _ => (1 : ℝ)) a)) := fun i =>
    ((ind_int _ _).1.add (ind_int _ _).1).const_mul _
  have I2 : ∀ i j, Integrable (fun a => W i j * (Set.Ico (t j) (t i)).indicator (fun _ => (1 : ℝ)) a) :=
    fun i j => (ind_int _ _).1.const_mul _
  have key := integral_mono (μ := volume) ((integrable_finset_sum S fun i _ => I1 i).const_mul κ)
    (integrable_finset_sum S fun i _ => integrable_finset_sum S fun j _ => I2 i j) pt
  rw [integral_const_mul, integral_finset_sum S fun i _ => I1 i,
    integral_finset_sum S fun i _ => integrable_finset_sum S fun j _ => I2 i j] at key
  have K1 : ∀ i, ∫ a, w i * ((Set.Ico 0 (t i)).indicator (fun _ => (1 : ℝ)) a +
      (Set.Ico (t i) 0).indicator (fun _ => (1 : ℝ)) a) = w i * x i ^ 2 := by
    intro i
    rw [integral_const_mul, integral_add (ind_int _ _).1 (ind_int _ _).1, (ind_int _ _).2, (ind_int _ _).2]
    congr 1
    have : max (t i - 0) 0 + max (0 - t i) 0 = |t i| := by
      rcases le_total 0 (t i) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos h]; ring
    rw [this, ht]; simp only
    rw [abs_mul, abs_abs, ← sq, sq_abs]
  have K2 : ∀ i, ∫ a, ∑ j ∈ S, W i j * (Set.Ico (t j) (t i)).indicator (fun _ => (1 : ℝ)) a =
      ∑ j ∈ S, W i j * max (t i - t j) 0 := by
    intro i
    rw [integral_finset_sum S fun j _ => I2 i j]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, (ind_int _ _).2]
  simp only [K1, K2] at key
  set V := ∑ i ∈ S, w i * x i ^ 2 with hV
  set E := ∑ i ∈ S, ∑ j ∈ S, W i j * (s i - s j) ^ 2 with hE
  have b1 : ∑ i ∈ S, ∑ j ∈ S, W i j * max (t i - t j) 0 ≤
      ∑ i ∈ S, ∑ j ∈ S, W i j * (2 / κ * (s i - s j) ^ 2 + κ / 4 * (x i ^ 2 + x j ^ 2)) := by
    gcongr with i _ j _
    · exact hW i j
    · refine (sqabs (x i) (x j)).trans ?_
      have e : x i - x j = s i - s j := by simp only [hx]; ring
      rw [e, ← sq_abs (s i - s j), ← sq_abs (x i), ← sq_abs (x j)]
      set d := |s i - s j|
      set p := |x i|
      set q := |x j|
      have h1 : 0 ≤ (2 * d / κ - (p + q) / 2) ^ 2 := sq_nonneg _
      have h2 : 2 / κ * d ^ 2 + κ / 4 * (p ^ 2 + q ^ 2) - d * (p + q) =
        κ / 2 * (2 * d / κ - (p + q) / 2) ^ 2 + κ / 8 * (p - q) ^ 2 := by field_simp; ring
      nlinarith [mul_nonneg (by positivity : 0 ≤ κ / 2) h1, mul_nonneg (by positivity : 0 ≤ κ / 8) (sq_nonneg (p - q))]
  have b2 : ∑ i ∈ S, ∑ j ∈ S, W i j * (2 / κ * (s i - s j) ^ 2 + κ / 4 * (x i ^ 2 + x j ^ 2)) =
      2 / κ * E + κ / 2 * V := by
    have c1 : ∑ i ∈ S, ∑ j ∈ S, W i j * x i ^ 2 = V := by
      rw [hV]; exact Finset.sum_congr rfl fun i _ => by rw [hw, Finset.sum_mul]
    have c2 : ∑ i ∈ S, ∑ j ∈ S, W i j * x j ^ 2 = V := by
      rw [Finset.sum_comm, ← c1]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
    have : ∑ i ∈ S, ∑ j ∈ S, W i j * (2 / κ * (s i - s j) ^ 2 + κ / 4 * (x i ^ 2 + x j ^ 2)) =
      2 / κ * E + κ / 4 * (∑ i ∈ S, ∑ j ∈ S, W i j * x i ^ 2) + κ / 4 * (∑ i ∈ S, ∑ j ∈ S, W i j * x j ^ 2) := by
      rw [hE]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, c1, c2]; ring
  have f : κ * V ≤ 2 / κ * E + κ / 2 * V := by rw [← b2]; exact key.trans b1
  have f2 := mul_le_mul_of_nonneg_left f hκ.le
  have f3 : κ * (2 / κ * E + κ / 2 * V) = 2 * E + κ ^ 2 / 2 * V := by field_simp
  rw [f3] at f2
  nlinarith

end X413
end PartJ

section PartK
open Filter Topology
open scoped InnerProductSpace
namespace X413
section K
variable {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H}

variable (π ξ) in
noncomputable def QQ : H →L[ℝ] H := (KC π ξ).starProjection

lemma QQ_mem (v : H) : QQ π ξ v ∈ KC π ξ := Submodule.starProjection_apply_mem _ _
lemma QQ_orth (v : H) {k : H} (hk : k ∈ KC π ξ) : ⟪v - QQ π ξ v, k⟫_ℝ = 0 :=
  Submodule.starProjection_inner_eq_zero (K := KC π ξ) v k hk
lemma QQ_inner (v : H) {k : H} (hk : k ∈ KC π ξ) : ⟪QQ π ξ v, k⟫_ℝ = ⟪v, k⟫_ℝ := by
  have := QQ_orth (π := π) (ξ := ξ) v hk
  rw [inner_sub_left] at this; linarith
lemma QQ_xi : QQ π ξ ξ = ξ := by
  apply Submodule.starProjection_eq_self_iff.2
  have : (1 : H →L[ℂ] H) ∈ CSA π := ⟨star_one _, fun a => by simp⟩
  simpa using KC_mem (ξ := ξ) this

lemma rinner (x y : H) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := real_inner_eq_re_inner ℂ x y

lemma pos_rinner {S : H →L[ℂ] H} (hS : 0 ≤ S) (x : H) : 0 ≤ ⟪S x, x⟫_ℝ := by
  rw [rinner]; exact pos_re hS x

lemma sa_rinner {S : H →L[ℂ] H} (hS : star S = S) (x y : H) : ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ := by
  rw [rinner, rinner, star_inner, hS]

lemma cone {a : M} (h0 : 0 ≤ a) (h1 : a ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ∈ CSA π, 0 ≤ T ∧ T ≤ 1 ∧ ‖T ξ - QQ π ξ (π a ξ)‖ < ε := by
  let D0 : Set H := {y | ∃ T ∈ CSA π, 0 ≤ T ∧ T ≤ 1 ∧ T ξ = y}
  have hD0 : Convex ℝ D0 := by
    rintro _ ⟨T, hT, hT0, hT1, rfl⟩ _ ⟨S, hS, hS0, hS1, rfl⟩ s t hs ht hst
    refine ⟨s • T + t • S, (CSA π).add_mem ((CSA π).smul_mem _ hT) ((CSA π).smul_mem _ hS),
      add_nonneg (smul_nonneg hs hT0) (smul_nonneg ht hS0), ?_, by simp⟩
    calc s • T + t • S ≤ s • (1 : H →L[ℂ] H) + t • (1 : H →L[ℂ] H) :=
          add_le_add (smul_le_smul_of_nonneg_left hT1 hs) (smul_le_smul_of_nonneg_left hS1 ht)
      _ = 1 := by rw [← add_smul, hst, one_smul]
  have hne : (closure D0).Nonempty := ⟨0, subset_closure ⟨0, (CSA π).zero_mem, le_rfl, zero_le_one, by simp⟩⟩
  set η := QQ π ξ (π a ξ) with hη
  obtain ⟨d, hd, hdm⟩ := exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete hD0.closure η
  rw [norm_eq_iInf_iff_real_inner_le_zero hD0.closure hd] at hdm
  have hsub : closure D0 ⊆ KC π ξ := by
    apply closure_minimal
    · rintro _ ⟨T, hT, -, -, rfl⟩; exact KC_mem hT
    · exact Submodule.isClosed_topologicalClosure _
  set ζ := η - d with hζ
  have hζm : ζ ∈ KC π ξ := (KC π ξ).sub_mem (QQ_mem _) (hsub hd)
  have A0 : 0 ≤ π a := pi_nonneg h0
  have A1 : π a ≤ 1 := by
    have := pi_nonneg (π := π) (sub_nonneg.2 h1)
    rwa [map_sub, map_one, sub_nonneg] at this
  have key : ∀ δ : ℝ, 0 < δ → ‖ζ‖ ^ 2 ≤ δ * (‖ξ‖ ^ 2 + 2 * ‖ξ‖) := by
    intro δ hδ
    obtain ⟨Y, hY, hYn⟩ := KC_approx hζm hδ
    have Ysa : IsSelfAdjoint Y := hY.1
    let g : ℝ → ℝ := fun t => max 0 (min 1 (t / δ))
    have hg : Continuous g := by simp only [g]; fun_prop
    set W := cfc g Y with hW
    have W0 : 0 ≤ W := cfc_nonneg fun t _ => le_max_left _ _
    have W1 : W ≤ 1 := cfc_le_one _ _ fun t _ => max_le zero_le_one (min_le_left _ _)
    have cY : ∀ m, Commute Y (π m) := fun m => hY.2 m
    have hWC : W ∈ CSA π := ⟨(IsSelfAdjoint.of_nonneg W0).star_eq, fun m => ((cY m).cfc_real g).eq⟩
    have i1 := hdm (W ξ) (subset_closure ⟨W, hWC, W0, W1, rfl⟩)
    have i2 : ⟪ζ, η⟫_ℝ = ⟪ζ, π a ξ⟫_ℝ := by
      rw [real_inner_comm, hη, QQ_inner _ hζm, real_inner_comm]
    have i3 : ‖ζ‖ ^ 2 ≤ ⟪ζ, π a ξ - W ξ⟫_ℝ := by
      have : ‖ζ‖ ^ 2 = ⟪ζ, η⟫_ℝ - ⟪ζ, d⟫_ℝ := by rw [← inner_sub_right, ← hζ, real_inner_self_eq_norm_sq]
      rw [inner_sub_right] at i1 ⊢
      linarith
    set Yp := cfc (fun t : ℝ => max t 0) Y with hYp
    set Ym := cfc (fun t : ℝ => max (-t) 0) Y with hYm
    have Yp0 : 0 ≤ Yp := cfc_nonneg fun t _ => le_max_right _ _
    have Ym0 : 0 ≤ Ym := cfc_nonneg fun t _ => le_max_right _ _
    have eY : Y = Yp - Ym := by
      rw [hYp, hYm, ← cfc_sub _ _ Y (by fun_prop) (by fun_prop)]
      conv_lhs => rw [← cfc_id' ℝ Y]
      congr 1; funext t
      rcases le_total 0 t with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have p1 : 0 ≤ (1 - π a) * Yp := Commute.mul_nonneg (sub_nonneg.2 A1) Yp0
      ((Commute.one_left _).sub_left ((cY a).cfc_real _).symm)
    have p2 : 0 ≤ π a * Ym := Commute.mul_nonneg A0 Ym0 ((cY a).cfc_real _).symm
    have p3 : 0 ≤ W * Y - Yp + δ • (1 : H →L[ℂ] H) := by
      have : W * Y - Yp + δ • (1 : H →L[ℂ] H) = cfc (fun t => g t * t - max t 0 + δ) Y := by
        rw [cfc_add Y (fun t => g t * t - max t 0) (fun _ => δ) (by fun_prop) (by fun_prop),
          cfc_sub (fun t => g t * t) (fun t => max t 0) Y (by fun_prop) (by fun_prop),
          cfc_mul g (fun t => t) Y (by fun_prop) (by fun_prop), cfc_id' ℝ Y, cfc_const δ Y,
          Algebra.algebraMap_eq_smul_one]
      rw [this]
      apply cfc_nonneg
      intro t _
      simp only [g]
      rcases le_total t 0 with h | h
      · have : t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hδ.le
        rw [max_eq_right h, max_eq_left ((min_le_right _ _).trans this)]; linarith
      · rcases le_total 1 (t / δ) with h2 | h2
        · rw [min_eq_left h2, max_eq_right zero_le_one, max_eq_left h]; linarith
        · have h3 : t ≤ δ := by rwa [div_le_one hδ] at h2
          have h4 : 0 ≤ max 0 (min 1 (t / δ)) * t := mul_nonneg (le_max_left _ _) h
          rw [max_eq_left h]; linarith
    have p4 : 0 ≤ δ • (1 : H →L[ℂ] H) - (π a * Y - W * Y) := by
      have : δ • (1 : H →L[ℂ] H) - (π a * Y - W * Y) =
          (1 - π a) * Yp + π a * Ym + (W * Y - Yp + δ • (1 : H →L[ℂ] H)) := by
        nth_rw 1 [eY]; noncomm_ring
      rw [this]; exact add_nonneg (add_nonneg p1 p2) p3
    have p5 := pos_rinner p4 ξ
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at p5
    rw [sa_rinner (IsSelfAdjoint.of_nonneg A0).star_eq, sa_rinner (IsSelfAdjoint.of_nonneg W0).star_eq] at p5
    have i4 : ⟪Y ξ, π a ξ - W ξ⟫_ℝ ≤ δ * ‖ξ‖ ^ 2 := by rw [inner_sub_right]; linarith
    have n1 : ‖π a ξ - W ξ‖ ≤ 2 * ‖ξ‖ := by
      have q1 : ‖π a‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ A0).2 A1
      have q2 : ‖W‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ W0).2 W1
      refine (norm_sub_le _ _).trans ?_
      have := (π a).le_of_opNorm_le q1 ξ
      have := W.le_of_opNorm_le q2 ξ
      linarith
    have i5 : ⟪ζ - Y ξ, π a ξ - W ξ⟫_ℝ ≤ δ * (2 * ‖ξ‖) := by
      refine (real_inner_le_norm _ _).trans ?_
      gcongr
      rw [norm_sub_rev]; exact hYn.le
    rw [inner_sub_left] at i5
    linarith
  have hz : ‖ζ‖ ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have K : 0 < ‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 1 := by positivity
    have := key (‖ζ‖ ^ 2 / (2 * (‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 1))) (by positivity)
    have h5 : ‖ζ‖ ^ 2 / (2 * (‖ξ‖ ^ 2 + 2 * ‖ξ‖ + 1)) * (‖ξ‖ ^ 2 + 2 * ‖ξ‖) ≤ ‖ζ‖ ^ 2 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg ξ]
    linarith
  have hz2 : ζ = 0 := by
    have : ‖ζ‖ = 0 := by nlinarith [norm_nonneg ζ]
    simpa using this
  have hed : η = d := sub_eq_zero.1 hz2
  rw [← hed, Metric.mem_closure_iff] at hd
  obtain ⟨_, ⟨T, hT, hT0, hT1, rfl⟩, hdist⟩ := hd ε hε
  exact ⟨T, hT, hT0, hT1, by rw [dist_comm, dist_eq_norm] at hdist; exact hdist⟩

variable (π ξ) in
noncomputable def La : M →ₗ[ℝ] H := (QQ π ξ : H →ₗ[ℝ] H) ∘ₗ evM π ξ

lemma La_apply (a : M) : La π ξ a = QQ π ξ (π a ξ) := rfl
lemma La_one : La π ξ 1 = ξ := by rw [La_apply]; simp [QQ_xi]
lemma La_inner (a b : M) : ⟪La π ξ a, La π ξ b⟫_ℝ = ⟪π a ξ, La π ξ b⟫_ℝ := QQ_inner _ (QQ_mem _)
lemma La_xi (a : M) : ⟪La π ξ a, ξ⟫_ℝ = ⟪π a ξ, ξ⟫_ℝ := by
  have := La_inner (π := π) (ξ := ξ) a 1
  rwa [La_one] at this

lemma proj_01 {p : M} (hp : IsStarProjection p) : 0 ≤ p ∧ p ≤ 1 := by
  have h : ∀ {q : M}, IsStarProjection q → 0 ≤ q := fun {q} hq => by
    have := star_mul_self_nonneg q
    rwa [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] at this
  exact ⟨h hp, sub_nonneg.1 (h hp.one_sub)⟩

lemma La_nonneg {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    0 ≤ ⟪La π ξ p, La π ξ q⟫_ℝ := by
  rw [La_inner]
  by_contra hc
  push Not at hc
  set c := ⟪π p ξ, La π ξ q⟫_ℝ with hcdef
  obtain ⟨T, hT, hT0, -, hTn⟩ := cone (π := π) (ξ := ξ) (proj_01 hq).1 (proj_01 hq).2
    (ε := -c / (‖π p ξ‖ + 1)) (div_pos (by linarith) (by positivity))
  have h1 : 0 ≤ ⟪π p ξ, T ξ⟫_ℝ := by
    have : 0 ≤ T * π p := Commute.mul_nonneg hT0 (pi_nonneg (proj_01 hp).1) (hT.2 p)
    have := pos_rinner this ξ
    rwa [ContinuousLinearMap.mul_apply, sa_rinner hT.1] at this
  have h2 : ⟪π p ξ, T ξ - La π ξ q⟫_ℝ < -c := by
    refine lt_of_le_of_lt (real_inner_le_norm _ _) ?_
    have h3 : ‖π p ξ‖ * ‖T ξ - La π ξ q‖ ≤ ‖π p ξ‖ * (-c / (‖π p ξ‖ + 1)) := by
      gcongr; exact hTn.le
    refine lt_of_le_of_lt h3 ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (π p ξ)]
  rw [inner_sub_right] at h2
  linarith

end K
end X413
end PartK

section PartL
open Filter Topology
open scoped InnerProductSpace
namespace X413
section L
variable {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H}

lemma proj_sum {p : ℕ → M} (hp : ∀ i, IsStarProjection (p i)) (ho : ∀ i j, i ≠ j → p i * p j = 0)
    (U : Finset ℕ) : IsStarProjection (∑ i ∈ U, p i) := by
  constructor
  · show (∑ i ∈ U, p i) * (∑ i ∈ U, p i) = ∑ i ∈ U, p i
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => ho i j (Ne.symm hj)), (hp i).isIdempotentElem.eq]
  · show star (∑ i ∈ U, p i) = _
    rw [star_sum]; exact Finset.sum_congr rfl fun i _ => (hp i).isSelfAdjoint.star_eq

lemma proj_rinner {p : M} (hp : IsStarProjection p) (x : H) : ⟪π p x, x⟫_ℝ = ‖π p x‖ ^ 2 := by
  have h1 : star (π p) = π p := by rw [← map_star, hp.isSelfAdjoint.star_eq]
  have h2 : π p x = π p (π p x) := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, hp.isIdempotentElem.eq]
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 1 [h2]
  rw [sa_rinner h1]

lemma level0 (hF : PD F) {g : M} (hg : IsStarProjection g) (hgξ : π g ξ = ξ) (hξ : ‖ξ‖ = 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hyp : ∀ p : M, IsStarProjection p → p * g = p →
      κ * min ⟪La π ξ p, ξ⟫_ℝ ⟪La π ξ (1 - p), ξ⟫_ℝ ≤ ⟪La π ξ p, La π ξ (1 - p)⟫_ℝ)
    {h : M} (hh : IsSelfAdjoint h) (hhg : h * g = h) {k : H} (hk : k ∈ KC π ξ) :
    κ * ‖π h ξ - ⟪ξ, π h ξ⟫_ℂ • ξ‖ ≤ 3 * ‖π h ξ - k‖ := by
  have hyp' : ∀ p : M, IsStarProjection p → (p * (1 - g) = 0 ∨ (1 - p) * (1 - g) = 0) →
      κ * min ⟪La π ξ p, ξ⟫_ℝ ⟪La π ξ (1 - p), ξ⟫_ℝ ≤ ⟪La π ξ p, La π ξ (1 - p)⟫_ℝ := by
    intro p hp h
    rcases h with h | h
    · refine hyp p hp ?_
      rw [mul_sub, mul_one, sub_eq_zero] at h; exact h.symm
    · have := hyp (1 - p) hp.one_sub (by rw [mul_sub, mul_one, sub_eq_zero] at h; exact h.symm)
      rw [sub_sub_cancel] at this
      rwa [min_comm, real_inner_comm (La π ξ p) (La π ξ (1 - p))] at this
  have hproj : ∀ (y : H) (c : ℂ), ‖y - ⟪ξ, y⟫_ℂ • ξ‖ ≤ ‖y - c • ξ‖ := by
    intro y c
    have hxx : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
    have e : y - c • ξ = (y - ⟪ξ, y⟫_ℂ • ξ) + (⟪ξ, y⟫_ℂ - c) • ξ := by module
    have o : ⟪y - ⟪ξ, y⟫_ℂ • ξ, (⟪ξ, y⟫_ℂ - c) • ξ⟫_ℂ = 0 := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, hxx, inner_conj_symm]; simp
    have := @norm_add_sq ℂ H _ _ _ (y - ⟪ξ, y⟫_ℂ • ξ) ((⟪ξ, y⟫_ℂ - c) • ξ)
    rw [← e, o] at this
    simp only [map_zero, mul_zero, add_zero] at this
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [this]; nlinarith [sq_nonneg ‖(⟪ξ, y⟫_ℂ - c) • ξ‖])
  have key_est : ∀ δ : ℝ, 0 < δ → κ * ‖π h ξ - ⟪ξ, π h ξ⟫_ℂ • ξ‖ ≤ 3 * ‖π h ξ - k‖ + (κ + 3) * δ := by
    intro δ hδ
    obtain ⟨N, p, s, i0, hp, ho, h1, hn, hz⟩ := hF.partition hh hδ
    set hd := ∑ i ∈ Finset.range N, s i • p i with hhd
    have hz' : ∀ i, i ≠ i0 → p i * (1 - g) = 0 := hz (1 - g) (by rw [mul_sub, mul_one, hhg, sub_self])
    let W : ℕ → ℕ → ℝ := fun i j => ⟪La π ξ (p i), La π ξ (p j)⟫_ℝ
    let w : ℕ → ℝ := fun i => ⟪La π ξ (p i), ξ⟫_ℝ
    have hcsum : ∀ (U : Finset ℕ) (c : ℕ → ℝ), La π ξ (∑ i ∈ U, c i • p i) = ∑ i ∈ U, c i • La π ξ (p i) := by
      intro U c; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    have hwW : ∀ i, w i = ∑ j ∈ Finset.range N, W i j := by
      intro i
      simp only [w, W]
      rw [← inner_sum, ← map_sum, h1, La_one]
    have hwn : ∀ i, w i = ‖π (p i) ξ‖ ^ 2 := by
      intro i; simp only [w]; rw [La_xi, proj_rinner (hp i)]
    have hcut : ∀ U ⊆ Finset.range N, κ * min (∑ i ∈ U, w i) (∑ i ∈ Finset.range N \ U, w i) ≤
        ∑ i ∈ U, ∑ j ∈ Finset.range N \ U, W i j := by
      intro U hU
      have e0 : 1 - ∑ i ∈ U, p i = ∑ i ∈ Finset.range N \ U, p i := by
        rw [← h1, ← Finset.sum_sdiff hU]; abel
      have e1 : ∑ i ∈ U, w i = ⟪La π ξ (∑ i ∈ U, p i), ξ⟫_ℝ := by rw [map_sum, sum_inner]
      have e2 : ∑ i ∈ Finset.range N \ U, w i = ⟪La π ξ (1 - ∑ i ∈ U, p i), ξ⟫_ℝ := by
        rw [e0, map_sum, sum_inner]
      have e3 : ∑ i ∈ U, ∑ j ∈ Finset.range N \ U, W i j =
          ⟪La π ξ (∑ i ∈ U, p i), La π ξ (1 - ∑ i ∈ U, p i)⟫_ℝ := by
        rw [e0, map_sum, map_sum, sum_inner]
        exact Finset.sum_congr rfl fun i _ => (inner_sum _ _ _).symm
      rw [e1, e2, e3]
      apply hyp' _ (proj_sum hp ho U)
      by_cases hi : i0 ∈ U
      · right
        rw [e0, Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro i hi'
        apply hz'
        rintro rfl
        exact (Finset.mem_sdiff.1 hi').2 hi
      · left
        rw [Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro i hi'
        apply hz'
        rintro rfl
        exact hi hi'
    obtain ⟨m, hm⟩ := cheeger N W s w hκ (fun i j => La_nonneg (hp i) (hp j))
      (fun i j => real_inner_comm _ _) hwW hcut
    have hnorm : ∀ c : ℕ → ℝ, ‖π (∑ i ∈ Finset.range N, c i • p i) ξ‖ ^ 2 = ∑ i ∈ Finset.range N, w i * c i ^ 2 := by
      intro c
      have e1 : π (∑ i ∈ Finset.range N, c i • p i) ξ = ∑ i ∈ Finset.range N, c i • π (p i) ξ := by
        have := map_sum (evM π ξ) (fun i => c i • p i) (Finset.range N)
        simp only [map_smul] at this
        exact this
      rw [e1, ← real_inner_self_eq_norm_sq, sum_inner]
      apply Finset.sum_congr rfl
      intro i hi
      rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hwn]; ring
      · intro j _ hj
        rw [real_inner_smul_left, real_inner_smul_right]
        have : ⟪π (p i) ξ, π (p j) ξ⟫_ℝ = 0 := by
          have h1 : star (π (p i)) = π (p i) := by rw [← map_star, (hp i).isSelfAdjoint.star_eq]
          rw [sa_rinner h1, ← ContinuousLinearMap.mul_apply, ← map_mul, ho i j (Ne.symm hj)]; simp
        rw [this]; ring
    have n1 : ∑ i ∈ Finset.range N, w i * (s i - m) ^ 2 = ‖π hd ξ - (m : ℂ) • ξ‖ ^ 2 := by
      rw [← hnorm]
      congr 2
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← Finset.smul_sum, h1, ← hhd, map_sub, ContinuousLinearMap.sub_apply]
      congr 1
      have : m • (1 : M) = (m : ℂ) • (1 : M) := by simp
      rw [this, map_smul, map_one]; rfl
    have n2 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * (s i - s j) ^ 2 =
        2 * ‖π hd ξ - QQ π ξ (π hd ξ)‖ ^ 2 := by
      have a1 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * s i ^ 2 = ‖π hd ξ‖ ^ 2 := by
        rw [hnorm]; exact Finset.sum_congr rfl fun i _ => by rw [hwW, Finset.sum_mul]
      have a2 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * s j ^ 2 = ‖π hd ξ‖ ^ 2 := by
        rw [Finset.sum_comm, ← a1]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp only [W]; rw [real_inner_comm]
      have a3 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * (s i * s j) = ‖QQ π ξ (π hd ξ)‖ ^ 2 := by
        rw [← La_apply, ← real_inner_self_eq_norm_sq, hhd, hcsum, sum_inner]
        apply Finset.sum_congr rfl
        intro i _
        rw [inner_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_left, real_inner_smul_right]; simp only [W]; ring
      have a4 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * (s i - s j) ^ 2 =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * s i ^ 2 +
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * s j ^ 2 -
          2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, W i j * (s i * s j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have a5 : ⟪π hd ξ, QQ π ξ (π hd ξ)⟫_ℝ = ‖QQ π ξ (π hd ξ)‖ ^ 2 := by
        rw [← QQ_inner _ (QQ_mem _), real_inner_self_eq_norm_sq]
      rw [a4, a1, a2, a3, norm_sub_sq_real, a5]; ring
    have n3 : ‖π hd ξ - QQ π ξ (π hd ξ)‖ ≤ ‖π hd ξ - k‖ := by
      have o : ⟪π hd ξ - QQ π ξ (π hd ξ), QQ π ξ (π hd ξ) - k⟫_ℝ = 0 :=
        QQ_orth _ ((KC π ξ).sub_mem (QQ_mem _) hk)
      have := norm_add_sq_real (π hd ξ - QQ π ξ (π hd ξ)) (QQ π ξ (π hd ξ) - k)
      rw [o, sub_add_sub_cancel] at this
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [this]; nlinarith [sq_nonneg ‖QQ π ξ (π hd ξ) - k‖])
    rw [n1, n2] at hm
    have n4 : κ * ‖π hd ξ - (m : ℂ) • ξ‖ ≤ 3 * ‖π hd ξ - QQ π ξ (π hd ξ)‖ := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      nlinarith [sq_nonneg ‖π hd ξ - QQ π ξ (π hd ξ)‖]
    have n5 : ‖π h ξ - π hd ξ‖ ≤ δ := by
      have : π h ξ - π hd ξ = π (h - hd) ξ := by rw [map_sub]; rfl
      rw [this]
      refine ((π (h - hd)).le_opNorm ξ).trans ?_
      rw [hξ, mul_one]
      exact (NonUnitalStarAlgHom.norm_apply_le π _).trans hn
    calc κ * ‖π h ξ - ⟪ξ, π h ξ⟫_ℂ • ξ‖ ≤ κ * ‖π h ξ - (m : ℂ) • ξ‖ := by gcongr; exact hproj _ _
      _ ≤ κ * (‖π h ξ - π hd ξ‖ + ‖π hd ξ - (m : ℂ) • ξ‖) := by
        gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ κ * δ + 3 * ‖π hd ξ - k‖ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left n5 hκ.le) (n4.trans (mul_le_mul_of_nonneg_left n3 (by norm_num)))
      _ ≤ κ * δ + 3 * (‖π hd ξ - π h ξ‖ + ‖π h ξ - k‖) := by
        gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [norm_sub_rev (π hd ξ)]; linarith
  by_contra hc
  push Not at hc
  have := key_est ((κ * ‖π h ξ - ⟪ξ, π h ξ⟫_ℂ • ξ‖ - 3 * ‖π h ξ - k‖) / (2 * (κ + 3)))
    (div_pos (by linarith) (by positivity))
  have e : (κ + 3) * ((κ * ‖π h ξ - ⟪ξ, π h ξ⟫_ℂ • ξ‖ - 3 * ‖π h ξ - k‖) / (2 * (κ + 3))) =
    (κ * ‖π h ξ - ⟪ξ, π h ξ⟫_ℂ • ξ‖ - 3 * ‖π h ξ - k‖) / 2 := by field_simp
  rw [e] at this
  linarith

lemma level (hF : PD F) {g : M} (hg : IsStarProjection g) (hgξ : π g ξ = ξ) (hξ : ‖ξ‖ = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκ3 : κ ≤ 3)
    (hyp : ∀ p : M, IsStarProjection p → p * g = p →
      κ * min ⟪La π ξ p, ξ⟫_ℝ ⟪La π ξ (1 - p), ξ⟫_ℝ ≤ ⟪La π ξ p, La π ξ (1 - p)⟫_ℝ)
    {h : M} (hh : IsSelfAdjoint h) {T : H →L[ℂ] H} (hT : T ∈ CSA π) :
    κ * ‖π h ξ - ⟪ξ, π h ξ⟫_ℂ • ξ‖ ≤ 3 * ‖π h ξ - T ξ‖ := by
  have gg := hg.isIdempotentElem.eq
  have gs := hg.isSelfAdjoint.star_eq
  have h1 : IsSelfAdjoint (g * h * g) := by
    show star (g * h * g) = _
    rw [star_mul, star_mul, gs, hh.star_eq, mul_assoc]
  have h2 := level0 hF hg hgξ hξ hκ hyp h1 (by rw [mul_assoc, gg]) (KC_mem hT)
  have e1 : π (g * h * g) ξ = π g (π h ξ) := by
    rw [map_mul, map_mul, ContinuousLinearMap.mul_apply, hgξ]; rfl
  set y := π h ξ with hy
  have Gs : star (π g) = π g := by rw [← map_star, gs]
  have e2 : ⟪ξ, π g y⟫_ℂ = ⟪ξ, y⟫_ℂ := by
    rw [← Gs, ← star_inner, hgξ]
  rw [e1, e2] at h2
  have GG : ∀ v, π g (π g v) = π g v := fun v => by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, gg]
  have pyth : ∀ z, π g z = z → ‖y - z‖ ^ 2 = ‖π g y - z‖ ^ 2 + ‖y - π g y‖ ^ 2 := by
    intro z hz
    have o : ⟪π g y - z, y - π g y⟫_ℝ = 0 := by
      have : π g y - z = π g (y - z) := by rw [map_sub, hz]
      rw [this, sa_rinner Gs, map_sub, GG, sub_self, inner_zero_right]
    have := norm_add_sq_real (π g y - z) (y - π g y)
    have e : π g y - z + (y - π g y) = y - z := by abel
    rw [o, e] at this; linarith
  have p1 := pyth (⟪ξ, y⟫_ℂ • ξ) (by rw [map_smul, hgξ])
  have p2 := pyth (T ξ) (by
    have := congrArg (fun S : H →L[ℂ] H => S ξ) (hT.2 g)
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [← this, hgξ])
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, p1, p2]
  have h3 : κ ^ 2 * ‖π g y - ⟪ξ, y⟫_ℂ • ξ‖ ^ 2 ≤ 3 ^ 2 * ‖π g y - T ξ‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 2
  have h4 : κ ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hκ.le hκ3 2
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖y - π g y‖)]

/-- the local lemma -/
lemma localp (hF : PD F) (hcyc : Dense (Set.range fun a => π a ξ)) {g : M} (hg : IsStarProjection g)
    (hgξ : π g ξ = ξ) (hξ : ‖ξ‖ = 1) (hnp : ∃ v, ⟪ξ, v⟫_ℂ = 0 ∧ Rop π ξ v ≠ (2 : ℂ) • v)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ p : M, IsStarProjection p ∧ p * g = p ∧ 0 < ⟪π p ξ, ξ⟫_ℝ ∧ ⟪π p ξ, ξ⟫_ℝ ≤ 1 / 2 ∧
      ∃ T ∈ CSA π, 0 ≤ T ∧ T ≤ 1 ∧
        ⟪π p ξ, ξ⟫_ℝ - ⟪π p ξ, T ξ⟫_ℝ + ⟪π (1 - p) ξ, T ξ⟫_ℝ ≤ κ * ⟪π p ξ, ξ⟫_ℝ := by
  set c := min (κ / 4) 3 with hc
  have c0 : 0 < c := lt_min (by positivity) (by norm_num)
  have ex : ∃ p : M, IsStarProjection p ∧ p * g = p ∧ ⟪La π ξ p, La π ξ (1 - p)⟫_ℝ <
      c * min ⟪La π ξ p, ξ⟫_ℝ ⟪La π ξ (1 - p), ξ⟫_ℝ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv, hv2⟩ := hnp
    apply hv2
    refine no_gap hcyc hξ (3 / c) ?_ v hv
    intro h hh T hT
    have := level hF hg hgξ hξ c0 (min_le_right _ _) hcon hh hT
    rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith
  have w1 : ∀ p : M, ⟪La π ξ (1 - p), ξ⟫_ℝ = 1 - ⟪La π ξ p, ξ⟫_ℝ := by
    intro p
    rw [map_sub, La_one, inner_sub_left, real_inner_self_eq_norm_sq, hξ]; norm_num
  -- reduce to mass at most one half
  have ex2 : ∃ p : M, IsStarProjection p ∧ p * g = p ∧ ⟪La π ξ p, La π ξ (1 - p)⟫_ℝ <
      c * ⟪La π ξ p, ξ⟫_ℝ ∧ ⟪La π ξ p, ξ⟫_ℝ ≤ 1 / 2 := by
    obtain ⟨p, hp, hpg, h1⟩ := ex
    rcases le_total ⟪La π ξ p, ξ⟫_ℝ (1 / 2) with h | h
    · refine ⟨p, hp, hpg, ?_, h⟩
      rwa [min_eq_left (by rw [w1]; linarith)] at h1
    · have hgp : g * p = p := by
        have := congrArg star hpg
        rwa [star_mul, hp.isSelfAdjoint.star_eq, hg.isSelfAdjoint.star_eq] at this
      have hgps : IsStarProjection (g - p) := by
        constructor
        · show (g - p) * (g - p) = g - p
          rw [sub_mul, mul_sub, mul_sub, hg.isIdempotentElem.eq, hgp, hpg, hp.isIdempotentElem.eq]; abel
        · exact hg.isSelfAdjoint.sub hp.isSelfAdjoint
      have e1 : La π ξ (g - p) = La π ξ (1 - p) := by
        rw [La_apply, La_apply, map_sub, map_sub, map_one]
        simp [hgξ]
      have e2 : La π ξ (1 - (g - p)) = La π ξ p := by
        have : (1 : M) - (g - p) = p + (1 - g) := by abel
        rw [this, map_add]
        have : La π ξ (1 - g) = 0 := by rw [La_apply, map_sub, map_one]; simp [hgξ]
        rw [this, add_zero]
      refine ⟨g - p, hgps, by rw [sub_mul, hg.isIdempotentElem.eq, hpg], ?_, ?_⟩
      · rw [e1, e2, real_inner_comm]
        rwa [min_eq_right (by rw [w1]; linarith)] at h1
      · rw [e1, w1]; linarith
  obtain ⟨p, hp, hpg, h1, h2⟩ := ex2
  have hpos : 0 < ⟪La π ξ p, ξ⟫_ℝ := by
    have := La_nonneg (π := π) (ξ := ξ) hp hp.one_sub
    by_contra hcon
    push Not at hcon
    nlinarith
  set w := ⟪La π ξ p, ξ⟫_ℝ with hw
  obtain ⟨T, hT, hT0, hT1, hTn⟩ := cone (π := π) (ξ := ξ) (proj_01 hp).1 (proj_01 hp).2
    (ε := κ * w / 8) (by positivity)
  have hLx : ⟪π p ξ, ξ⟫_ℝ = w := (La_xi p).symm
  refine ⟨p, hp, hpg, by rw [hLx]; exact hpos, by rw [hLx]; exact h2, T, hT, hT0, hT1, ?_⟩
  rw [hLx]
  set d := T ξ - La π ξ p with hd
  have hTe : T ξ = La π ξ p + d := by rw [hd]; abel
  have q1 : ⟪La π ξ p, La π ξ p⟫_ℝ = ⟪π p ξ, La π ξ p⟫_ℝ := La_inner _ _
  have q2 : ⟪La π ξ (1 - p), La π ξ p⟫_ℝ = ⟪π (1 - p) ξ, La π ξ p⟫_ℝ := La_inner _ _
  have q3 : ⟪La π ξ p, La π ξ (1 - p)⟫_ℝ = w - ⟪La π ξ p, La π ξ p⟫_ℝ := by
    rw [map_sub, La_one, inner_sub_right]
  have q4 : |⟪π p ξ, d⟫_ℝ| ≤ κ * w / 8 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := (π p).le_of_opNorm_le ((NonUnitalStarAlgHom.norm_apply_le π _).trans (proj_norm hp)) ξ
    rw [hξ, one_mul] at this
    calc ‖π p ξ‖ * ‖d‖ ≤ 1 * (κ * w / 8) := by gcongr; exact hTn.le
      _ = _ := one_mul _
  have q5 : |⟪π (1 - p) ξ, d⟫_ℝ| ≤ κ * w / 8 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := (π (1 - p)).le_of_opNorm_le ((NonUnitalStarAlgHom.norm_apply_le π _).trans (proj_norm hp.one_sub)) ξ
    rw [hξ, one_mul] at this
    calc ‖π (1 - p) ξ‖ * ‖d‖ ≤ 1 * (κ * w / 8) := by gcongr; exact hTn.le
      _ = _ := one_mul _
  rw [hTe, inner_add_right, inner_add_right, ← q1, ← q2, real_inner_comm (La π ξ p) (La π ξ (1 - p))]
  have hc4 : c ≤ κ / 4 := min_le_left _ _
  have := abs_le.1 q4
  have := abs_le.1 q5
  have h6 : c * w ≤ κ / 4 * w := mul_le_mul_of_nonneg_right hc4 hpos.le
  nlinarith

end L
end X413
end PartL

section PartM
open Filter Topology
open scoped InnerProductSpace
namespace X413
section M1
variable {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H}

lemma pi_norm_le {a : M} {r : ℝ} (ha : ‖a‖ ≤ r) (w : H) : ‖π a w‖ ≤ r * ‖w‖ :=
  (π a).le_of_opNorm_le ((NonUnitalStarAlgHom.norm_apply_le π _).trans ha) w

lemma pure_KR (h2 : ∀ v, ⟪ξ, v⟫_ℂ = 0 → Rop π ξ v = (2 : ℂ) • v) {v : H} (hv : ⟪ξ, v⟫_ℂ = 0) :
    v ∈ KR π ξ := by
  have h1 := Rop_num (π := π) (ξ := ξ) v
  rw [h2 v hv, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  have e : ((2 : ℂ) * ((‖v‖ : ℂ)) ^ 2).re = 2 * ‖v‖ ^ 2 := by
    have : ((2 : ℂ) * ((‖v‖ : ℂ)) ^ 2) = ((2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have h1' : 2 * ‖v‖ ^ 2 = ‖PP π ξ v‖ ^ 2 + ‖PP π ξ (-Complex.I • v)‖ ^ 2 := by rw [← h1]; exact e.symm
  have h5 : ∀ w, ‖PP π ξ w‖ ≤ ‖w‖ := fun w => (KR π ξ).norm_starProjection_apply_le w
  have h6 := h5 v
  have h7 := h5 (-Complex.I • v)
  rw [norm_smul] at h7
  simp only [norm_neg, Complex.norm_I, one_mul] at h7
  have h8 : ‖PP π ξ v‖ ^ 2 = ‖v‖ ^ 2 := by
    have k1 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    have k2 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    linarith
  have h9 : ‖v - PP π ξ v‖ ^ 2 = 0 := by
    rw [nsub]
    have : (⟪v, PP π ξ v⟫_ℂ).re = ‖PP π ξ v‖ ^ 2 := by
      have := PP_orth (π := π) (ξ := ξ) v (PP_mem v)
      rw [inner_sub_left, Complex.sub_re, sub_eq_zero] at this
      rw [this, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rw [this]; linarith
  have h10 : v - PP π ξ v = 0 := by simpa using h9
  rw [sub_eq_zero.1 h10]; exact PP_mem v

/-- separating projection -/
lemma pure_sep (hF : PD F) (hξ : ‖ξ‖ = 1) (h2 : ∀ v, ⟪ξ, v⟫_ℂ = 0 → Rop π ξ v = (2 : ℂ) • v)
    {v : H} (hv : ⟪ξ, v⟫_ℂ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M, IsStarProjection f ∧ ‖π f ξ - ξ‖ ≤ ε ∧ ‖π f v‖ ≤ ε := by
  set δ := min 1 ((ε / 2) ^ 2) with hδ
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  have δ1 : δ ≤ 1 := min_le_left _ _
  have δε : δ ≤ (ε / 2) ^ 2 := min_le_right _ _
  have sδ : √δ ≤ ε / 2 := by rw [Real.sqrt_le_left (by positivity)]; exact δε
  have dδ : δ ≤ √δ := Real.le_sqrt_of_sq_le (by nlinarith)
  obtain ⟨h, hh, e1⟩ := KR_approx (pure_KR h2 hv) δ0
  obtain ⟨k, hk, e2⟩ := KR_approx (pure_KR h2 (v := -Complex.I • v) (by rw [inner_smul_right, hv, mul_zero])) δ0
  let x : M := (2⁻¹ : ℂ) • (h + Complex.I • k)
  have hx : star x = (2⁻¹ : ℂ) • (h - Complex.I • k) := by
    have h2i : star (2⁻¹ : ℂ) = 2⁻¹ := by rw [Complex.star_def, map_inv₀, Complex.conj_ofNat]
    simp only [x, star_smul, star_add, hh.star_eq, hk.star_eq, h2i]
    rw [Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have nI : ∀ w : H, ‖Complex.I • w‖ = ‖w‖ := fun w => by rw [norm_smul]; simp
  have x1 : ‖π x ξ - v‖ ≤ δ := by
    have : π x ξ - v = (2⁻¹ : ℂ) • ((π h ξ - v) + Complex.I • (π k ξ - -Complex.I • v)) := by
      simp only [x, map_smul, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        smul_sub, smul_add, smul_smul, mul_neg, neg_smul, Complex.I_mul_I]
      match_scalars <;> (ring_nf <;> simp only [Complex.I_sq] <;> ring)
    rw [this, norm_smul]
    have h3 := norm_add_le (π h ξ - v) (Complex.I • (π k ξ - -Complex.I • v))
    rw [nI] at h3
    simp only [norm_inv, Complex.norm_ofNat]; linarith
  have x2 : ‖π (star x) ξ‖ ≤ δ := by
    have : π (star x) ξ = (2⁻¹ : ℂ) • ((π h ξ - v) - Complex.I • (π k ξ - -Complex.I • v)) := by
      rw [hx]
      simp only [map_smul, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        smul_sub, smul_add, smul_smul, mul_neg, neg_smul, Complex.I_mul_I]
      match_scalars <;> (ring_nf <;> simp only [Complex.I_sq] <;> ring)
    rw [this, norm_smul]
    have h3 := norm_sub_le (π h ξ - v) (Complex.I • (π k ξ - -Complex.I • v))
    rw [nI] at h3
    simp only [norm_inv, Complex.norm_ofNat]; linarith
  set y := x * star x with hy
  have y0 : 0 ≤ y := mul_star_self_nonneg x
  obtain ⟨E, hE, -, hpos, hneg, -, -, -, -, hcomm⟩ := hF.family (IsSelfAdjoint.of_nonneg y0)
  set e := E δ with he
  have he1 := hE δ
  have hf := he1.one_sub
  refine ⟨1 - e, hf, ?_, ?_⟩
  · have a1 : π (1 - e) ξ - ξ = - π e ξ := by rw [map_sub, map_one]; simp
    rw [a1, norm_neg]
    have a2 : ‖π e ξ‖ ^ 2 ≤ δ := by
      have b1 := pos_rinner (pi_nonneg (π := π) (hpos δ)) ξ
      have b2 : 0 ≤ (1 - e) * y := Commute.mul_nonneg (proj_01 hf).1 y0
        ((Commute.one_left _).sub_left (hcomm δ))
      have b3 := pos_rinner (pi_nonneg (π := π) b2) ξ
      have b4 : ⟪π y ξ, ξ⟫_ℝ = ‖π (star x) ξ‖ ^ 2 := by
        rw [hy, map_mul, ContinuousLinearMap.mul_apply, rinner, pi_star_inner, inner_self_eq_norm_sq_to_K]
        simp [← Complex.ofReal_pow]
      have b5 : π (e * (y - δ • (1 : M))) ξ = π (e * y) ξ - δ • π e ξ := by
        have : δ • (1 : M) = (δ : ℂ) • (1 : M) := by simp
        rw [this, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul]; simp
      have b6 : π ((1 - e) * y) ξ = π y ξ - π (e * y) ξ := by rw [sub_mul, one_mul, map_sub]; rfl
      rw [b5, inner_sub_left, real_inner_smul_left, proj_rinner he1] at b1
      rw [b6, inner_sub_left, b4] at b3
      have b7 : ‖π (star x) ξ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) x2 2
      have : δ * ‖π e ξ‖ ^ 2 ≤ δ * δ := by linarith
      exact le_of_mul_le_mul_left this δ0
    have := Real.le_sqrt_of_sq_le a2
    linarith
  · have a1 : ‖(1 - e) * x‖ ≤ √δ := by
      apply Real.le_sqrt_of_sq_le
      rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hf.isSelfAdjoint.star_eq]
      have b1 : (1 - e) * x * (star x * (1 - e)) = (1 - e) * y * (1 - e) := by
        rw [hy]; simp only [mul_assoc]
      have b2 : 0 ≤ (1 - e) * y * (1 - e) := by
        have := star_right_conjugate_nonneg y0 (1 - e)
        rwa [hf.isSelfAdjoint.star_eq] at this
      have b3 : (1 - e) * y * (1 - e) = (1 - e) * y :=
        pcx hf.isIdempotentElem.eq ((Commute.one_left y).sub_left (hcomm δ)).eq
      rw [b1, CStarAlgebra.norm_le_iff_le_algebraMap _ δ0.le b2, b3, Algebra.algebraMap_eq_smul_one]
      have b4 := hneg δ
      rw [mul_sub, mul_smul_comm, mul_one, sub_nonpos] at b4
      exact b4.trans (smul_le_smul_of_nonneg_left (proj_01 hf).2 δ0.le)
    have a2 : π (1 - e) v = π ((1 - e) * x) ξ - π (1 - e) (π x ξ - v) := by
      rw [map_mul, map_sub (π (1 - e))]; simp
    rw [a2]
    refine (norm_sub_le _ _).trans ?_
    have b1 := pi_norm_le (π := π) a1 ξ
    have b2 := pi_norm_le (π := π) (proj_norm hf) (π x ξ - v)
    rw [hξ] at b1
    linarith

lemma pure_fin (hF : PD F) (hξ : ‖ξ‖ = 1) (h2 : ∀ v, ⟪ξ, v⟫_ℂ = 0 → Rop π ξ v = (2 : ℂ) • v)
    (v : M → H) (hv : ∀ b, ⟪ξ, v b⟫_ℂ = 0) (B : Finset M) : ∀ ε : ℝ, 0 < ε →
    ∃ s : M, ‖s‖ ≤ 1 ∧ ‖π s ξ - ξ‖ ≤ ε ∧ ‖π (star s) ξ - ξ‖ ≤ ε ∧ ∀ b ∈ B, ‖π s (v b)‖ ≤ ε := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨star 1 * 1, ?_, ?_, ?_, by simp⟩
    · rw [CStarRing.norm_star_mul_self]
      have := proj_norm (M := M) (p := 1) (by constructor <;> simp [IsIdempotentElem, IsSelfAdjoint])
      nlinarith [norm_nonneg (1 : M)]
    · simp [hε.le]
    · simp [hε.le]
  | insert b B hb ih =>
    intro ε hε
    set δ := ε / (2 + ‖v b‖) with hδ
    have δ0 : 0 < δ := by positivity
    have hδe : δ * (2 + ‖v b‖) = ε := by rw [hδ]; field_simp
    have hδ2 : 2 * δ ≤ ε := by nlinarith [norm_nonneg (v b)]
    obtain ⟨s, s1, s2, s3, s4⟩ := ih δ δ0
    have hxx : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
    obtain ⟨f, hf, f1, f2⟩ := pure_sep hF hξ h2 (v := π s (v b) - ⟪ξ, π s (v b)⟫_ℂ • ξ)
      (by rw [inner_sub_right, inner_smul_right, hxx]; simp) δ0
    have fc : ∀ w, ‖π f w‖ ≤ ‖w‖ := fun w => by simpa using pi_norm_le (π := π) (proj_norm hf) w
    have sc : ∀ w, ‖π (star s) w‖ ≤ ‖w‖ := fun w => by
      simpa using pi_norm_le (π := π) (a := star s) (r := 1) (by rwa [norm_star]) w
    refine ⟨f * s, (norm_mul_le _ _).trans (mul_le_one₀ (proj_norm hf) (norm_nonneg _) s1), ?_, ?_, ?_⟩
    · have : π (f * s) ξ - ξ = π f (π s ξ - ξ) + (π f ξ - ξ) := by rw [map_mul, map_sub (π f)]; simp
      rw [this]
      refine (norm_add_le _ _).trans ?_
      linarith [fc (π s ξ - ξ)]
    · have : π (star (f * s)) ξ - ξ = π (star s) (π f ξ - ξ) + (π (star s) ξ - ξ) := by
        rw [star_mul, hf.isSelfAdjoint.star_eq, map_mul, map_sub (π (star s))]; simp
      rw [this]
      refine (norm_add_le _ _).trans ?_
      linarith [sc (π f ξ - ξ)]
    · intro b' hb'
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · have e1 : π (f * s) (v b') = π f (π s (v b') - ⟪ξ, π s (v b')⟫_ℂ • ξ) + ⟪ξ, π s (v b')⟫_ℂ • π f ξ := by
          rw [map_mul, map_sub (π f), map_smul]; simp
        have e2 : ‖⟪ξ, π s (v b')⟫_ℂ‖ ≤ δ * ‖v b'‖ := by
          have : ⟪ξ, π s (v b')⟫_ℂ = ⟪π (star s) ξ - ξ, v b'⟫_ℂ := by
            rw [inner_sub_left, hv, sub_zero, pi_star_inner, star_star]
          rw [this]
          refine (norm_inner_le_norm _ _).trans ?_
          gcongr
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul]
        have e3 : ‖π f ξ‖ ≤ 1 := by rw [← hξ]; exact fc ξ
        have e4 : ‖⟪ξ, π s (v b')⟫_ℂ‖ * ‖π f ξ‖ ≤ δ * ‖v b'‖ * 1 := by gcongr
        nlinarith
      · rw [map_mul, ContinuousLinearMap.mul_apply]
        refine (fc _).trans ((s4 b' hb').trans ?_)
        linarith

def T3 (M : Type*) [CStarAlgebra M] : Prop :=
  ∀ p : M, IsStarProjection p → p ≠ 0 →
    ∃ q v : M, IsStarProjection q ∧ p * q = q ∧ q ≠ p ∧
      star v * v = p ∧ v * star v = q

lemma not_pure (hF : PD F) (h3 : T3 M) (hcyc : Dense (Set.range fun a => π a ξ)) (hξ : ‖ξ‖ = 1)
    (hω : ∀ a b : M, ∃ f ∈ F, ∀ x, f x = ⟪π a ξ, π x (π b ξ)⟫_ℂ) :
    ∃ v, ⟪ξ, v⟫_ℂ = 0 ∧ Rop π ξ v ≠ (2 : ℂ) • v := by
  by_contra hcon
  push Not at hcon
  have hxx : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  -- rank one criterion
  have crit : ∀ s : M, (∀ a b : M, ⟪π a ξ, π s (π b ξ)⟫_ℂ = ⟪ξ, π b ξ⟫_ℂ * ⟪π a ξ, ξ⟫_ℂ) →
      ∀ w, π s w = ⟪ξ, w⟫_ℂ • ξ := by
    intro s hs
    have h1 : ∀ b, π s (π b ξ) = ⟪ξ, π b ξ⟫_ℂ • ξ := by
      intro b
      refine hcyc.eq_of_inner_left (𝕜 := ℂ) ?_
      rintro _ ⟨a, rfl⟩
      show ⟪π s (π b ξ), π a ξ⟫_ℂ = ⟪⟪ξ, π b ξ⟫_ℂ • ξ, π a ξ⟫_ℂ
      rw [← inner_conj_symm, hs, ← inner_smul_right, inner_conj_symm]
    intro w
    have : closure (Set.range fun a => π a ξ) ⊆ {w | π s w = ⟪ξ, w⟫_ℂ • ξ} := by
      apply closure_minimal
      · rintro _ ⟨b, rfl⟩; exact h1 b
      · exact isClosed_eq (by fun_prop) (by fun_prop)
    exact this (hcyc w)
  let v : M → H := fun b => π b ξ - ⟪ξ, π b ξ⟫_ℂ • ξ
  have hv : ∀ b, ⟪ξ, v b⟫_ℂ = 0 := fun b => by
    simp only [v]; rw [inner_sub_right, inner_smul_right, hxx]; simp
  -- compactness
  choose s s1 s2 s3 s4 using fun i : Finset M × ℕ => pure_fin hF hξ hcon v hv i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
  haveI : IsDirectedOrder (Finset M × ℕ) := ⟨fun a b => by
    classical
    exact ⟨(a.1 ∪ b.1, max a.2 b.2), ⟨Finset.subset_union_left, le_max_left _ _⟩,
      ⟨Finset.subset_union_right, le_max_right _ _⟩⟩⟩
  let U : Ultrafilter (Finset M × ℕ) := Ultrafilter.of (atTop : Filter (Finset M × ℕ))
  have hU : (U : Filter (Finset M × ℕ)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨t, ht1, ht⟩ := hF.cpt (U.map s) 1 (by
    rw [Ultrafilter.coe_map, eventually_map]; exact Eventually.of_forall s1)
  have ht2 : ∀ w, π t w = ⟪ξ, w⟫_ℂ • ξ := by
    apply crit
    intro a b
    obtain ⟨f, hf, hfx⟩ := hω a b
    have k1 := ht f hf
    rw [Ultrafilter.coe_map, tendsto_map'_iff] at k1
    rw [← hfx]
    refine tendsto_nhds_unique k1 ?_
    refine Tendsto.mono_left ?_ hU
    have k2 : Tendsto (fun i : Finset M × ℕ => 1 / ((i.2 : ℝ) + 1)) atTop (𝓝 0) := by
      have : Tendsto (fun i : Finset M × ℕ => i.2) atTop atTop := by
        rw [← prod_atTop_atTop_eq]; exact tendsto_snd
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp this
    have k3 : Tendsto (fun i => π (s i) (v b)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ k2
      filter_upwards [eventually_ge_atTop (({b}, 0) : Finset M × ℕ)] with i hi
      exact s4 i b (hi.1 (Finset.mem_singleton_self b))
    have k4 : Tendsto (fun i => π (s i) ξ) atTop (𝓝 ξ) := by
      rw [← tendsto_sub_nhds_zero_iff]
      exact squeeze_zero_norm s2 k2
    have k5 : Tendsto (fun i => ⟪π a ξ, π (s i) (v b) + ⟪ξ, π b ξ⟫_ℂ • π (s i) ξ⟫_ℂ) atTop
        (𝓝 ⟪π a ξ, 0 + ⟪ξ, π b ξ⟫_ℂ • ξ⟫_ℂ) :=
      tendsto_const_nhds.inner (k3.add (k4.const_smul _))
    rw [zero_add, inner_smul_right] at k5
    refine k5.congr fun i => ?_
    show _ = f (s i)
    rw [hfx, ← map_smul, ← map_add]
    congr 2; simp only [v]; abel
  -- a projection
  have hproj : ∃ e : M, IsStarProjection e ∧ ∀ w, π e w = ⟪ξ, w⟫_ℂ • ξ := by
    set h := star t * t with hh
    have h0 : 0 ≤ h := star_mul_self_nonneg t
    have hts : ∀ w, π (star t) w = ⟪ξ, w⟫_ℂ • ξ := by
      intro w
      apply ext_inner_right ℂ
      intro z
      rw [pi_star_inner, star_star, ht2, inner_smul_right, inner_smul_left, inner_conj_symm]; ring
    have hhw : ∀ w, π h w = ⟪ξ, w⟫_ℂ • ξ := by
      intro w
      rw [hh, map_mul, ContinuousLinearMap.mul_apply, ht2, hts, inner_smul_right, hxx, mul_one]
    obtain ⟨E, hE, -, hpos, hneg, -, -, -, -, -⟩ := hF.family (IsSelfAdjoint.of_nonneg h0)
    have he := hE (1 / 2)
    have hs : (1 / 2 : ℝ) • (1 : M) = ((1 / 2 : ℝ) : ℂ) • (1 : M) := (Complex.coe_smul _ _).symm
    refine ⟨E (1 / 2), he, ?_⟩
    have a1 : π (E (1 / 2)) ξ = ξ := by
      have b1 := pos_rinner (pi_nonneg (π := π) (neg_nonneg.2 (hneg (1 / 2)))) ξ
      have b2 : π (-((1 - E (1 / 2)) * (h - (1 / 2 : ℝ) • (1 : M)))) ξ = -((1 / 2 : ℝ) • π (1 - E (1 / 2)) ξ) := by
        have c1 : π (h - (1 / 2 : ℝ) • (1 : M)) ξ = ((1 / 2 : ℝ) : ℂ) • ξ := by
          rw [hs, map_sub, map_smul, map_one, ContinuousLinearMap.sub_apply, hhw, hxx,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
          push_cast; module
        rw [map_neg, map_mul, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, c1, map_smul,
          Complex.coe_smul]
      rw [b2, inner_neg_left, real_inner_smul_left, proj_rinner he.one_sub] at b1
      have b3 : ‖π (1 - E (1 / 2)) ξ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖π (1 - E (1 / 2)) ξ‖]
      have b4 : π (1 - E (1 / 2)) ξ = 0 := by simpa using b3
      rw [map_sub, map_one, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at b4
      exact b4.symm
    have a2 : ∀ z, ⟪ξ, z⟫_ℂ = 0 → π (E (1 / 2)) z = 0 := by
      intro z hz
      have b1 := pos_rinner (pi_nonneg (π := π) (hpos (1 / 2))) z
      have b2 : π (E (1 / 2) * (h - (1 / 2 : ℝ) • (1 : M))) z = -((1 / 2 : ℝ) • π (E (1 / 2)) z) := by
        have c1 : π (h - (1 / 2 : ℝ) • (1 : M)) z = -(((1 / 2 : ℝ) : ℂ) • z) := by
          rw [hs, map_sub, map_smul, map_one, ContinuousLinearMap.sub_apply, hhw, hz,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
          simp
        rw [map_mul, ContinuousLinearMap.mul_apply, c1, map_neg, map_smul, Complex.coe_smul]
      rw [b2, inner_neg_left, real_inner_smul_left, proj_rinner he] at b1
      have b3 : ‖π (E (1 / 2)) z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖π (E (1 / 2)) z‖]
      simpa using b3
    intro w
    have : w = (w - ⟪ξ, w⟫_ℂ • ξ) + ⟪ξ, w⟫_ℂ • ξ := by abel
    conv_lhs => rw [this]
    rw [map_add, map_smul, a1, a2 _ (by rw [inner_sub_right, inner_smul_right, hxx]; simp), zero_add]
  -- Zorn: maximal complement
  let S : Set M := {q | IsStarProjection q ∧ ∀ w, π (1 - q) w = ⟪ξ, w⟫_ℂ • ξ}
  obtain ⟨e0, he0, he0'⟩ := hproj
  have hS0 : 1 - e0 ∈ S := ⟨he0.one_sub, by rw [sub_sub_cancel]; exact he0'⟩
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ S (by
    intro c hcS hc y hy
    haveI : Nonempty ↥c := ⟨⟨y, hy⟩⟩
    haveI : IsDirectedOrder ↥c := ⟨fun a b => by
      rcases hc.total a.2 b.2 with h | h
      · exact ⟨b, h, le_rfl⟩
      · exact ⟨a, le_rfl, h⟩⟩
    have hle : ∀ i j : ↥c, i ≤ j → (1 - (j : M)) * (i : M) = 0 := by
      intro i j hij
      have := (IsStarProjection.le_iff_mul_eq_right (hcS i.2).1 (hcS j.2).1).1 hij
      rw [sub_mul, one_mul, sub_eq_zero]
      exact this.symm
    obtain ⟨p, hp, -, hp2, hp3⟩ := hF.limProj (atTop : Filter ↥c) (fun i => (i : M))
      (fun i => (hcS i.2).1.isSelfAdjoint.star_eq) (fun i => proj_norm (hcS i.2).1)
      (fun i => proj_norm (hcS i.2).1.one_sub)
      (fun i => by filter_upwards [eventually_ge_atTop i] with j hj using hle i j hj)
    refine ⟨p, ⟨hp, ?_⟩, ?_⟩
    · apply crit
      intro a b
      obtain ⟨f, hf, hfx⟩ := hω a b
      have := hp3 f hf (f 1 - ⟪ξ, π b ξ⟫_ℂ * ⟪π a ξ, ξ⟫_ℂ) (by
        refine tendsto_const_nhds.congr fun i => ?_
        have h1 := (hcS i.2).2 (π b ξ)
        have h2 : f (1 - (i : M)) = ⟪ξ, π b ξ⟫_ℂ * ⟪π a ξ, ξ⟫_ℂ := by rw [hfx, h1, inner_smul_right]
        rw [map_sub] at h2
        rw [← h2]; ring)
      rw [← hfx, map_sub, this]; ring
    · intro z hz
      have h1 := hp2 z (by
        filter_upwards [eventually_ge_atTop (⟨z, hz⟩ : ↥c)] with j hj using hle ⟨z, hz⟩ j hj)
      rw [sub_mul, one_mul, sub_eq_zero] at h1
      exact (IsStarProjection.le_iff_mul_eq_right (hcS hz).1 hp).2 h1.symm) (1 - e0) hS0
  obtain ⟨hm1, hm2⟩ := hm
  set e := 1 - m with he
  have hep : IsStarProjection e := hm1.1.one_sub
  have hew : ∀ w, π e w = ⟪ξ, w⟫_ℂ • ξ := hm1.2
  have ξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hex : π e ξ = ξ := by rw [hew, hxx, one_smul]
  have e0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at hex; exact ξ0 hex.symm
  obtain ⟨q, u, hq, heq, hqe, hu1, hu2⟩ := h3 e hep e0
  have hqe' : q * e = q := by
    have := congrArg star heq
    rwa [star_mul, hq.isSelfAdjoint.star_eq, hep.isSelfAdjoint.star_eq] at this
  set c := ⟪ξ, π q ξ⟫_ℂ with hc
  have hqx : π q ξ = c • ξ := by
    rw [← hew, ← ContinuousLinearMap.mul_apply, ← map_mul, heq]
  have hqw : ∀ w, π q w = ⟪ξ, w⟫_ℂ • (c • ξ) := by
    intro w
    rw [← hqe', map_mul, ContinuousLinearMap.mul_apply, hew, map_smul, hqx]
  have hcc : c * c = c := by
    have h1 : π q (π q ξ) = π q ξ := by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, hq.isIdempotentElem.eq]
    rw [hqx, map_smul, hqx, smul_smul] at h1
    have h2 := congrArg (fun z => ⟪ξ, z⟫_ℂ) h1
    simp only [inner_smul_right, hxx, mul_one] at h2
    exact h2
  have hc01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, hcc]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases hc01 with h | h
  · have hq0 : ∀ w, π q w = 0 := fun w => by rw [hqw, h]; simp
    have hus : ∀ w, π (star u) w = 0 := by
      intro w
      have : ⟪π (star u) w, π (star u) w⟫_ℂ = 0 := by
        rw [pi_star_inner, star_star, ← ContinuousLinearMap.mul_apply, ← map_mul, hu2, hq0, inner_zero_right]
      exact inner_self_eq_zero.1 this
    have : π e ξ = 0 := by rw [← hu1, map_mul, ContinuousLinearMap.mul_apply, hus]
    rw [hex] at this; exact ξ0 this
  · have hqS : 1 - q ∈ S := ⟨hq.one_sub, fun w => by rw [sub_sub_cancel, hqw, h, one_smul]⟩
    have hle : m ≤ 1 - q := by
      rw [IsStarProjection.le_iff_mul_eq_right hm1.1 hq.one_sub]
      have : m = 1 - e := by rw [he]; abel
      rw [this, sub_mul, one_mul, mul_sub, mul_one, hqe']; abel
    have := hm2 hqS hle
    have h5 : 1 - q = m := le_antisymm this hle
    apply hqe
    rw [he, ← h5]; abel

end M1
end X413
end PartM

section PartN
open Filter Topology
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
section N1
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

def Pos (f : M →L[ℂ] ℂ) : Prop := ∀ a : M, 0 ≤ f (star a * a)

lemma Pos.nonneg {f : M →L[ℂ] ℂ} (hf : Pos f) {x : M} (hx : 0 ≤ x) : 0 ≤ f x := by
  rw [StarOrderedRing.nonneg_iff] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hf a
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add]; exact add_nonneg h1 h2

lemma gns {f : M →L[ℂ] ℂ} (hf : Pos f) : ∃ (H : Type u) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (π : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H),
    Dense (Set.range fun a => π a ξ) ∧ ∀ a b, ⟪π a ξ, π b ξ⟫_ℂ = f (star a * b) := by
  let F0 : M →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (f : M →ₗ[ℂ] ℂ) (fun x hx => hf.nonneg hx)
  have hF0 : ∀ x, F0 x = f x := fun x => rfl
  have key : ∀ a : M, F0.gnsStarAlgHom a ((F0.toPreGNS 1 : F0.PreGNS) : F0.GNS)
      = ((F0.toPreGNS a : F0.PreGNS) : F0.GNS) := by
    intro a
    have := PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe F0 (a := a) (b := F0.toPreGNS 1)
    refine Eq.trans this ?_
    simp
  refine ⟨F0.GNS, inferInstance, inferInstance, inferInstance, F0.gnsStarAlgHom,
    ((F0.toPreGNS 1 : F0.PreGNS) : F0.GNS), ?_, ?_⟩
  · have h1 : DenseRange ((↑) : F0.PreGNS → F0.GNS) := UniformSpace.Completion.denseRange_coe
    refine h1.mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨F0.ofPreGNS x, by simp only [key]; simp⟩
  · intro a b
    rw [key, key, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    simp [hF0]

lemma Pos.cs {f : M →L[ℂ] ℂ} (hf : Pos f) (a b : M) :
    ‖f (star a * b)‖ ^ 2 ≤ (f (star a * a)).re * (f (star b * b)).re := by
  obtain ⟨H, _, _, _, π, ξ, -, h⟩ := gns hf
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (π a ξ) (π b ξ)
  have h2 : ∀ a, (f (star a * a)).re = ‖π a ξ‖ ^ 2 := by
    intro a; rw [← h, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [h2, h2, ← h, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma Pos.im {f : M →L[ℂ] ℂ} (hf : Pos f) {p : M} (hp : IsStarProjection p) : f p = ((f p).re : ℂ) := by
  have := hf p
  rw [hp.2, hp.1] at this
  exact Complex.eq_re_of_ofReal_le (r := 0) (by simpa using this)

lemma Pos.re_nonneg {f : M →L[ℂ] ℂ} (hf : Pos f) {p : M} (hp : IsStarProjection p) : 0 ≤ (f p).re := by
  have := hf p
  rw [hp.2, hp.1] at this
  exact (Complex.le_def.1 this).1

lemma Pos.herm {f : M →L[ℂ] ℂ} (hf : Pos f) (a : M) : f (star a) = star (f a) := by
  obtain ⟨H, _, _, _, π, ξ, -, h⟩ := gns hf
  have h1 := h a 1
  have h2 := h 1 a
  simp only [mul_one, star_one, one_mul] at h1 h2
  rw [← h1, ← h2]; simp

lemma vec_mem (hF : PD F) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H} (hcyc : Dense (Set.range fun a => π a ξ))
    {f : M →L[ℂ] ℂ} (hf : f ∈ F) (h : ∀ a b, ⟪π a ξ, π b ξ⟫_ℂ = f (star a * b)) (x y : H) :
    ∃ g ∈ F, ∀ a, g a = ⟪x, π a y⟫_ℂ := by
  let G : H → H → (M →L[ℂ] ℂ) := fun x y => LinearMap.mkContinuous
    { toFun := fun a => ⟪x, π a y⟫_ℂ
      map_add' := by intro a b; simp [inner_add_right]
      map_smul' := by intro c a; simp [inner_smul_right] } (‖x‖ * ‖y‖) (by
        intro a
        calc ‖⟪x, π a y⟫_ℂ‖ ≤ ‖x‖ * ‖π a y‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖a‖ * ‖y‖) := by gcongr; exact pi_norm_le le_rfl y
          _ = _ := by ring)
  have hG : ∀ x y a, G x y a = ⟪x, π a y⟫_ℂ := fun x y a => rfl
  have hGn : ∀ x y, ‖G x y‖ ≤ ‖x‖ * ‖y‖ := fun x y => LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hsub1 : ∀ x x' y, G x y - G x' y = G (x - x') y := by
    intro x x' y; ext a; simp [hG, inner_sub_left]
  have hsub2 : ∀ x y y', G x y - G x y' = G x (y - y') := by
    intro x x' y; ext a; simp [hG, inner_sub_right]
  have c1 : ∀ y, Continuous fun x => G x y := by
    intro y
    refine (LipschitzWith.of_dist_le_mul (K := ‖y‖₊) ?_).continuous
    intro x x'
    rw [dist_eq_norm, dist_eq_norm, hsub1, mul_comm]; exact hGn _ _
  have c2 : ∀ x, Continuous fun y => G x y := by
    intro x
    refine (LipschitzWith.of_dist_le_mul (K := ‖x‖₊) ?_).continuous
    intro y y'
    rw [dist_eq_norm, dist_eq_norm, hsub2]; exact hGn _ _
  have m0 : ∀ a b, G (π a ξ) (π b ξ) ∈ F := by
    intro a b
    have : G (π a ξ) (π b ξ) = lm (star a) (rm b f) := by
      ext x
      rw [hG, ← ContinuousLinearMap.mul_apply, ← map_mul, h]
      simp [mul_assoc]
    rw [this]; exact hF.lm_mem _ (hF.rm_mem _ hf)
  have m1 : ∀ a y, G (π a ξ) y ∈ F := by
    intro a y
    have : (y : H) ∈ (fun y => G (π a ξ) y) ⁻¹' (F : Set (M →L[ℂ] ℂ)) := by
      have hc := hF.closed.preimage (c2 (π a ξ))
      have : closure (Set.range fun a => π a ξ) ⊆ (fun y => G (π a ξ) y) ⁻¹' (F : Set (M →L[ℂ] ℂ)) :=
        closure_minimal (by rintro _ ⟨b, rfl⟩; exact m0 a b) hc
      exact this (hcyc y)
    exact this
  refine ⟨G x y, ?_, fun a => rfl⟩
  have hc := hF.closed.preimage (c1 y)
  have : closure (Set.range fun a => π a ξ) ⊆ (fun x => G x y) ⁻¹' (F : Set (M →L[ℂ] ℂ)) :=
    closure_minimal (by rintro _ ⟨b, rfl⟩; exact m1 b y) hc
  exact this (hcyc x)
end N1
end X413
end PartN

section PartO
open Filter Topology
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
section O1
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

lemma step (hF : PD F) (h3 : T3 M) {χ : M →L[ℂ] ℂ} (hχ : χ ∈ F) (pos : Pos χ) {g : M}
    (hg : IsStarProjection g) (h0 : 0 < (χ g).re) {κ : ℝ} (hκ : 0 < κ) :
    ∃ p : M, IsStarProjection p ∧ p * g = p ∧ 0 < (χ p).re ∧ (χ p).re ≤ (χ g).re / 2 ∧
      ∃ φ ∈ F, Pos φ ∧ Pos (χ - φ) ∧
        (χ p).re - (φ p).re + (φ (g - p)).re ≤ κ * (χ p).re := by
  set r := (χ g).re with hr
  have hgr : χ g = (r : ℂ) := pos.im hg
  have hgg : g * g = g := hg.1
  have hgs : star g = g := hg.2
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  let ω : M →L[ℂ] ℂ := ((r⁻¹ : ℝ) : ℂ) • lm g (rm g χ)
  have hω : ∀ x, ω x = ((r⁻¹ : ℝ) : ℂ) * χ (g * x * g) := fun x => rfl
  have hωF : ω ∈ F := F.smul_mem _ (hF.lm_mem _ (hF.rm_mem _ hχ))
  have hωp : Pos ω := by
    intro a
    rw [hω, show g * (star a * a) * g = star (a * g) * (a * g) by simp [hgs, mul_assoc]]
    exact mul_nonneg (by exact_mod_cast (inv_pos.2 h0).le) (pos _)
  obtain ⟨H, _, _, _, π, ξ, hcyc, h⟩ := gns hωp
  have hn : ∀ a, ‖π a ξ‖ ^ 2 = (ω (star a * a)).re := by
    intro a; rw [← h, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  have hω1 : ω 1 = 1 := by rw [hω, mul_one, hgg, hgr]; push_cast; field_simp
  have hξ : ‖ξ‖ = 1 := by
    have := hn 1
    rw [star_one, one_mul, hω1, map_one] at this
    simp only [ContinuousLinearMap.one_apply, Complex.one_re] at this
    nlinarith [norm_nonneg ξ]
  have hgξ : π g ξ = ξ := by
    have h1 := hn (1 - g)
    have h2 : ω (star (1 - g) * (1 - g)) = 0 := by
      rw [hω, star_sub, star_one, hgs]
      have : g * ((1 - g) * (1 - g)) * g = 0 := by
        have : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hgg, sub_self]
        rw [← mul_assoc, this, zero_mul, zero_mul]
      rw [this, map_zero, mul_zero]
    rw [h2] at h1
    have h3 : π (1 - g) ξ = 0 := by simpa using h1
    rw [map_sub, map_one] at h3
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at h3
    exact h3.symm
  have hvec := vec_mem hF hcyc hωF h
  obtain ⟨p, hp, hpg, hp0, hp1, T, hT, hT0, hT1, hbd⟩ := localp hF hcyc hg hgξ hξ
    (not_pure hF h3 hcyc hξ (fun a b => hvec _ _)) hκ
  have hgp : g * p = p := by
    have := congrArg star hpg
    rwa [star_mul, hp.2, hgs] at this
  -- the vector
  set s := √r with hs
  have hs2 : s * s = r := Real.mul_self_sqrt h0.le
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  let e : M →ₗ[ℂ] H :=
    { toFun := fun a => π a ξ
      map_add' := by intro a b; simp
      map_smul' := by intro a b; simp }
  let l : M →ₗ[ℂ] ℂ :=
    { toFun := fun a => ((s⁻¹ : ℝ) : ℂ) * χ (a * g)
      map_add' := by intro a b; simp [add_mul, mul_add]
      map_smul' := by intro a b; simp [mul_left_comm] }
  have hbg : ∀ b, (χ (star (b * g) * (b * g))).re = r * ‖π b ξ‖ ^ 2 := by
    intro b
    rw [hn, hω, show g * (star b * b) * g = star (b * g) * (b * g) by simp [hgs, mul_assoc],
      Complex.re_ofReal_mul]
    field_simp
  have hcs : ∀ a b, ‖((s⁻¹ : ℝ) : ℂ) * χ (star a * b * g)‖ ≤ √((χ (star a * a)).re) * ‖π b ξ‖ := by
    intro a b
    have h1 := pos.cs a (b * g)
    rw [hbg, ← mul_assoc] at h1
    have h4 : 0 ≤ (χ (star a * a)).re := (Complex.le_def.1 (pos a)).1
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt h4, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_pow, sq s, hs2, inv_mul_le_iff₀ h0]
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hden : DenseRange e := hcyc
  have hbound : ∃ C, ∀ x, ‖l x‖ ≤ C * ‖e x‖ := ⟨_, fun x => by
    have := hcs 1 x
    rw [star_one, one_mul] at this; exact this⟩
  let L : H →L[ℂ] ℂ := l.extendOfNorm e
  have hL : ∀ a, L (π a ξ) = ((s⁻¹ : ℝ) : ℂ) * χ (a * g) := fun a =>
    LinearMap.extendOfNorm_eq hden hbound a
  let ζ : H := (InnerProductSpace.toDual ℂ H).symm L
  have hζ : ∀ a, ⟪ζ, π a ξ⟫_ℂ = ((s⁻¹ : ℝ) : ℂ) * χ (a * g) := fun a => by
    rw [← hL]; exact InnerProductSpace.toDual_symm_apply
  have hπg : π g ζ = (s : ℂ) • ξ := by
    refine hcyc.eq_of_inner_left (𝕜 := ℂ) ?_
    rintro _ ⟨a, rfl⟩
    rw [pi_star_inner, hgs, ← ContinuousLinearMap.mul_apply, ← map_mul, hζ, inner_smul_left]
    have := h 1 a
    rw [map_one, ContinuousLinearMap.one_apply, star_one, one_mul] at this
    rw [this, hω, Complex.conj_ofReal, ← mul_assoc]
    congr 1
    rw [← hs2]; push_cast; field_simp
  have hle : ∀ a, ‖π a ζ‖ ^ 2 ≤ (χ (star a * a)).re := by
    intro a
    have h4 : 0 ≤ (χ (star a * a)).re := (Complex.le_def.1 (pos a)).1
    have h5 : ∀ v : H, ‖⟪π a ζ, v⟫_ℂ‖ ≤ √((χ (star a * a)).re) * ‖v‖ := by
      intro v
      have hcl : IsClosed {v : H | ‖⟪π a ζ, v⟫_ℂ‖ ≤ √((χ (star a * a)).re) * ‖v‖} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have : closure (Set.range fun a => π a ξ) ⊆ {v : H | ‖⟪π a ζ, v⟫_ℂ‖ ≤ √((χ (star a * a)).re) * ‖v‖} := by
        refine closure_minimal ?_ hcl
        rintro _ ⟨b, rfl⟩
        change ‖⟪π a ζ, π b ξ⟫_ℂ‖ ≤ √((χ (star a * a)).re) * ‖π b ξ‖
        rw [pi_star_inner, ← ContinuousLinearMap.mul_apply, ← map_mul, hζ]
        exact hcs a b
      exact this (hcyc v)
    have h6 := h5 (π a ζ)
    rw [inner_self_eq_norm_sq_to_K] at h6
    simp only [Complex.coe_algebraMap, norm_pow, Complex.norm_real, norm_norm] at h6
    by_cases h7 : ‖π a ζ‖ = 0
    · rw [h7]; simpa using h4
    · have h8 : ‖π a ζ‖ ≤ √((χ (star a * a)).re) := by
        have : 0 < ‖π a ζ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h7)
        rw [sq] at h6
        exact le_of_mul_le_mul_right h6 this
      calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h8 2
        _ = _ := Real.sq_sqrt h4
  obtain ⟨φ, hφ, hφv⟩ := hvec ζ (T ζ)
  have hTc : ∀ a (x : H), T (π a x) = π a (T x) := fun a x => DFunLike.congr_fun (hT.2 a) x
  have hφa : ∀ a, φ (star a * a) = ⟪π a ζ, T (π a ζ)⟫_ℂ := by
    intro a
    rw [hφv, map_mul, ContinuousLinearMap.mul_apply, hTc, ← pi_star_inner]
  have hφq : ∀ q : M, g * q = q → q * g = q → (φ q).re = r * (⟪ξ, π q (T ξ)⟫_ℂ).re := by
    intro q h1 h2
    have mm : ∀ (a b : M) (z : H), π a (π b z) = π (a * b) z := by
      intro a b z; rw [map_mul]; rfl
    have aux : ∀ x y : H, ⟪x, π q (T y)⟫_ℂ = ⟪π g x, π q (T (π g y))⟫_ℂ := by
      intro x y
      rw [hTc, mm, h2, pi_star_inner, hgs, mm, h1]
    have h7 : φ q = (r : ℂ) * ⟪ξ, π q (T ξ)⟫_ℂ := by
      rw [hφv, aux, hπg, map_smul, map_smul, inner_smul_left, inner_smul_right,
        ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul, hs2]
    rw [h7, Complex.re_ofReal_mul]
  have hωp' : ⟪π p ξ, ξ⟫_ℝ = r⁻¹ * (χ p).re := by
    rw [rinner, pi_star_inner, hp.2]
    have := h 1 p
    rw [map_one, ContinuousLinearMap.one_apply, star_one, one_mul] at this
    rw [this, hω, hgp, hpg, Complex.re_ofReal_mul]
  have e1 : ⟪π p ξ, T ξ⟫_ℝ = r⁻¹ * (φ p).re := by
    rw [hφq p hgp hpg, rinner, pi_star_inner, hp.2]; field_simp
  have e2 : ⟪π (1 - p) ξ, T ξ⟫_ℝ = r⁻¹ * (φ (g - p)).re := by
    rw [hφq (g - p) (by rw [mul_sub, hgg, hgp]) (by rw [sub_mul, hgg, hpg]), rinner]
    have : π (1 - p) ξ = π (g - p) ξ := by simp [map_sub, hgξ]
    rw [this, pi_star_inner, star_sub, hgs, hp.2]; field_simp
  rw [hωp'] at hp0 hp1
  rw [hωp', e1, e2] at hbd
  refine ⟨p, hp, hpg, (pos_iff_pos_of_mul_pos hp0).1 (inv_pos.2 h0), ?_, φ, hφ, ?_, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ h0] at hp1; linarith
  · intro a
    rw [hφa]
    exact ((ContinuousLinearMap.nonneg_iff_isPositive T).1 hT0).inner_nonneg_right _
  · intro a
    have h8 := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 (sub_nonneg.2 hT1)).inner_nonneg_right (π a ζ)
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.one_apply, ← hφa,
      inner_self_eq_norm_sq_to_K] at h8
    rw [ContinuousLinearMap.sub_apply]
    refine h8.trans (sub_le_sub_right ?_ _)
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · have := hle a
      simpa [← Complex.ofReal_pow] using this
    · have := (Complex.le_def.1 (pos a)).2
      simpa [← Complex.ofReal_pow] using this
  · have h9 : r⁻¹ * ((χ p).re - (φ p).re + (φ (g - p)).re) ≤ r⁻¹ * (κ * (χ p).re) := by
      linarith
    exact le_of_mul_le_mul_left h9 (inv_pos.2 h0)
end O1
end X413
end PartO

section PartP
open Filter Topology
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
lemma bbz {X : Type*} (r : X → X → Prop) (htr : ∀ a b c, r a b → r b c → r a c)
    (hrf : ∀ a, r a a) (μ : X → ℝ) (C : ℝ) (hb : ∀ x, μ x ≤ C) (hm : ∀ a b, r a b → μ a ≤ μ b)
    (ub : ∀ s : ℕ → X, (∀ n, r (s n) (s (n + 1))) → ∃ y, ∀ n, r (s n) y) (x0 : X) :
    ∃ y, r x0 y ∧ ∀ z, r y z → μ z ≤ μ y := by
  let S : X → ℝ := fun x => sSup (μ '' {z | r x z})
  have hbd : ∀ x, BddAbove (μ '' {z | r x z}) := fun x => ⟨C, by rintro _ ⟨z, -, rfl⟩; exact hb z⟩
  have hS : ∀ x z, r x z → μ z ≤ S x := fun x z h => le_csSup (hbd x) ⟨z, h, rfl⟩
  have hnx : ∀ (x : X) (n : ℕ), ∃ z, r x z ∧ S x - 1 / ((n : ℝ) + 1) < μ z := by
    intro x n
    have h1 : S x - 1 / ((n : ℝ) + 1) < S x := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image μ ⟨x, hrf x⟩) h1
    exact ⟨z, hz, h2⟩
  choose nx h1 h2 using hnx
  let s : ℕ → X := fun n => Nat.rec x0 (fun n x => nx x n) n
  have hs : ∀ n, s (n + 1) = nx (s n) n := fun n => rfl
  obtain ⟨y, hy⟩ := ub s (fun n => by rw [hs]; exact h1 _ _)
  refine ⟨y, hy 0, fun z hz => ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h3 := hS (s n) z (htr _ _ _ (hy n) hz)
  have h4 := h2 (s n) n
  have h5 := hm _ _ (hy (n + 1))
  rw [hs] at h5
  linarith

section P1
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

lemma Pos.zero : Pos (0 : M →L[ℂ] ℂ) := fun a => le_rfl
lemma Pos.add {f g : M →L[ℂ] ℂ} (hf : Pos f) (hg : Pos g) : Pos (f + g) :=
  fun a => add_nonneg (hf a) (hg a)

lemma Pos.norm {f : M →L[ℂ] ℂ} (hf : Pos f) : ‖f‖ ≤ (f 1).re := by
  have h1 : 0 ≤ (f 1).re := hf.re_nonneg (.one M)
  have h2 : ‖f‖ ≤ √((f 1).re * ‖f‖) := by
    refine f.opNorm_le_bound (by positivity) fun a => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    have := hf.cs 1 a
    rw [star_one, one_mul, one_mul] at this
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine this.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h1
    calc (f (star a * a)).re ≤ ‖f (star a * a)‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖star a * a‖ := f.le_opNorm _
      _ = _ := by rw [CStarRing.norm_star_mul_self, sq]
  by_cases h : ‖f‖ = 0
  · rw [h]; exact h1
  · have h3 : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [Real.sq_sqrt (by positivity), sq] at h4
    exact le_of_mul_le_mul_right h4 h3

lemma sub_proj {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p * q = p) :
    IsStarProjection (q - p) ∧ q * p = p := by
  have h' : q * p = p := by
    have := congrArg star h
    rwa [star_mul, hp.2, hq.2] at this
  refine ⟨⟨?_, ?_⟩, h'⟩
  · change (q - p) * (q - p) = q - p
    rw [sub_mul, mul_sub, mul_sub, h, h', hp.1, hq.1]; abel
  · change star (q - p) = q - p
    rw [star_sub, hp.2, hq.2]

lemma add_proj {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p * q = 0) :
    IsStarProjection (p + q) ∧ q * p = 0 := by
  have h' : q * p = 0 := by
    have := congrArg star h
    rwa [star_mul, hp.2, hq.2, star_zero] at this
  refine ⟨⟨?_, ?_⟩, h'⟩
  · change (p + q) * (p + q) = p + q
    rw [add_mul, mul_add, mul_add, h, h', hp.1, hq.1]; abel
  · change star (p + q) = p + q
    rw [star_add, hp.2, hq.2]

lemma Pos.mono_re {f : M →L[ℂ] ℂ} (hf : Pos f) {p q : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p * q = p) : (f p).re ≤ (f q).re := by
  have := hf.re_nonneg (sub_proj hp hq h).1
  rw [map_sub, Complex.sub_re] at this; linarith

lemma Pos.tend (hF : PD F) {P : ℕ → M} {p : M} (hP : ∀ n, IsStarProjection (P n))
    (hm : ∀ n, P n * P (n + 1) = P n)
    (hlim : ∀ f ∈ F, ∀ z, Tendsto (fun n => f (P n)) atTop (𝓝 z) → f p = z)
    {f : M →L[ℂ] ℂ} (hfF : f ∈ F) (hf : Pos f) : Tendsto (fun n => f (P n)) atTop (𝓝 (f p)) := by
  have h1 : Monotone fun n => (f (P n)).re :=
    monotone_nat_of_le_succ fun n => hf.mono_re (hP _) (hP _) (hm n)
  have h2 : BddAbove (Set.range fun n => (f (P n)).re) :=
    ⟨(f 1).re, by rintro _ ⟨n, rfl⟩; exact hf.mono_re (hP n) (.one M) (mul_one _)⟩
  have h3 := tendsto_atTop_ciSup h1 h2
  have h4 : Tendsto (fun n => f (P n)) atTop (𝓝 (((⨆ n, (f (P n)).re : ℝ)) : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp h3
    refine this.congr fun n => ?_
    simp only [Function.comp]; exact (hf.im (hP n)).symm
  rw [hlim f hfF _ h4]; exact h4

lemma Pos.lim {f : ℕ → M →L[ℂ] ℂ} {g : M →L[ℂ] ℂ} (h : Tendsto f atTop (𝓝 g)) (hf : ∀ n, Pos (f n)) :
    Pos g := by
  intro a
  have h1 : Tendsto (fun n => f n (star a * a)) atTop (𝓝 (g (star a * a))) :=
    ((ContinuousLinearMap.apply ℂ ℂ (star a * a)).continuous.tendsto g).comp h
  exact ge_of_tendsto' h1 fun n => hf n a

lemma Pos.cauchy (hF : PD F) {φ : ℕ → M →L[ℂ] ℂ} {χ : M →L[ℂ] ℂ} (h1 : ∀ n, φ n ∈ F)
    (h2 : ∀ n, Pos (φ (n + 1) - φ n)) (h3 : ∀ n, Pos (χ - φ n)) :
    ∃ ψ ∈ F, Tendsto φ atTop (𝓝 ψ) ∧ ∀ n, Pos (ψ - φ n) := by
  have h4 : ∀ n k, Pos (φ (n + k) - φ n) := by
    intro n k
    induction k with
    | zero => simpa using Pos.zero
    | succ k ih =>
      have := ih.add (h2 (n + k))
      rwa [sub_add_sub_cancel'] at this
  have m1 : Monotone fun n => (φ n 1).re := monotone_nat_of_le_succ fun n => by
    have := (h2 n).re_nonneg (.one M)
    rw [ContinuousLinearMap.sub_apply, Complex.sub_re] at this; linarith
  have b1 : BddAbove (Set.range fun n => (φ n 1).re) := ⟨(χ 1).re, by
    rintro _ ⟨n, rfl⟩
    have := (h3 n).re_nonneg (.one M)
    rw [ContinuousLinearMap.sub_apply, Complex.sub_re] at this; simp only; linarith⟩
  have hc := (tendsto_atTop_ciSup m1 b1).cauchySeq
  have hc2 : CauchySeq φ := by
    rw [Metric.cauchySeq_iff'] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := hN (N + k) hn
    rw [Real.dist_eq] at this
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (h4 N k).norm ?_
    rw [ContinuousLinearMap.sub_apply, Complex.sub_re]
    exact lt_of_le_of_lt (le_abs_self _) this
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete hc2
  refine ⟨ψ, hF.closed.mem_of_tendsto hψ (Eventually.of_forall h1), hψ, fun n => ?_⟩
  have : Tendsto (fun k => φ (n + k) - φ n) atTop (𝓝 (ψ - φ n)) :=
    (hψ.comp (tendsto_add_atTop_nat n |>.congr fun k => by rw [add_comm])).sub_const _
  exact Pos.lim this (h4 n)
end P1
end X413
end PartP

section PartQ
open Filter Topology
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
section Q1
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

structure Adm (F : Submodule ℂ (M →L[ℂ] ℂ)) (χ : M →L[ℂ] ℂ) (g : M) (κ : ℝ) (x : M × (M →L[ℂ] ℂ)) : Prop where
  proj : IsStarProjection x.1
  le : x.1 * g = x.1
  mem : x.2 ∈ F
  pos : Pos x.2
  pos' : Pos (χ - x.2)
  est : (χ x.1).re - (x.2 x.1).re + (x.2 (g - x.1)).re ≤ κ * (χ x.1).re

lemma exh (hF : PD F) {χ : M →L[ℂ] ℂ} (hχ : χ ∈ F) (pos : Pos χ) {g : M}
    (hg : IsStarProjection g) {κ : ℝ} (hκ : 0 < κ) :
    ∃ x, Adm F χ g κ x ∧ (χ x.1).re ≤ (χ g).re / 4 ∧
      ∀ y, Adm F χ g κ y → (χ y.1).re ≤ (χ g).re / 4 → x.1 * y.1 = x.1 → Pos (y.2 - x.2) →
        (χ y.1).re ≤ (χ x.1).re := by
  have hg0 := pos.re_nonneg hg
  let X := {x : M × (M →L[ℂ] ℂ) // Adm F χ g κ x ∧ (χ x.1).re ≤ (χ g).re / 4}
  let r : X → X → Prop := fun x y => x.1.1 * y.1.1 = x.1.1 ∧ Pos (y.1.2 - x.1.2)
  let x0 : X := ⟨(0, 0), ⟨.zero M, by simp, F.zero_mem, Pos.zero, by simpa using pos, by simp⟩,
    by simp; linarith⟩
  obtain ⟨y, -, hy⟩ := bbz r
    (by
      rintro a b c ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨?_, ?_⟩
      · rw [← h1, mul_assoc, h3]
      · have := h4.add h2; rwa [sub_add_sub_cancel] at this)
    (fun a => ⟨a.2.1.proj.1, by simpa using Pos.zero⟩)
    (fun x => (χ x.1.1).re) ((χ g).re / 4) (fun x => x.2.2)
    (fun a b h => pos.mono_re a.2.1.proj b.2.1.proj h.1)
    (by
      intro s hs
      have hP : ∀ n, IsStarProjection (s n).1.1 := fun n => (s n).2.1.proj
      have hPm : ∀ n, (s n).1.1 * (s (n + 1)).1.1 = (s n).1.1 := fun n => (hs n).1
      have hPk : ∀ n k, (s n).1.1 * (s (n + k)).1.1 = (s n).1.1 := by
        intro n k
        induction k with
        | zero => exact (hP n).1
        | succ k ih => rw [← ih, mul_assoc, ← add_assoc, hPm]
      obtain ⟨p, hp, hz1, hz2, hlim⟩ := hF.limProj atTop (fun n => (s n).1.1) (fun n => (hP n).2)
        (fun n => proj_norm (hP n)) (fun n => proj_norm (hP n).one_sub)
        (fun m => by
          filter_upwards [eventually_ge_atTop m] with n hn
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          rw [sub_mul, one_mul, (sub_proj (hP _) (hP _) (hPk m k)).2, sub_self])
      obtain ⟨ψ, hψ, hψt, hψp⟩ := Pos.cauchy hF (φ := fun n => (s n).1.2) (χ := χ)
        (fun n => (s n).2.1.mem) (fun n => (hs n).2) (fun n => (s n).2.1.pos')
      have hpg : p * g = p := by
        have := hz1 (1 - g) (Eventually.of_forall fun n => by
          rw [mul_sub, mul_one, (s n).2.1.le, sub_self])
        rw [mul_sub, mul_one, sub_eq_zero] at this; exact this.symm
      have hsp : ∀ n, (s n).1.1 * p = (s n).1.1 := by
        intro n
        have := hz2 (s n).1.1 (by
          filter_upwards [eventually_ge_atTop n] with m hm
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
          rw [sub_mul, one_mul, (sub_proj (hP _) (hP _) (hPk n k)).2, sub_self])
        rw [sub_mul, one_mul, sub_eq_zero] at this
        have := congrArg star this
        rw [star_mul, hp.2, (hP n).2] at this; exact this.symm
      have t1 := Pos.tend hF hP hPm hlim hχ pos
      have t1' := (Complex.continuous_re.tendsto _).comp t1
      have hψP : Pos ψ := Pos.lim hψt fun n => (s n).2.1.pos
      have t2 := Pos.tend hF hP hPm hlim hψ hψP
      have t3 : Tendsto (fun n => (s n).1.2 (s n).1.1) atTop (𝓝 (ψ p)) := by
        have h0 : Tendsto (fun n => (s n).1.2 (s n).1.1 - ψ (s n).1.1) atTop (𝓝 0) := by
          have hd : Tendsto (fun n => ‖(s n).1.2 - ψ‖) atTop (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.1 hψt
          refine squeeze_zero_norm (fun n => ?_) hd
          rw [← ContinuousLinearMap.sub_apply]
          exact ContinuousLinearMap.unit_le_opNorm _ _ (proj_norm (hP n))
        simpa using h0.add t2
      have t4 : Tendsto (fun n => (s n).1.2 g) atTop (𝓝 (ψ g)) :=
        ((ContinuousLinearMap.apply ℂ ℂ g).continuous.tendsto ψ).comp hψt
      have t3' := (Complex.continuous_re.tendsto _).comp t3
      have t4' := (Complex.continuous_re.tendsto _).comp t4
      refine ⟨⟨(p, ψ), ⟨hp, hpg, hψ, hψP, ?_, ?_⟩, ?_⟩, fun n => ⟨hsp n, hψp n⟩⟩
      · have : Tendsto (fun n => χ - (s n).1.2) atTop (𝓝 (χ - ψ)) := tendsto_const_nhds.sub hψt
        exact Pos.lim this fun n => (s n).2.1.pos'
      · rw [map_sub, Complex.sub_re]
        refine le_of_tendsto_of_tendsto' ((t1'.sub t3').add (t4'.sub t3')) (t1'.const_mul κ) fun n => ?_
        have := (s n).2.1.est
        rw [map_sub, Complex.sub_re] at this
        exact this
      · exact le_of_tendsto' t1' fun n => (s n).2.2) x0
  exact ⟨y.1, y.2.1, y.2.2, fun z h1 h2 h3 h4 => hy ⟨z, h1, h2⟩ ⟨h3, h4⟩⟩

lemma split1 (hF : PD F) (h3 : T3 M) {χ : M →L[ℂ] ℂ} (hχ : χ ∈ F) (pos : Pos χ) {g : M}
    (hg : IsStarProjection g) (h0 : 0 < (χ g).re) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ x, Adm F χ g κ x ∧ (χ g).re / 4 ≤ (χ x.1).re ∧ (χ x.1).re ≤ 3 / 4 * (χ g).re := by
  obtain ⟨⟨P, φ⟩, hx, hx1, hmax⟩ := exh hF hχ pos hg hκ
  obtain ⟨hP, hPg, hφ, hφp, hχφ, hest⟩ := hx
  simp only at hP hPg hφ hφp hχφ hest hx1 hmax
  obtain ⟨hgP, hgP'⟩ := sub_proj hP hg hPg
  have hP0 := pos.re_nonneg hP
  have a1 : 0 ≤ (χ P).re - (φ P).re := by simpa using hχφ.re_nonneg hP
  have a2 : 0 ≤ (φ (g - P)).re := hφp.re_nonneg hgP
  have a3 : κ * (χ P).re ≤ (χ P).re := by nlinarith
  have a4 : (χ (g - P)).re = (χ g).re - (χ P).re := by simp
  have b0 : 0 < ((χ - φ) (g - P)).re := by
    rw [ContinuousLinearMap.sub_apply, Complex.sub_re, a4]; linarith
  obtain ⟨p, hp, hpg, hp0, hp1, φ', hφ', hφp', hχφ', hest'⟩ := step hF h3 (F.sub_mem hχ hφ) hχφ hgP b0 hκ
  have hPgP : P * (g - P) = 0 := by rw [mul_sub, hPg, hP.1, sub_self]
  have hpP : p * P = 0 := by
    rw [← hpg, mul_assoc, sub_mul, hgP', hP.1, sub_self, mul_zero]
  obtain ⟨hPp, hPp'⟩ := add_proj hp hP hpP
  have hpg' : p * g = p := by
    have : (g - P) * g = g - P := by rw [sub_mul, hg.1, hPg]
    rw [← hpg, mul_assoc, this]
  have c1 : (χ (P + p)).re = (χ P).re + (χ p).re := by simp
  have c2 : 0 ≤ (φ p).re := hφp.re_nonneg hp
  have c3 : (φ p).re ≤ (φ (g - P)).re := hφp.mono_re hp hgP hpg
  have c4 : 0 ≤ (φ' P).re := hφp'.re_nonneg hP
  have c5 : ((χ - φ) p).re = (χ p).re - (φ p).re := by simp
  have c6 : ((χ - φ) (g - P)).re = (χ g).re - (χ P).re - (φ (g - P)).re := by
    rw [ContinuousLinearMap.sub_apply, Complex.sub_re, a4]
  have c7 : (φ (g - P)).re = (φ (g - P - p)).re + (φ p).re := by simp
  have hadm : Adm F χ g κ (P + p, φ + φ') := by
    refine ⟨by rw [add_comm]; exact hPp, by simp only [add_mul, hPg, hpg'], F.add_mem hφ hφ', hφp.add hφp', ?_, ?_⟩
    · rwa [← sub_sub]
    · simp only
      have e1 : (φ + φ') (P + p) = φ P + φ p + φ' P + φ' p := by
        simp only [ContinuousLinearMap.add_apply, map_add]; ring
      have e2 : (φ + φ') (g - (P + p)) = φ (g - P - p) + φ' (g - P - p) := by
        rw [sub_sub]; rfl
      rw [e1, e2, c1]
      simp only [Complex.add_re]
      rw [c5] at hest'
      nlinarith
  refine ⟨(P + p, φ + φ'), hadm, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have := hmax _ hadm hcon.le (by change P * (P + p) = P; rw [mul_add, show P * P = P from hP.1, hPp', add_zero]) (by simpa using hφp')
    simp only at this
    rw [c1] at this
    linarith
  · simp only
    rw [c1]
    linarith
end Q1
end X413
end PartQ

section PartR
open Filter Topology
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
section R1
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

lemma Pos.le1 {φ χ : M →L[ℂ] ℂ} (h : Pos (χ - φ)) {p : M} (hp : IsStarProjection p) : (φ p).re ≤ (χ p).re := by
  have := h.re_nonneg hp
  rw [ContinuousLinearMap.sub_apply, Complex.sub_re] at this; linarith

lemma Pos.big {φ : M →L[ℂ] ℂ} (h : Pos φ) (a : M) : (φ (star a * a)).re ≤ (φ 1).re * ‖a‖ ^ 2 := by
  calc (φ (star a * a)).re ≤ ‖φ (star a * a)‖ := Complex.re_le_norm _
    _ ≤ ‖φ‖ * ‖star a * a‖ := φ.le_opNorm _
    _ ≤ (φ 1).re * ‖star a * a‖ := by gcongr; exact h.norm
    _ = _ := by rw [CStarRing.norm_star_mul_self, sq]

lemma offd {χ : M →L[ℂ] ℂ} (pos : Pos χ) {g : M} (hg : IsStarProjection g) {κ : ℝ} (hκ : 0 < κ)
    {x : M × (M →L[ℂ] ℂ)} (hx : Adm F χ g κ x) (a : M) :
    ‖χ (x.1 * a * (g - x.1))‖ ≤ 2 * √(κ * (χ g).re * (χ 1).re) * ‖a‖ := by
  obtain ⟨P, φ⟩ := x
  obtain ⟨hP, hPg, hφ, hφp, hχφ, hest⟩ := hx
  simp only at hP hPg hφ hφp hχφ hest ⊢
  obtain ⟨hgP, hgP'⟩ := sub_proj hP hg hPg
  have a0 := pos.mono_re hP hg hPg
  have a1 : 0 ≤ (χ P).re - (φ P).re := by simpa using hχφ.re_nonneg hP
  have a2 : 0 ≤ (φ (g - P)).re := hφp.re_nonneg hgP
  have a3 : κ * (χ P).re ≤ κ * (χ g).re := by gcongr
  have a5 : 0 ≤ (χ 1).re := pos.re_nonneg (.one M)
  have a6 : 0 ≤ (χ g).re := pos.re_nonneg hg
  have k1 : ‖φ (P * a * (g - P))‖ ≤ √(κ * (χ g).re * (χ 1).re) * ‖a‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := hφp.cs (star a * P) (g - P)
    rw [star_mul, star_star, hP.2, hgP.2, show (g - P) * (g - P) = g - P from hgP.1] at h1
    refine h1.trans ?_
    have h2 := hφp.big (star a * P)
    rw [star_mul, star_star, hP.2] at h2
    have h3 : ‖star a * P‖ ≤ ‖a‖ := by
      calc _ ≤ ‖star a‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ ‖a‖ * 1 := by rw [norm_star]; gcongr; exact proj_norm hP
        _ = _ := mul_one _
    have h4 : (φ (P * a * (star a * P))).re ≤ (χ 1).re * ‖a‖ ^ 2 := by
      refine h2.trans ?_
      have := Pos.le1 hχφ (.one M)
      gcongr
    calc _ ≤ ((χ 1).re * ‖a‖ ^ 2) * (κ * (χ g).re) :=
          mul_le_mul h4 (by linarith) a2 (by positivity)
      _ = _ := by ring
  have k2 : ‖(χ - φ) (P * a * (g - P))‖ ≤ √(κ * (χ g).re * (χ 1).re) * ‖a‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := hχφ.cs P (a * (g - P))
    rw [hP.2, ← mul_assoc, show P * P = P from hP.1] at h1
    refine h1.trans ?_
    have h2 := hχφ.big (a * (g - P))
    have h3 : ‖a * (g - P)‖ ≤ ‖a‖ := by
      calc _ ≤ ‖a‖ * ‖g - P‖ := norm_mul_le _ _
        _ ≤ ‖a‖ * 1 := by gcongr; exact proj_norm hgP
        _ = _ := mul_one _
    have h4 : ((χ - φ) (star (a * (g - P)) * (a * (g - P)))).re ≤ (χ 1).re * ‖a‖ ^ 2 := by
      refine h2.trans ?_
      have h5 : ((χ - φ) 1).re ≤ (χ 1).re := by
        have := hφp.re_nonneg (.one M)
        rw [ContinuousLinearMap.sub_apply, Complex.sub_re]; linarith
      gcongr
    have h6 : ((χ - φ) P).re ≤ κ * (χ g).re := by
      rw [ContinuousLinearMap.sub_apply, Complex.sub_re]; linarith
    have h7 : 0 ≤ ((χ - φ) (star (a * (g - P)) * (a * (g - P)))).re := (Complex.le_def.1 (hχφ _)).1
    calc _ ≤ (κ * (χ g).re) * ((χ 1).re * ‖a‖ ^ 2) :=
          mul_le_mul h6 h4 h7 (by positivity)
      _ = _ := by ring
  have : χ (P * a * (g - P)) = φ (P * a * (g - P)) + (χ - φ) (P * a * (g - P)) := by
    rw [ContinuousLinearMap.sub_apply]; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  linarith

lemma nc (hF : PD F) (h3 : T3 M) {χ : M →L[ℂ] ℂ} (hχ : χ ∈ F) (pos : Pos χ) {g : M}
    (hg : IsStarProjection g) (h0 : 0 < (χ g).re) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsStarProjection P ∧ P * g = P ∧ (χ P).re ≤ 3 / 4 * (χ g).re ∧ (χ (g - P)).re ≤ 3 / 4 * (χ g).re ∧
      ∀ a, ‖χ (P * a * (g - P))‖ ≤ ε * ‖a‖ := by
  have h1 : 0 < (χ 1).re := h0.trans_le (pos.mono_re hg (.one M) (mul_one _))
  let κ : ℝ := min 1 (ε ^ 2 / (4 * ((χ g).re * (χ 1).re)))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  obtain ⟨x, hx, h2, h4⟩ := split1 hF h3 hχ pos hg h0 hκ (min_le_left _ _)
  refine ⟨x.1, hx.proj, hx.le, h4, by rw [map_sub, Complex.sub_re]; linarith, fun a => ?_⟩
  refine (offd pos hg hκ hx a).trans ?_
  gcongr
  have h5 : κ ≤ ε ^ 2 / (4 * ((χ g).re * (χ 1).re)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h5
  have h6 : √(κ * (χ g).re * (χ 1).re) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith

lemma halfK (hF : PD F) (h3 : T3 M) {χ : M →L[ℂ] ℂ} (hχ : χ ∈ F) (pos : Pos χ) (K : ℕ) :
    ∀ {g : M} (_ : IsStarProjection g) {ε : ℝ} (_ : 0 < ε) {t : ℝ} (_ : 0 ≤ t) (_ : t ≤ (χ g).re),
    ∃ q, IsStarProjection q ∧ q * g = q ∧ |(χ q).re - t| ≤ (3 / 4) ^ K * (χ g).re ∧
      ∀ a, ‖χ (q * a * (g - q))‖ ≤ ε * ‖a‖ := by
  induction K with
  | zero =>
    intro g hg ε hε t ht0 ht1
    refine ⟨0, .zero M, zero_mul _, ?_, fun a => ?_⟩
    · rw [map_zero, Complex.zero_re, zero_sub, abs_neg, abs_of_nonneg ht0, pow_zero, one_mul]; exact ht1
    · rw [zero_mul, zero_mul, map_zero, norm_zero]; positivity
  | succ K ih =>
    intro g hg ε hε t ht0 ht1
    by_cases h0 : (χ g).re = 0
    · refine ⟨0, .zero M, zero_mul _, ?_, fun a => ?_⟩
      · rw [h0] at ht1 ⊢
        rw [le_antisymm ht1 ht0]; simp
      · rw [zero_mul, zero_mul, map_zero, norm_zero]; positivity
    have h0' : 0 < (χ g).re := lt_of_le_of_ne (pos.re_nonneg hg) (Ne.symm h0)
    obtain ⟨P, hP, hPg, hP1, hP2, hP3⟩ := nc hF h3 hχ pos hg h0' (half_pos hε)
    obtain ⟨hgP, hgP'⟩ := sub_proj hP hg hPg
    have hPP : P * P = P := hP.1
    have hgg : g * g = g := hg.1
    have nbd : ∀ x y : M, ‖y‖ ≤ 1 → ε / 2 * ‖x * y‖ ≤ ε / 2 * ‖x‖ := by
      intro x y hy
      have : ‖x * y‖ ≤ ‖x‖ * 1 := (norm_mul_le _ _).trans (by gcongr)
      rw [mul_one] at this; gcongr
    have nbd' : ∀ x y : M, ‖y‖ ≤ 1 → ε / 2 * ‖y * x‖ ≤ ε / 2 * ‖x‖ := by
      intro x y hy
      have : ‖y * x‖ ≤ 1 * ‖x‖ := (norm_mul_le _ _).trans (by gcongr)
      rw [one_mul] at this; gcongr
    rcases le_total t (χ P).re with ht | ht
    · obtain ⟨q, hq, hqP, hq1, hq2⟩ := ih hP (half_pos hε) ht0 ht
      have hPq := (sub_proj hq hP hqP).2
      refine ⟨q, hq, by rw [← hqP, mul_assoc, hPg], ?_, fun a => ?_⟩
      · refine hq1.trans ?_
        rw [pow_succ, mul_assoc]; gcongr
      · have e : q * a * (g - q) = q * a * (P - q) + P * (q * a) * (g - P) := by
          rw [← mul_assoc P, hPq, ← mul_add]; congr 1; abel
        rw [e, map_add]
        refine (norm_add_le _ _).trans ?_
        have h1 := hq2 a
        have h2 := (hP3 (q * a)).trans (nbd' a q (proj_norm hq))
        linarith
    · have hmap : (χ (g - P)).re = (χ g).re - (χ P).re := by rw [map_sub, Complex.sub_re]
      obtain ⟨q, hq, hqP, hq1, hq2⟩ := ih hgP (half_pos hε) (t := t - (χ P).re) (by linarith) (by linarith)
      have hPq := (sub_proj hq hgP hqP).2
      have o1 : q * P = 0 := by
        rw [← hqP, mul_assoc, sub_mul, hgP', hPP, sub_self, mul_zero]
      obtain ⟨hs, o2⟩ := add_proj hq hP o1
      have hqg : q * g = q := by
        have : (g - P) * g = g - P := by rw [sub_mul, hgg, hPg]
        rw [← hqP, mul_assoc, this]
      refine ⟨q + P, hs, by rw [add_mul, hqg, hPg], ?_, fun a => ?_⟩
      · rw [map_add, Complex.add_re, show (χ q).re + (χ P).re - t = (χ q).re - (t - (χ P).re) by ring]
        refine hq1.trans ?_
        rw [pow_succ, mul_assoc]; gcongr
      · have hs' := (sub_proj hs hg (by rw [add_mul, hqg, hPg])).1
        have e0 : (g - (q + P)) * (g - P) = g - (q + P) := by
          rw [mul_sub, sub_mul, sub_mul, hgg, hgP', add_mul, add_mul, hqg, hPg, o1, hPP]; abel
        have e : (q + P) * a * (g - (q + P)) = q * a * (g - P - q) + P * (a * (g - (q + P))) * (g - P) := by
          rw [mul_assoc P, mul_assoc a, e0, add_mul, add_mul, ← mul_assoc P]
          congr 2; abel
        rw [e, map_add]
        refine (norm_add_le _ _).trans ?_
        have h1 := hq2 a
        have h2 := (hP3 (a * (g - (q + P)))).trans (nbd a _ (proj_norm hs'))
        linarith
end R1
end X413
end PartR

section PartS
open Filter Topology
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
section S1
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

lemma Pos.corner {χ : M →L[ℂ] ℂ} (pos : Pos χ) {q : M} (hq : IsStarProjection q) : Pos (lm q (rm q χ)) := by
  intro a
  rw [lm_apply, rm_apply, show q * (star a * a) * q = star (a * q) * (a * q) by
    simp [show star q = q from hq.2, mul_assoc]]
  exact pos _

lemma Pos.smul {χ : M →L[ℂ] ℂ} (pos : Pos χ) {r : ℝ} (hr : 0 ≤ r) : Pos ((r : ℂ) • χ) := fun a =>
  mul_nonneg (by exact_mod_cast hr) (pos a)

lemma half (hF : PD F) (h3 : T3 M) {χ : M →L[ℂ] ℂ} (hχ : χ ∈ F) (pos : Pos χ) {g : M}
    (hg : IsStarProjection g) (hs : ∀ x, χ (g * x * g) = χ x) (h0 : 0 < (χ g).re) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, IsStarProjection q ∧ q * g = q ∧ ∃ χ' ∈ F, Pos χ' ∧ (∀ x, χ' (g * x * g) = χ' x) ∧
      (∀ x, χ' (q * x) = χ' (x * q)) ∧ (χ' q).re = (χ g).re / 2 ∧ (χ' (g - q)).re = (χ g).re / 2 ∧
      ‖χ' - χ‖ ≤ ε := by
  set m := (χ g).re with hm
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < min (1 / 4) (ε / (4 * m)) by positivity)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  have hK1 := hK.trans_le (min_le_left _ _)
  have hK2 := hK.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hK2
  obtain ⟨q, hq, hqg, hq1, hq2⟩ := halfK hF h3 hχ pos K hg (show 0 < ε / 4 by positivity)
    (show 0 ≤ m / 2 by positivity) (show m / 2 ≤ m by linarith)
  obtain ⟨hr, hgq⟩ := sub_proj hq hg hqg
  have hgg : g * g = g := hg.1
  have hqq : q * q = q := hq.1
  set r := g - q with hrdef
  have hgr : g * r = r := by rw [hrdef, mul_sub, hgg, hgq]
  have hrg : r * g = r := by rw [hrdef, sub_mul, hgg, hqg]
  have hqr : q * r = 0 := by rw [hrdef, mul_sub, hqg, hqq, sub_self]
  have hrq : r * q = 0 := by rw [hrdef, sub_mul, hgq, hqq, sub_self]
  have hrr : r * r = r := hr.1
  have hsum : (χ q).re + (χ r).re = m := by rw [hrdef, map_sub, Complex.sub_re]; ring
  have hsmall : (3 / 4) ^ K * m < 1 / 4 * m := by gcongr
  rw [abs_le] at hq1
  have pq : 0 < (χ q).re := by linarith [hq1.1]
  have pr : 0 < (χ r).re := by linarith [hq1.2]
  set α := m / 2 / (χ q).re with hα
  set β := m / 2 / (χ r).re with hβ
  have hαq : α * (χ q).re = m / 2 := by rw [hα]; field_simp
  have hβr : β * (χ r).re = m / 2 := by rw [hβ]; field_simp
  let χ' : M →L[ℂ] ℂ := (α : ℂ) • lm q (rm q χ) + (β : ℂ) • lm r (rm r χ)
  have hχ' : ∀ x, χ' x = (α : ℂ) * χ (q * x * q) + (β : ℂ) * χ (r * x * r) := fun x => rfl
  refine ⟨q, hq, hqg, χ', F.add_mem (F.smul_mem _ (hF.lm_mem _ (hF.rm_mem _ hχ)))
    (F.smul_mem _ (hF.lm_mem _ (hF.rm_mem _ hχ))),
    ((pos.corner hq).smul (by positivity)).add ((pos.corner hr).smul (by positivity)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hχ', hχ', show q * (g * x * g) * q = (q * g) * x * (g * q) by simp only [mul_assoc],
      show r * (g * x * g) * r = (r * g) * x * (g * r) by simp only [mul_assoc], hqg, hgq, hrg, hgr]
  · intro x
    rw [hχ', hχ', show q * (q * x) * q = (q * q) * x * q by simp only [mul_assoc],
      show r * (q * x) * r = (r * q) * x * r by simp only [mul_assoc],
      show q * (x * q) * q = q * x * (q * q) by simp only [mul_assoc],
      show r * (x * q) * r = r * x * (q * r) by simp only [mul_assoc], hqq, hrq, hqr]
    simp
  · rw [hχ', hqq, hqq, hrq, zero_mul, map_zero, mul_zero, add_zero, Complex.re_ofReal_mul, hαq]
  · rw [hχ', hqr, zero_mul, map_zero, mul_zero, zero_add, hrr, hrr, Complex.re_ofReal_mul, hβr]
  · refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x => ?_
    have e : (χ' - χ) x = ((α - 1 : ℝ) : ℂ) * lm q (rm q χ) x + ((β - 1 : ℝ) : ℂ) * lm r (rm r χ) x
        - χ (q * x * r) - χ (r * x * q) := by
      have e1 : χ x = χ (q * x * q) + χ (r * x * r) + χ (q * x * r) + χ (r * x * q) := by
        rw [← hs x, ← map_add, ← map_add, ← map_add]
        congr 1
        have : g = q + r := by rw [hrdef]; abel
        rw [this]; noncomm_ring
      rw [ContinuousLinearMap.sub_apply, hχ', e1]
      simp only [lm_apply, rm_apply]; push_cast; ring
    have n1 : ‖((α - 1 : ℝ) : ℂ) * lm q (rm q χ) x‖ ≤ |(χ q).re - m / 2| * ‖x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖lm q (rm q χ) x‖ ≤ (χ q).re * ‖x‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        refine (pos.corner hq).norm.trans ?_
        rw [lm_apply, rm_apply, mul_one, hqq]
      calc _ ≤ |α - 1| * ((χ q).re * ‖x‖) := by gcongr
        _ = |(α - 1) * (χ q).re| * ‖x‖ := by rw [abs_mul, abs_of_pos pq]; ring
        _ = _ := by rw [sub_mul, hαq, one_mul, abs_sub_comm]
    have n2 : ‖((β - 1 : ℝ) : ℂ) * lm r (rm r χ) x‖ ≤ |(χ q).re - m / 2| * ‖x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖lm r (rm r χ) x‖ ≤ (χ r).re * ‖x‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        refine (pos.corner hr).norm.trans ?_
        rw [lm_apply, rm_apply, mul_one, hrr]
      calc _ ≤ |β - 1| * ((χ r).re * ‖x‖) := by gcongr
        _ = |(β - 1) * (χ r).re| * ‖x‖ := by rw [abs_mul, abs_of_pos pr]; ring
        _ = _ := by rw [sub_mul, hβr, one_mul]; congr 2; linarith
    have n3 := hq2 x
    have n4 : ‖χ (r * x * q)‖ ≤ ε / 4 * ‖x‖ := by
      have := hq2 (star x)
      rw [norm_star] at this
      have h1 := pos.herm (q * star x * r)
      rw [star_mul, star_mul, star_star, hq.2, hr.2, ← mul_assoc] at h1
      rw [h1, norm_star]; exact this
    have n5 : |(χ q).re - m / 2| ≤ ε / 4 := by
      rw [abs_le]; constructor <;> linarith [hq1.1, hq1.2]
    have n6 : |(χ q).re - m / 2| * ‖x‖ ≤ ε / 4 * ‖x‖ := by gcongr
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
    linarith
end S1
end X413
end PartS

section PartT
open Filter Topology Finset
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
section T1
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

structure Lv (F : Submodule ℂ (M →L[ℂ] ℂ)) (n : ℕ) (Ω : M →L[ℂ] ℂ) (p : ℕ → M) : Prop where
  mem : Ω ∈ F
  pos : Pos Ω
  proj : ∀ k < 2 ^ n, IsStarProjection (p k)
  orth : ∀ j < 2 ^ n, ∀ k < 2 ^ n, j ≠ k → p j * p k = 0
  sum : ∑ k ∈ range (2 ^ n), p k = 1
  comm : ∀ k < 2 ^ n, ∀ x, Ω (p k * x) = Ω (x * p k)
  mass : ∀ k < 2 ^ n, (Ω (p k)).re = (1 / 2) ^ n

lemma sum_two {A : Type*} [AddCommMonoid A] (f : ℕ → A) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ k ∈ range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma Lv.next (hF : PD F) (h3 : T3 M) {n : ℕ} {Ω : M →L[ℂ] ℂ} {p : ℕ → M} (L : Lv F n Ω p)
    {ε : ℝ} (hε : 0 < ε) : ∃ (Ω' : M →L[ℂ] ℂ) (p' : ℕ → M), Lv F (n + 1) Ω' p' ∧
      (∀ k < 2 ^ n, p' (2 * k) + p' (2 * k + 1) = p k) ∧ ‖Ω' - Ω‖ ≤ ε := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ∀ k, ∃ (q : M) (A : M →L[ℂ] ℂ), k < 2 ^ n → IsStarProjection q ∧ q * p k = q ∧ A ∈ F ∧ Pos A ∧
      (∀ x, A (p k * x * p k) = A x) ∧ (∀ x, A (q * x) = A (x * q)) ∧ (A q).re = (1 / 2) ^ (n + 1) ∧
      (A (p k - q)).re = (1 / 2) ^ (n + 1) ∧ ‖A - lm (p k) (rm (p k) Ω)‖ ≤ ε / 2 ^ n := by
    intro k
    by_cases hk : k < 2 ^ n
    · have hp := L.proj k hk
      have hpp : p k * p k = p k := hp.1
      have hm : (lm (p k) (rm (p k) Ω) (p k)).re = (1 / 2) ^ n := by
        rw [lm_apply, rm_apply, hpp, hpp]; exact L.mass k hk
      obtain ⟨q, hq, hqg, A, hA, hAp, hAs, hAc, hA1, hA2, hA3⟩ := half hF h3
        (χ := lm (p k) (rm (p k) Ω)) (hF.lm_mem _ (hF.rm_mem _ L.mem)) (L.pos.corner hp) hp
        (fun x => by
          simp only [lm_apply, rm_apply]
          rw [show p k * (p k * x * p k) * p k = (p k * p k) * x * (p k * p k) by simp only [mul_assoc], hpp])
        (by rw [hm]; positivity) (ε := ε / 2 ^ n) (by positivity)
      refine ⟨q, A, fun _ => ⟨hq, hqg, hA, hAp, hAs, hAc, ?_, ?_, hA3⟩⟩
      · rw [hA1, hm, pow_succ]; ring
      · rw [hA2, hm, pow_succ]; ring
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose q A h using h1
  have hpq : ∀ k < 2 ^ n, p k * q k = q k := fun k hk => (sub_proj (h k hk).1 (L.proj k hk) (h k hk).2.1).2
  have hpp : ∀ k < 2 ^ n, p k * p k = p k := fun k hk => (L.proj k hk).1
  let Ω' : M →L[ℂ] ℂ := ∑ k ∈ range (2 ^ n), A k
  have hΩ' : ∀ x, Ω' x = ∑ k ∈ range (2 ^ n), A k x := fun x => by simp [Ω']
  have z1 : ∀ j < 2 ^ n, ∀ y, p j * y = y → Ω' y = A j y := by
    intro j hj y hy
    rw [hΩ', sum_eq_single_of_mem j (mem_range.2 hj)]
    intro k hk hkj
    rw [mem_range] at hk
    rw [← (h k hk).2.2.2.2.1 y, ← hy, ← mul_assoc, L.orth k hk j hj hkj, zero_mul, zero_mul, map_zero]
  have z2 : ∀ j < 2 ^ n, ∀ y, y * p j = y → Ω' y = A j y := by
    intro j hj y hy
    rw [hΩ', sum_eq_single_of_mem j (mem_range.2 hj)]
    intro k hk hkj
    rw [mem_range] at hk
    rw [← (h k hk).2.2.2.2.1 y, ← hy, mul_assoc, mul_assoc, L.orth j hj k hk hkj.symm, mul_zero, mul_zero, map_zero]
  have hAp1 : ∀ k < 2 ^ n, ∀ x, A k (p k * x) = A k x := fun k hk x => by
    rw [← (h k hk).2.2.2.2.1 (p k * x), ← mul_assoc, hpp k hk, (h k hk).2.2.2.2.1]
  have hAp2 : ∀ k < 2 ^ n, ∀ x, A k (x * p k) = A k x := fun k hk x => by
    rw [← (h k hk).2.2.2.2.1 (x * p k), mul_assoc, mul_assoc, hpp k hk, ← mul_assoc, (h k hk).2.2.2.2.1]
  let p' : ℕ → M := fun j => if j % 2 = 0 then q (j / 2) else p (j / 2) - q (j / 2)
  have e0 : ∀ k, p' (2 * k) = q k := fun k => by simp [p']
  have e1 : ∀ k, p' (2 * k + 1) = p k - q k := fun k => by
    have : (2 * k + 1) / 2 = k := by omega
    simp [p', this]
  have hcase : ∀ j < 2 ^ (n + 1), ∃ k < 2 ^ n, j = 2 * k ∨ j = 2 * k + 1 := by
    intro j hj
    rw [pow_succ] at hj
    exact ⟨j / 2, by omega, by omega⟩
  -- each new projection
  have hP : ∀ k < 2 ^ n, ∀ s, (s = q k ∨ s = p k - q k) → IsStarProjection s ∧ p k * s = s ∧ s * p k = s ∧
      (∀ x, A k (s * x) = A k (x * s)) ∧ (A k s).re = (1 / 2) ^ (n + 1) := by
    intro k hk s hs
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h k hk
    rcases hs with rfl | rfl
    · exact ⟨a1, hpq k hk, a2, a6, a7⟩
    · refine ⟨(sub_proj a1 (L.proj k hk) a2).1, by rw [mul_sub, hpp k hk, hpq k hk],
        by rw [sub_mul, hpp k hk, a2], fun x => ?_, a8⟩
      rw [sub_mul, mul_sub, map_sub, map_sub, hAp1 k hk, hAp2 k hk, a6]
  have hsp : ∀ j < 2 ^ (n + 1), ∃ k < 2 ^ n, (j = 2 * k ∨ j = 2 * k + 1) ∧ (p' j = q k ∨ p' j = p k - q k) := by
    intro j hj
    obtain ⟨k, hk, hk'⟩ := hcase j hj
    refine ⟨k, hk, hk', ?_⟩
    rcases hk' with rfl | rfl
    · left; exact e0 k
    · right; exact e1 k
  refine ⟨Ω', p', ⟨F.sum_mem fun k hk => (h k (mem_range.1 hk)).2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a
    rw [hΩ']
    exact sum_nonneg fun k hk => (h k (mem_range.1 hk)).2.2.2.1 a
  · intro j hj
    obtain ⟨k, hk, -, hk'⟩ := hsp j hj
    exact (hP k hk _ hk').1
  · intro i hi j hj hij
    obtain ⟨k, hk, hk1, hk'⟩ := hsp i hi
    obtain ⟨l, hl, hl1, hl'⟩ := hsp j hj
    by_cases hkl : k = l
    · subst hkl
      have o1 : q k * (p k - q k) = 0 := by rw [mul_sub, (h k hk).2.1, show q k * q k = q k from (h k hk).1.1, sub_self]
      have o2 : (p k - q k) * q k = 0 := by rw [sub_mul, hpq k hk, show q k * q k = q k from (h k hk).1.1, sub_self]
      rcases hk1 with rfl | rfl <;> rcases hl1 with rfl | rfl
      · exact absurd rfl hij
      · rw [e0, e1, o1]
      · rw [e0, e1, o2]
      · exact absurd rfl hij
    · rw [← (hP k hk _ hk').2.2.1, ← (hP l hl _ hl').2.1, mul_assoc, ← mul_assoc (p k), L.orth k hk l hl hkl,
        zero_mul, mul_zero]
  · rw [pow_succ, mul_comm, sum_two, ← L.sum]
    refine sum_congr rfl fun k _ => ?_
    rw [e0, e1]; abel
  · intro j hj x
    obtain ⟨k, hk, -, hk'⟩ := hsp j hj
    obtain ⟨b1, b2, b3, b4, b5⟩ := hP k hk _ hk'
    rw [z1 k hk _ (by rw [← mul_assoc, b2]), z2 k hk _ (by rw [mul_assoc, b3]), b4]
  · intro j hj
    obtain ⟨k, hk, -, hk'⟩ := hsp j hj
    obtain ⟨b1, b2, b3, b4, b5⟩ := hP k hk _ hk'
    rw [z1 k hk _ b2, b5]
  · intro k _
    rw [e0, e1]; abel
  · have : Ω' - Ω = ∑ k ∈ range (2 ^ n), (A k - lm (p k) (rm (p k) Ω)) := by
      rw [sum_sub_distrib]
      congr 1
      ext x
      rw [ContinuousLinearMap.sum_apply]
      conv_lhs => rw [← one_mul x, ← L.sum, sum_mul, map_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [lm_apply, rm_apply, mul_assoc, L.comm k hk (x * p k), mul_assoc, hpp k hk, L.comm k hk]
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun k hk => (h k (mem_range.1 hk)).2.2.2.2.2.2.2.2).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast
    rw [mul_div_cancel₀ _ hN.ne']

lemma tree (hF : PD F) (h3 : T3 M) {Ω₀ : M →L[ℂ] ℂ} (h0 : Ω₀ ∈ F) (pos : Pos Ω₀) (h1 : (Ω₀ 1).re = 1) :
    ∃ Ω ∈ F, Pos Ω ∧ ∃ p : ℕ → ℕ → M, (∀ n, ∀ k < 2 ^ n, IsStarProjection (p n k)) ∧
      (∀ n, ∀ j < 2 ^ n, ∀ k < 2 ^ n, j ≠ k → p n j * p n k = 0) ∧
      (∀ n, ∀ k < 2 ^ n, p (n + 1) (2 * k) + p (n + 1) (2 * k + 1) = p n k) ∧
      (∀ n, ∀ k < 2 ^ n, ∀ x, Ω (p n k * x) = Ω (x * p n k)) ∧
      (∀ n, ∀ k < 2 ^ n, Ω (p n k) = ((1 / 2) ^ n : ℝ)) ∧ (∀ n, ∑ k ∈ range (2 ^ n), p n k = 1) := by
  let T : ℕ → Type u := fun n => {x : (M →L[ℂ] ℂ) × (ℕ → M) // Lv F n x.1 x.2}
  have hnx : ∀ n (x : T n), ∃ y : T (n + 1), (∀ k < 2 ^ n, y.1.2 (2 * k) + y.1.2 (2 * k + 1) = x.1.2 k) ∧
      ‖y.1.1 - x.1.1‖ ≤ (1 / 2) ^ n := by
    intro n x
    obtain ⟨Ω', p', a, b, c⟩ := x.2.next hF h3 (ε := (1 / 2) ^ n) (by positivity)
    exact ⟨⟨(Ω', p'), a⟩, b, c⟩
  choose nx n1 n2 using hnx
  let x0 : T 0 := ⟨(Ω₀, fun _ => 1), ⟨h0, pos, fun k _ => .one M, fun j hj k hk hjk => by
      simp only [pow_zero, Nat.lt_one_iff] at hj hk; exact absurd (hj.trans hk.symm) hjk,
    by simp, fun k _ x => by simp, fun k _ => by simpa using h1⟩⟩
  let s : ∀ n, T n := fun n => Nat.rec x0 nx n
  have hs : ∀ n, s (n + 1) = nx n (s n) := fun n => rfl
  let W : ℕ → M →L[ℂ] ℂ := fun n => (s n).1.1
  let p : ℕ → ℕ → M := fun n => (s n).1.2
  have hL : ∀ n, Lv F n (W n) (p n) := fun n => (s n).2
  have hp : ∀ n, ∀ k < 2 ^ n, p (n + 1) (2 * k) + p (n + 1) (2 * k + 1) = p n k := fun n => n1 n (s n)
  have hW : ∀ n, ‖W (n + 1) - W n‖ ≤ (1 / 2) ^ n := fun n => n2 n (s n)
  have hc : CauchySeq W := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n => ?_
    rw [dist_comm, dist_eq_norm, one_mul]; exact hW n
  obtain ⟨Ω, hΩ⟩ := cauchySeq_tendsto_of_complete hc
  have key : ∀ d n, ∀ k < 2 ^ n, (∀ x, W (n + d) (p n k * x) = W (n + d) (x * p n k)) ∧
      (W (n + d) (p n k)).re = (1 / 2) ^ n := by
    intro d
    induction d with
    | zero => intro n k hk; exact ⟨(hL n).comm k hk, (hL n).mass k hk⟩
    | succ d ih =>
      intro n k hk
      have k1 : 2 * k < 2 ^ (n + 1) := by rw [pow_succ]; omega
      have k2 : 2 * k + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
      obtain ⟨a1, a2⟩ := ih (n + 1) _ k1
      obtain ⟨b1, b2⟩ := ih (n + 1) _ k2
      rw [show n + (d + 1) = n + 1 + d by ring]
      refine ⟨fun x => ?_, ?_⟩
      · rw [← hp n k hk, add_mul, mul_add, map_add, map_add, a1, b1]
      · rw [← hp n k hk, map_add, Complex.add_re, a2, b2, pow_succ]; ring
  have ht : ∀ n x, Tendsto (fun d => W (n + d) x) atTop (𝓝 (Ω x)) := by
    intro n x
    have h1 : Tendsto (fun n => W n x) atTop (𝓝 (Ω x)) :=
      ((ContinuousLinearMap.apply ℂ ℂ x).continuous.tendsto Ω).comp hΩ
    exact (h1.comp (tendsto_add_atTop_nat n)).congr fun d => by simp only [Function.comp]; rw [add_comm]
  have hpos : Pos Ω := Pos.lim hΩ fun n => (hL n).pos
  refine ⟨Ω, hF.closed.mem_of_tendsto hΩ (Eventually.of_forall fun n => (hL n).mem), hpos,
    p, fun n => (hL n).proj, fun n => (hL n).orth, hp, ?_, ?_, fun n => (hL n).sum⟩
  · intro n k hk x
    exact tendsto_nhds_unique (ht n _) ((ht n _).congr fun d => ((key d n k hk).1 x).symm)
  · intro n k hk
    rw [hpos.im ((hL n).proj k hk)]
    congr 1
    refine tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (ht n _)) ?_
    refine tendsto_const_nhds.congr fun d => ((key d n k hk).2).symm
end T1
end X413
end PartT

section PartU
open Filter Topology Finset MeasureTheory
namespace X413
section U1
lemma sum_two' {A : Type*} [AddCommMonoid A] (f : ℕ → A) (N : ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ k ∈ range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma limiso {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : ℕ → V →ₗ[ℂ] E) (hT : ∀ n v, ‖T n v‖ ≤ ‖v‖) (D : Set V) (hD : Dense D)
    (h : ∀ v ∈ D, ∃ N, ∀ n ≥ N, T n v = T N v ∧ ‖T N v‖ = ‖v‖) : Nonempty (V →ₗᵢ[ℂ] E) := by
  have hc : ∀ v, CauchySeq fun n => T n v := by
    intro v
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨d, hd, hdv⟩ := hD.exists_dist_lt v (half_pos hε)
    obtain ⟨N, hN⟩ := h d hd
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm] at hdv ⊢
    have e : T n v - T N v = T n (v - d) - T N (v - d) := by
      rw [map_sub, map_sub, (hN n hn).1]; abel
    rw [e]
    calc _ ≤ ‖T n (v - d)‖ + ‖T N (v - d)‖ := norm_sub_le _ _
      _ ≤ ‖v - d‖ + ‖v - d‖ := add_le_add (hT _ _) (hT _ _)
      _ < ε := by linarith
  choose L hL using fun v => cauchySeq_tendsto_of_complete (hc v)
  refine ⟨⟨⟨⟨L, fun v w => ?_⟩, fun c v => ?_⟩, fun v => ?_⟩⟩
  · exact tendsto_nhds_unique (hL (v + w)) (((hL v).add (hL w)).congr fun n => (map_add _ _ _).symm)
  · exact tendsto_nhds_unique (hL (c • v)) (((hL v).const_smul c).congr fun n => (map_smul _ _ _).symm)
  · change ‖L v‖ = ‖v‖
    refine tendsto_nhds_unique (hL v).norm ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨d, hd, hdv⟩ := hD.exists_dist_lt v (half_pos hε)
    obtain ⟨N, hN⟩ := h d hd
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm] at hdv
    rw [Real.dist_eq]
    have e1 : ‖T n d‖ = ‖d‖ := by rw [(hN n hn).1, (hN n hn).2]
    have e2 := abs_norm_sub_norm_le (T n v) (T n d)
    rw [← map_sub, e1] at e2
    have e3 := abs_norm_sub_norm_le d v
    rw [norm_sub_rev] at e3
    calc |‖T n v‖ - ‖v‖| ≤ |‖T n v‖ - ‖d‖| + |‖d‖ - ‖v‖| := abs_sub_le _ _ _
      _ ≤ ‖v - d‖ + ‖v - d‖ := add_le_add (e2.trans (hT _ _)) e3
      _ < ε := by linarith

noncomputable abbrev mu : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
def II (n k : ℕ) : Set ℝ := {t | ⌊(2 : ℝ) ^ n * t⌋₊ = k}

lemma II_meas (n k : ℕ) : MeasurableSet (II n k) := by
  have : Measurable fun t : ℝ => ⌊(2 : ℝ) ^ n * t⌋₊ := Nat.measurable_floor.comp (by fun_prop)
  exact this (measurableSet_singleton k)

lemma mu_II {n k : ℕ} (hk : k < 2 ^ n) : mu.real (II n k) = (1 / 2) ^ n := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk
  have h1 : II n k ∩ Set.Ioo 0 1 ⊆ Set.Ico ((k : ℝ) / 2 ^ n) ((k + 1) / 2 ^ n) := by
    rintro t ⟨h1, h2, h3⟩
    have h1' : ⌊(2 : ℝ) ^ n * t⌋₊ = k := h1
    rw [Nat.floor_eq_iff (by positivity)] at h1'
    exact ⟨by rw [div_le_iff₀ hN]; linarith [h1'.1], by rw [lt_div_iff₀ hN]; linarith [h1'.2]⟩
  have h2 : Set.Ioo ((k : ℝ) / 2 ^ n) ((k + 1) / 2 ^ n) ⊆ II n k ∩ Set.Ioo 0 1 := by
    rintro t ⟨h1, h2⟩
    have h0 : 0 < t := lt_of_le_of_lt (by positivity) h1
    rw [div_lt_iff₀ hN] at h1
    rw [lt_div_iff₀ hN] at h2
    refine ⟨?_, h0, by nlinarith⟩
    change ⌊(2 : ℝ) ^ n * t⌋₊ = k
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  have e : ((k : ℝ) + 1) / 2 ^ n - k / 2 ^ n = (1 / 2) ^ n := by rw [one_div, inv_pow]; field_simp; ring
  have h3 : volume (II n k ∩ Set.Ioo 0 1) = ENNReal.ofReal ((1 / 2) ^ n) := by
    refine le_antisymm ((measure_mono h1).trans ?_) (le_trans ?_ (measure_mono h2))
    · rw [Real.volume_Ico, e]
    · rw [Real.volume_Ioo, e]
  rw [Measure.real, Measure.restrict_apply (II_meas n k), h3, ENNReal.toReal_ofReal (by positivity)]

lemma split_int {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ) {f : ℝ → G} (hf : Integrable f mu) :
    ∫ t, f t ∂mu = ∑ k ∈ range (2 ^ n), ∫ t in II n k, f t ∂mu := by
  rw [← integral_biUnion_finset _ (fun k _ => II_meas n k) ?_ (fun k _ => hf.integrableOn)]
  · symm
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht h => ?_)
    exfalso
    refine h ?_
    simp only [Set.mem_iUnion, mem_range]
    refine ⟨⌊(2 : ℝ) ^ n * t⌋₊, ?_, rfl⟩
    rw [Nat.floor_lt (by have := ht.1; positivity)]
    push_cast
    have := ht.2
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    exact hij (h1.symm.trans h2)
end U1
end X413
end PartU

section PartV
open Filter Topology Finset MeasureTheory
namespace X413
section V1
lemma L1norm (v : Lp ℂ 1 mu) : ‖v‖ = ∫ t, ‖v t‖ ∂mu := L1.norm_eq_integral_norm v
lemma L1int (v : Lp ℂ 1 mu) : Integrable v mu := L1.integrable_coeFn v

def IsSt (n : ℕ) (c : ℕ → ℂ) (v : Lp ℂ 1 mu) : Prop := v =ᵐ[mu] fun t => c ⌊(2 : ℝ) ^ n * t⌋₊

lemma st_int {n : ℕ} {c : ℕ → ℂ} {v : Lp ℂ 1 mu} (h : IsSt n c v) {k : ℕ} (hk : k < 2 ^ n) :
    ∫ t in II n k, v t ∂mu = ((1 / 2) ^ n : ℝ) • c k := by
  have h1 : ∫ t in II n k, v t ∂mu = ∫ t in II n k, c k ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (II_meas n k)] with t h1 h2
    rw [h1, show ⌊(2 : ℝ) ^ n * t⌋₊ = k from h2]
  rw [h1, setIntegral_const, mu_II hk]

lemma st_norm {n : ℕ} {c : ℕ → ℂ} {v : Lp ℂ 1 mu} (h : IsSt n c v) :
    ‖v‖ = (1 / 2) ^ n * ∑ k ∈ range (2 ^ n), ‖c k‖ := by
  rw [L1norm, split_int n (L1int v).norm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h1 : ∫ t in II n k, ‖v t‖ ∂mu = ∫ t in II n k, ‖c k‖ ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (II_meas n k)] with t h1 h2
    rw [h1, show ⌊(2 : ℝ) ^ n * t⌋₊ = k from h2]
  rw [h1, setIntegral_const, mu_II (mem_range.1 hk), smul_eq_mul]

lemma st_up {n : ℕ} {c : ℕ → ℂ} {v : Lp ℂ 1 mu} (h : IsSt n c v) : IsSt (n + 1) (fun j => c (j / 2)) v := by
  refine h.trans (Eventually.of_forall fun t => ?_)
  simp only
  congr 1
  have := Nat.floor_div_natCast ((2 : ℝ) ^ (n + 1) * t) 2
  rw [← this]; congr 1; rw [pow_succ]; push_cast; ring

lemma st_mem (n : ℕ) (g : BoundedContinuousFunction ℝ ℂ) :
    MemLp (fun t : ℝ => g ((⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / 2 ^ n)) 1 mu := by
  refine MemLp.of_bound ?_ ‖g‖ (Eventually.of_forall fun t => g.norm_coe_le_norm _)
  have h1 : Measurable fun t : ℝ => ⌊(2 : ℝ) ^ n * t⌋₊ := Nat.measurable_floor.comp (by fun_prop)
  have h2 : Measurable fun k : ℕ => g ((k : ℝ) / 2 ^ n) := measurable_from_top
  exact (h2.comp h1).aestronglyMeasurable

lemma st_dense : Dense {v : Lp ℂ 1 mu | ∃ n c, IsSt n c v} := by
  have h0 := BoundedContinuousFunction.toLp_denseRange ℂ mu ℂ (p := 1) ENNReal.one_ne_top
  rw [← dense_closure]
  refine h0.mono ?_
  rintro _ ⟨g, rfl⟩
  let G : ℕ → Lp ℂ 1 mu := fun n => (st_mem n g).toLp
  have hG : ∀ n, G n ∈ {v : Lp ℂ 1 mu | ∃ n c, IsSt n c v} := fun n =>
    ⟨n, fun k => g ((k : ℝ) / 2 ^ n), (st_mem n g).coeFn_toLp⟩
  refine mem_closure_of_tendsto (b := atTop) (f := G) ?_ (Eventually.of_forall hG)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ n, ‖G n - BoundedContinuousFunction.toLp 1 mu ℂ g‖
      = ∫ t, ‖g ((⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / 2 ^ n) - g t‖ ∂mu := by
    intro n
    rw [L1norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (G n) (BoundedContinuousFunction.toLp 1 mu ℂ g), (st_mem n g).coeFn_toLp,
      BoundedContinuousFunction.coeFn_toLp (p := 1) (μ := mu) ℂ g] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h3]
    congr 2
  simp only [h1]
  have h2 : (0 : ℝ) = ∫ t, (0 : ℝ) ∂mu := by simp
  rw [h2]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ + ‖g‖) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact ((st_mem n g).aestronglyMeasurable.sub g.continuous.aestronglyMeasurable).norm
  · intro n
    refine Eventually.of_forall fun t => ?_
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
    have h3 : Tendsto (fun n : ℕ => (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / 2 ^ n) atTop (𝓝 t) := by
      have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht.1.le).comp
        (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num))
      refine this.congr fun n => ?_
      simp only [Function.comp]; rw [mul_comm]
    have h4 := ((g.continuous.tendsto t).comp h3).sub_const (g t)
    rw [sub_self] at h4
    simpa using h4.norm

theorem l1embed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (x : ℕ → ℕ → E)
    (hx : ∀ n, ∀ k < 2 ^ n, x (n + 1) (2 * k) + x (n + 1) (2 * k + 1) = x n k)
    (hn : ∀ n (c : ℕ → ℂ), ‖∑ k ∈ range (2 ^ n), c k • x n k‖ = (1 / 2) ^ n * ∑ k ∈ range (2 ^ n), ‖c k‖) :
    Nonempty (Lp ℂ 1 mu →ₗᵢ[ℂ] E) := by
  let T : ℕ → Lp ℂ 1 mu →ₗ[ℂ] E := fun n =>
    { toFun := fun v => ∑ k ∈ range (2 ^ n), ((2 ^ n : ℝ) • ∫ t in II n k, v t ∂mu) • x n k
      map_add' := by
        intro v w
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [← add_smul, ← smul_add, ← integral_add (L1int v).integrableOn (L1int w).integrableOn]
        congr 2
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))
      map_smul' := by
        intro a v
        rw [smul_sum]
        refine sum_congr rfl fun k _ => ?_
        have e : ∫ t in II n k, (a • v : Lp ℂ 1 mu) t ∂mu = a • ∫ t in II n k, v t ∂mu :=
          (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul a v))).trans (integral_smul a _)
        rw [e, RingHom.id_apply, smul_comm (2 ^ n : ℝ) a, smul_assoc] }
  have hT : ∀ n v, T n v = ∑ k ∈ range (2 ^ n), ((2 ^ n : ℝ) • ∫ t in II n k, v t ∂mu) • x n k := fun n v => rfl
  have h2 : ∀ n : ℕ, ((1 / 2) ^ n * 2 ^ n : ℝ) = 1 := fun n => by rw [← mul_pow]; norm_num
  have hTst : ∀ n c v, IsSt n c v → T n v = ∑ k ∈ range (2 ^ n), c k • x n k := by
    intro n c v h
    rw [hT]
    refine sum_congr rfl fun k hk => ?_
    rw [st_int h (mem_range.1 hk), smul_smul, mul_comm, h2, one_smul]
  have hup : ∀ n c v, IsSt n c v → T (n + 1) v = T n v := by
    intro n c v h
    rw [hTst _ _ _ h, hTst _ _ _ (st_up h), pow_succ, mul_comm, sum_two']
    refine sum_congr rfl fun k hk => ?_
    rw [← hx n k (mem_range.1 hk), smul_add, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  refine limiso T ?_ _ st_dense ?_
  · intro n v
    rw [hT, hn, mul_sum, L1norm, split_int n (L1int v).norm]
    refine sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, h2, one_mul]
    exact norm_integral_le_integral_norm _
  · rintro v ⟨n, c, h⟩
    have hall : ∀ d, (∃ c', IsSt (n + d) c' v) ∧ T (n + d) v = T n v := by
      intro d
      induction d with
      | zero => exact ⟨⟨c, h⟩, rfl⟩
      | succ d ih =>
        obtain ⟨⟨c', hc'⟩, h1⟩ := ih
        exact ⟨⟨_, st_up hc'⟩, by rw [← h1]; exact hup _ _ _ hc'⟩
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨(hall d).2, ?_⟩
    rw [hTst _ _ _ h, hn, st_norm h]
end V1
end X413
end PartV

section PartW
open Filter Topology Finset MeasureTheory
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
section W1
variable {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
variable {F : Submodule ℂ (M →L[ℂ] ℂ)}

lemma comb_norm {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → M) (hp : ∀ k ∈ s, IsStarProjection (p k))
    (ho : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → p j * p k = 0) (hs : ∑ k ∈ s, p k = 1) (w : ι → ℂ) (hw : ∀ k, ‖w k‖ ≤ 1) :
    ‖∑ k ∈ s, w k • p k‖ ≤ 1 := by
  have e : star (∑ k ∈ s, w k • p k) * ∑ k ∈ s, w k • p k = ∑ k ∈ s, ((‖w k‖ ^ 2 : ℝ) : ℂ) • p k := by
    rw [star_sum, sum_mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single_of_mem j hj]
    · rw [star_smul, (hp j hj).2, smul_mul_smul_comm, show p j * p j = p j from (hp j hj).1]
      congr 1
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    · intro k hk hkj
      rw [star_smul, (hp j hj).2, smul_mul_smul_comm, ho j hj k hk hkj.symm, smul_zero]
  have h1 : star (∑ k ∈ s, w k • p k) * ∑ k ∈ s, w k • p k ≤ 1 := by
    rw [e, ← hs, ← sub_nonneg, ← sum_sub_distrib]
    refine sum_nonneg fun k hk => ?_
    have h2 : p k - ((‖w k‖ ^ 2 : ℝ) : ℂ) • p k = ((1 - ‖w k‖ ^ 2 : ℝ) : ℂ) • p k := by
      push_cast; rw [sub_smul, one_smul]
    rw [h2, Complex.coe_smul]
    refine smul_nonneg ?_ (proj_01 (hp k hk)).1
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (hw k)
    linarith
  have h2 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).2 h1
  rw [CStarRing.norm_star_mul_self, ← sq] at h2
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h2

lemma tree_norm {Ω : M →L[ℂ] ℂ} (pos : Pos Ω) (N : ℕ) (m : ℝ) (hm : 0 ≤ m) (p : ℕ → M)
    (hp : ∀ k < N, IsStarProjection (p k))
    (ho : ∀ j < N, ∀ k < N, j ≠ k → p j * p k = 0) (hs : ∑ k ∈ range N, p k = 1)
    (hc : ∀ k < N, ∀ x, Ω (p k * x) = Ω (x * p k)) (hΩ : ∀ k < N, Ω (p k) = (m : ℂ)) (c : ℕ → ℂ) :
    ‖∑ k ∈ range N, c k • lm (p k) Ω‖ = m * ∑ k ∈ range N, ‖c k‖ := by
  refine le_antisymm ?_ ?_
  · refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hpp : p k * p k = p k := (hp k hk).1
    have e : lm (p k) Ω = lm (p k) (rm (p k) Ω) := by
      ext x
      rw [lm_apply, lm_apply, rm_apply, mul_assoc, hc k hk (x * p k), mul_assoc, hpp, hc k hk]
    rw [e]
    refine (pos.corner (hp k hk)).norm.trans ?_
    rw [lm_apply, rm_apply, mul_one, hpp, hΩ k hk, Complex.ofReal_re]
  · let w : ℕ → ℂ := fun k => star (c k) / ‖c k‖
    have hw : ∀ k, ‖w k‖ ≤ 1 := fun k => by
      simp only [w, norm_div, norm_star, Complex.norm_real, norm_norm]
      exact div_self_le_one _
    have hcw : ∀ k, c k * w k = (‖c k‖ : ℂ) := fun k => by
      by_cases h : c k = 0
      · simp [h]
      · have : (‖c k‖ : ℂ) ≠ 0 := by simpa using h
        simp only [w]
        rw [mul_div_assoc', div_eq_iff this, Complex.star_def, Complex.mul_conj']; ring
    have h1 := comb_norm (range N) p (fun k hk => hp k (mem_range.1 hk))
      (fun j hj k hk => ho j (mem_range.1 hj) k (mem_range.1 hk)) hs w hw
    have h2 : (∑ k ∈ range N, c k • lm (p k) Ω) (∑ k ∈ range N, w k • p k) = ((m * ∑ k ∈ range N, ‖c k‖ : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.sum_apply, mul_sum]
      push_cast
      refine sum_congr rfl fun k hk => ?_
      change c k • lm (p k) Ω _ = _
      rw [lm_apply, mul_sum, sum_eq_single_of_mem k hk]
      · rw [mul_smul_comm, show p k * p k = p k from (hp k (mem_range.1 hk)).1, map_smul, hΩ k (mem_range.1 hk),
          smul_smul, hcw, smul_eq_mul, mul_comm]
      · intro j hj hjk
        rw [mul_smul_comm, ho k (mem_range.1 hk) j (mem_range.1 hj) hjk.symm, smul_zero]
    have h3 := ContinuousLinearMap.unit_le_opNorm (∑ k ∈ range N, c k • lm (p k) Ω) _ h1
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
    exact h3

lemma state_pos {φ : M →L[ℂ] ℂ} (h1 : φ 1 = 1) (hn : ‖φ‖ ≤ 1) : Pos φ := by
  have key : ∀ a : M, ‖a‖ ≤ 1 → 0 ≤ φ (star a * a) := by
    intro a ha
    set b := star a * a with hb
    have hbs : IsSelfAdjoint b := .star_mul_self a
    have hb0 : 0 ≤ b := star_mul_self_nonneg a
    have hbn : ‖b‖ ≤ 1 := by rw [hb, CStarRing.norm_star_mul_self]; exact mul_le_one₀ ha (norm_nonneg _) ha
    let c : M := cfc (fun t : ℝ => t - 1 / 2) b
    have hc : c = b - ((1 / 2 : ℝ) : ℂ) • (1 : M) := by
      have : c = cfc (fun t : ℝ => t) b - cfc (fun _ : ℝ => (1 / 2 : ℝ)) b :=
        cfc_sub (fun t : ℝ => t) (fun _ : ℝ => (1 / 2 : ℝ)) b
      rw [this, cfc_id' ℝ b, cfc_const _ b, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    have hcs : star c = c := IsSelfAdjoint.cfc
    have hcn : ‖c‖ ≤ 1 / 2 := by
      refine norm_cfc_le (by norm_num) fun t ht => ?_
      have h2 : 0 ≤ t := spectrum_nonneg_of_nonneg hb0 ht
      have h3 : ‖t‖ ≤ ‖b‖ * ‖(1 : M)‖ := spectrum.norm_le_norm_mul_of_mem ht
      have h4 : ‖b‖ * ‖(1 : M)‖ ≤ 1 := mul_le_one₀ hbn (norm_nonneg _) (proj_norm (.one M))
      rw [Real.norm_of_nonneg h2] at h3
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have h2 : ∀ t : ℝ, ‖c + (t * Complex.I : ℂ) • (1 : M)‖ ^ 2 ≤ 1 / 4 + t ^ 2 := by
      intro t
      rw [sq, ← CStarRing.norm_star_mul_self]
      have e : star (c + (t * Complex.I : ℂ) • (1 : M)) * (c + (t * Complex.I : ℂ) • (1 : M))
          = c * c + ((t ^ 2 : ℝ) : ℂ) • (1 : M) := by
        rw [star_add, star_smul, star_one, hcs]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
        have e1 : star (t * Complex.I : ℂ) = -(t * Complex.I) := by
          rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
        have e2 : (t * Complex.I : ℂ) * -(t * Complex.I) = ((t ^ 2 : ℝ) : ℂ) := by
          push_cast; linear_combination (-(t : ℂ) ^ 2) * Complex.I_sq
        rw [e1, e2, neg_smul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have e3 : ‖((t ^ 2 : ℝ) : ℂ) • (1 : M)‖ ≤ t ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have := proj_norm (M := M) (.one M)
        nlinarith [sq_nonneg t]
      have e4 : ‖c * c‖ ≤ 1 / 4 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg c])
      linarith
    have h3 : ∀ t : ℝ, ((φ b).re - 1 / 2) ^ 2 + ((φ b).im + t) ^ 2 ≤ 1 / 4 + t ^ 2 := by
      intro t
      have e : φ (c + (t * Complex.I : ℂ) • (1 : M)) = φ b - ((1 / 2 : ℝ) : ℂ) + t * Complex.I := by
        rw [hc, map_add, map_sub, map_smul, map_smul, h1]; simp
      have h4 : ‖φ (c + (t * Complex.I : ℂ) • (1 : M))‖ ≤ ‖c + (t * Complex.I : ℂ) • (1 : M)‖ := by
        refine (φ.le_opNorm _).trans ?_
        exact mul_le_of_le_one_left (norm_nonneg _) hn
      have h5 := (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (h2 t)
      rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h5
      simp at h5 ⊢
      nlinarith
    have h4 : (φ b).im = 0 := by
      by_contra h
      have h5 := h3 ((φ b).im)⁻¹
      have h6 := h3 (1 / (φ b).im)
      have e : (φ b).im * (1 / (φ b).im) = 1 := by field_simp
      nlinarith [sq_nonneg ((φ b).re - 1 / 2), sq_nonneg (φ b).im]
    have h5 := h3 0
    rw [h4] at h5
    have h6 : 0 ≤ (φ b).re := by nlinarith
    rw [Complex.le_def]
    exact ⟨h6, h4.symm⟩
  intro a
  by_cases h : a = 0
  · simp [h]
  have ha : 0 < ‖a‖ := norm_pos_iff.2 h
  have h2 := key (((‖a‖⁻¹ : ℝ) : ℂ) • a) (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne'])
  have e : a = ((‖a‖ : ℝ) : ℂ) • (((‖a‖⁻¹ : ℝ) : ℂ) • a) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne']; simp
  have e2 : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) • (star (((‖a‖⁻¹ : ℝ) : ℂ) • a) * (((‖a‖⁻¹ : ℝ) : ℂ) • a)) := by
    conv_lhs => rw [e, star_smul, smul_mul_smul_comm]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [e2, map_smul]
  exact mul_nonneg (Complex.zero_le_real.2 (by positivity)) h2
end W1
end X413
end PartW

section PartX
open Filter Topology Finset MeasureTheory
open scoped InnerProductSpace ComplexOrder
universe u
namespace X413
section X1
variable {M : Type u} [CStarAlgebra M]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def JL (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) (x : E) : M →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => Φ.symm (star a) x
      map_add' := by intro a b; rw [star_add, map_add]; rfl
      map_smul' := by
        intro c a
        rw [star_smul, LinearIsometryEquiv.map_smulₛₗ]
        simp } ‖x‖ (by
      intro a
      change ‖Φ.symm (star a) x‖ ≤ _
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, norm_star, mul_comm])

lemma JL_apply (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) (x : E) (a : M) : JL Φ x a = Φ.symm (star a) x := rfl

lemma JL_dual (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) (x : E) (g : StrongDual ℂ E) : JL Φ x (star (Φ g)) = g x := by
  rw [JL_apply, star_star, LinearIsometryEquiv.symm_apply_apply]

noncomputable def JJ (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) : E →ₗᵢ[ℂ] (M →L[ℂ] ℂ) where
  toFun := JL Φ
  map_add' := by intro x y; ext a; simp [JL_apply]
  map_smul' := by intro c x; ext a; simp [JL_apply]
  norm_map' := by
    intro x
    change ‖JL Φ x‖ = ‖x‖
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) ?_
    obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℂ x
    have h1 : ‖star (Φ g)‖ ≤ 1 := by rw [norm_star, LinearIsometryEquiv.norm_map]; exact hg
    have h2 := ContinuousLinearMap.unit_le_opNorm (JL Φ x) _ h1
    rw [JL_dual, hgx] at h2
    simpa using h2

lemma JJ_apply (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) (x : E) (a : M) : JJ Φ x a = Φ.symm (star a) x := rfl

lemma JJ_mem (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) (x : E) : JJ Φ x ∈ LinearMap.range (JJ Φ).toLinearMap := ⟨x, rfl⟩

lemma pd_mem (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) (hcl : IsClosed (LinearMap.range (JJ Φ).toLinearMap : Set (M →L[ℂ] ℂ)))
    (f : M →L[ℂ] ℂ) (hf : ∀ (U : Ultrafilter M) (a : M), (∀ᶠ x in (U : Filter M), ‖x‖ ≤ 1) →
    (∀ g ∈ LinearMap.range (JJ Φ).toLinearMap, Tendsto g (U : Filter M) (𝓝 (g a))) → Tendsto f (U : Filter M) (𝓝 (f a))) :
    f ∈ LinearMap.range (JJ Φ).toLinearMap := by
  classical
  have claim : ∀ ε > 0, ∃ s : Finset E, ∀ a : M, ‖a‖ ≤ 1 → (∀ x ∈ s, JJ Φ x a = 0) → ‖f a‖ ≤ ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    choose b hb1 hb2 hb3 using hcon
    let V : Ultrafilter (Finset E) := Ultrafilter.of atTop
    have hV : (V : Filter (Finset E)) ≤ atTop := Ultrafilter.of_le _
    have h1 := hf (V.map b) 0 (by
      rw [Ultrafilter.coe_map, eventually_map]; exact Eventually.of_forall hb1) (by
      rintro _ ⟨x, rfl⟩
      rw [Ultrafilter.coe_map, tendsto_map'_iff, map_zero]
      refine tendsto_const_nhds.congr' ?_
      refine hV ?_
      filter_upwards [eventually_ge_atTop {x}] with s hs
      exact (hb2 s x (hs (mem_singleton_self x))).symm)
    rw [Ultrafilter.coe_map, tendsto_map'_iff, map_zero] at h1
    have h2 := ge_of_tendsto' h1.norm fun s => (hb3 s).le
    rw [norm_zero] at h2
    exact absurd h2 (not_le.2 hε)
  have happ : ∀ ε > 0, ∃ g ∈ LinearMap.range (JJ Φ).toLinearMap, ‖f - g‖ ≤ ε := by
    intro ε hε
    obtain ⟨s, hs⟩ := claim ε hε
    let N : Submodule ℂ M := ⨅ x : s, LinearMap.ker (JJ Φ x : M →ₗ[ℂ] ℂ)
    have hN : ∀ a, a ∈ N ↔ ∀ x ∈ s, JJ Φ x a = 0 := by
      intro a; simp [N, Submodule.mem_iInf]
    have h1 : ‖f.comp N.subtypeL‖ ≤ ε := by
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun a => ?_
      change ‖f a‖ ≤ ε * ‖(a : M)‖
      by_cases h : (a : M) = 0
      · rw [h]; simp
      have ha : 0 < ‖(a : M)‖ := norm_pos_iff.2 h
      have h2 := hs (((‖(a : M)‖⁻¹ : ℝ) : ℂ) • (a : M)) (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne'])
        (fun x hx => by rw [map_smul, (hN a).1 a.2 x hx, smul_zero])
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ha] at h2
      linarith
    obtain ⟨h, hh1, hh2⟩ := exists_extension_norm_eq N (f.comp N.subtypeL)
    have h3 : (⨅ x : s, LinearMap.ker (JJ Φ x : M →ₗ[ℂ] ℂ)) ≤ LinearMap.ker ((f - h : M →L[ℂ] ℂ) : M →ₗ[ℂ] ℂ) := by
      intro a ha
      have := hh1 ⟨a, ha⟩
      change f a - h a = 0
      rw [sub_eq_zero]; exact this.symm
    have h4 := mem_span_of_iInf_ker_le_ker h3
    rw [Submodule.mem_span_range_iff_exists_fun] at h4
    obtain ⟨c, hc⟩ := h4
    refine ⟨f - h, ⟨∑ i, c i • (i : E), ?_⟩, ?_⟩
    · change JJ Φ _ = _
      ext a
      have := LinearMap.congr_fun hc a
      rw [map_sum, ContinuousLinearMap.sum_apply]
      rw [LinearMap.sum_apply] at this
      refine Eq.trans ?_ this
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul]; rfl
    · rw [sub_sub_cancel, hh2]; exact h1
  rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg, h1⟩ := happ (ε / 2) (half_pos hε)
  exact ⟨g, hg, by rw [dist_eq_norm]; linarith⟩

lemma pd_all (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) : PD (LinearMap.range (JJ Φ).toLinearMap) := by
  have hcl : IsClosed (LinearMap.range (JJ Φ).toLinearMap : Set (M →L[ℂ] ℂ)) := by
    have := (JJ Φ).isometry.isClosedEmbedding.isClosed_range
    exact this
  refine ⟨hcl, ?_, ?_, pd_mem Φ hcl⟩
  · intro U r hr
    let θ : M → WeakDual ℂ E := fun m => StrongDual.toWeakDual (Φ.symm (star m))
    have hK := WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) r
    obtain ⟨g, hg, hU⟩ := hK.ultrafilter_le_nhds' (U.map θ) (by
      rw [Ultrafilter.mem_map]
      filter_upwards [hr] with x hx
      change Φ.symm (star x) ∈ Metric.closedBall (0 : StrongDual ℂ E) r
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_star]; exact hx)
    refine ⟨star (Φ (WeakDual.toStrongDual g)), ?_, ?_⟩
    · rw [norm_star, LinearIsometryEquiv.norm_map]
      have h1 : WeakDual.toStrongDual g ∈ Metric.closedBall (0 : StrongDual ℂ E) r := hg
      rwa [mem_closedBall_zero_iff] at h1
    · rintro _ ⟨x, rfl⟩
      have h1 : Tendsto (fun g : WeakDual ℂ E => g x) (𝓝 g) (𝓝 (g x)) := (WeakDual.eval_continuous x).tendsto g
      have h2 : Tendsto θ (U : Filter M) (𝓝 g) := by
        rw [Ultrafilter.coe_map] at hU; exact hU
      have h3 := h1.comp h2
      have e : (JJ Φ).toLinearMap x (star (Φ (WeakDual.toStrongDual g))) = g x := JL_dual Φ x _
      rw [e]
      exact h3
  · intro a ha
    have h1 : Φ.symm (star a) = 0 := by
      ext x; exact ha _ (JJ_mem Φ x)
    have h2 : star a = 0 := by simpa using h1
    simpa using h2
end X1

theorem final (M : Type u) [CStarAlgebra M] [Nontrivial M] (h3 : T3 M)
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Φ : StrongDual ℂ E ≃ₗᵢ⋆[ℂ] M) : Nonempty (Lp ℂ 1 mu →ₗᵢ[ℂ] E) := by
  letI := CStarAlgebra.spectralOrder M
  haveI := CStarAlgebra.spectralOrderedRing M
  have hF := pd_all Φ
  have hE : ∃ x : E, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, b, hab⟩ := exists_pair_ne M
    apply hab
    have : ∀ a : M, a = 0 := fun a => hF.sep a (by
      rintro _ ⟨x, rfl⟩
      rw [hcon x, map_zero]; rfl)
    rw [this a, this b]
  obtain ⟨x, hx⟩ := hE
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.2 hx)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  let y : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hy : ‖y‖ = 1 := by
    simp only [y]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx0.ne']
  have hgy : g y = 1 := by
    simp only [y]
    rw [map_smul, hgx, smul_eq_mul]
    have : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    push_cast
    exact inv_mul_cancel₀ this
  let w : M := star (Φ g)
  have hw : ‖w‖ = 1 := by
    simp only [w]; rw [norm_star, LinearIsometryEquiv.norm_map, hg]
  let Ω₀ := lm w (JJ Φ y)
  have h0F : Ω₀ ∈ LinearMap.range (JJ Φ).toLinearMap := hF.lm_mem w (JJ_mem Φ y)
  have h01 : Ω₀ 1 = 1 := by
    change JJ Φ y (w * 1) = 1
    rw [mul_one]
    exact (JL_dual Φ y g).trans hgy
  have h0n : ‖Ω₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    change ‖JJ Φ y (w * a)‖ ≤ _
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometry.norm_map, hy, one_mul, one_mul]
    refine (norm_mul_le _ _).trans ?_
    rw [hw, one_mul]
  obtain ⟨Ω, hΩ, hpos, p, p1, p2, p3, p4, p5, p6⟩ := tree hF h3 h0F (state_pos h01 h0n) (by rw [h01]; rfl)
  have hmem : ∀ n k, ∃ z : E, JJ Φ z = lm (p n k) Ω := fun n k => hF.lm_mem (p n k) hΩ
  choose z hz using hmem
  refine l1embed z ?_ ?_
  · intro n k hk
    apply (JJ Φ).injective
    rw [map_add, hz, hz, hz, ← p3 n k hk]
    ext a
    simp [add_mul]
  · intro n c
    rw [← (JJ Φ).norm_map, map_sum]
    simp only [map_smul, hz]
    exact tree_norm hpos _ _ (by positivity) (p n) (p1 n) (p2 n) (p6 n) (p4 n) (p5 n) c
end X413
end PartX

theorem OMA.solution : type_of% @OMA.S_mo_413716.main :=
  fun M _ _ _ h3 E _ _ _ h => h.elim fun e => X413.final M h3 E e
