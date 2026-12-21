import OMAStatements.S_mo_211703
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

-- Credit: @ywb10150011

/-!
# Gluing H¹ face data on convex polyhedra

Source: trace_space_question, MathOverflow 211703, https://mathoverflow.net/questions/211703
Agent: Codex, model: GPT-6.

On a generic chart line the strict winners of the supporting forms give
disjoint open intervals of full measure. Their closures cover the line
in the chart. Every meeting of distinct pieces is on an actual open edge:
a triple equality can occur for at most one line parameter per triple.

Assemble the partial derivatives by indicators. Express each section as
a primitive of that same field plus a constant. At every contact the
constants agree by the prescribed trace equality, hence they agree
throughout the interval by connectedness. This proves the section test
for the whole chart, without prescribing values at a vertex.
-/

namespace Glue211703
open MeasureTheory Filter Set OMA.S_mo_211703
open scoped Topology
noncomputable section

variable {n : ℕ}

/-! ### Radial coordinates -/
section

lemma ray_ne (b : Frame) (p : Plane) : ray b p ≠ 0 := by
  intro h
  have e := congrArg (fun w => b.repr w 0) h
  simp [ray] at e

variable {A : Normals n} {b : Frame} {i j : Fin n} {p : Plane}

lemma different (hA : Poly A) (h : j ≠ i) : A j ≠ A i := by
  obtain ⟨v, hv, hv'⟩ := hA.2 i
  intro e
  have h' := hv' j h
  rw [e, hv] at h'
  exact (lt_irrefl _) h'

lemma hit (o : Point) (hA : Poly A)
    (hi : ∀ k, A k (ray b p) ≤ A i (ray b p)) :
    A i (chart o A b p - o) = 1 ∧
    ∀ k, A k (ray b p) < A i (ray b p) → A k (chart o A b p - o) < 1 := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  have he : (⨆ k, A k (ray b p)) = A i (ray b p) :=
    le_antisymm (ciSup_le hi) (le_ciSup (Finite.bddAbove_range (fun k => A k (ray b p))) i)
  obtain ⟨j, hj⟩ := hA.1 _ (ray_ne b p)
  have hp := hj.trans_le (hi j)
  have e : chart o A b p - o = (A i (ray b p))⁻¹ • ray b p := by
    rw [chart, he, add_sub_cancel_left]
  rw [e, map_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  refine ⟨rfl, fun k hk => ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ hp, mul_one]
  exact hk

lemma cell_facet (o : Point) (hA : Poly A) (hp : p ∈ cell A b i) :
    chart o A b p ∈ facet o A i := by
  have hi : ∀ k, A k (ray b p) ≤ A i (ray b p) := by
    intro k
    by_cases h : k = i
    · rw [h]
    · exact (hp.2 k h).le
  exact ⟨(hit o hA hi).1, fun k h => (hit o hA hi).2 k (hp.2 k h)⟩

lemma cell_disjoint (hp : p ∈ cell A b i) (h : j ≠ i) : p ∉ cell A b j :=
  fun hq => (hp.2 j h).not_ge (hq.2 i h.symm).le

lemma cell_open (A : Normals n) (b : Frame) (i : Fin n) : IsOpen (cell A b i) := by
  have hr : Continuous (ray b) := by unfold ray; fun_prop
  have hc (j : Fin n) : Continuous (fun p => A j (ray b p)) :=
    (A j).continuous_of_finiteDimensional.comp hr
  simp only [cell, ofPred_and, ofPred_mem_eq, ofPred_forall]
  refine (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (hc j) (hc i))

end

/-! ### Planar cells -/
section

variable {A : Normals n} {b : Frame} {s t : ℝ} {i : Fin n}

lemma open_section (A : Normals n) (b : Frame) (i : Fin n) (s : ℝ) :
    IsOpen (fiber (cell A b i) s) :=
  (cell_open A b i).preimage (continuous_const.prodMk continuous_id)

lemma section_interval (A : Normals n) (b : Frame) (i : Fin n) (s : ℝ) :
    (fiber (cell A b i) s).OrdConnected := by
  refine ordConnected_def.mpr ?_
  intro x hx y hy z hz
  have hW : window.OrdConnected := ordConnected_Ioo
  refine ⟨⟨hx.1.1, hW.out hx.1.2 hy.1.2 hz⟩, ?_⟩
  intro k hk
  have hx' := hx.2 k hk
  have hy' := hy.2 k hk
  simp only [ray, map_add, map_smul, smul_eq_mul] at hx' hy' ⊢
  rcases le_total (A k (b 2)) (A i (b 2)) with h | h
  · nlinarith only [hx', mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr h)]
  · nlinarith only [hy', mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h)]

lemma at_closure (ht : t ∈ closure (fiber (cell A b i) s)) :
    ∀ k, A k (ray b (s, t)) ≤ A i (ray b (s, t)) := by
  intro k
  by_cases e : k = i
  · rw [e]
  have hc (j : Fin n) : Continuous fun r : ℝ => A j (ray b (s, r)) := by
    apply (A j).continuous_of_finiteDimensional.comp
    unfold ray
    fun_prop
  exact closure_minimal (t := {r : ℝ | A k (ray b (s, r)) ≤ A i (ray b (s, r))})
    (fun _ h => (h.2 k e).le) (isClosed_le (hc k) (hc i)) ht

end

/-! ### Exceptional lines -/
section

/-- A linear form vanishing at two such rays with distinct first
coordinates, and along the transverse direction, is zero. -/
lemma vanish {L : Point →ₗ[ℝ] ℝ} {b : Frame} {s t u v : ℝ}
    (hne : s ≠ u) (hL : L (b 2) = 0)
    (h : L (ray b (s, t)) = 0) (k : L (ray b (u, v)) = 0) : L = 0 := by
  simp only [ray, map_add, map_smul, smul_eq_mul, hL, mul_zero, add_zero] at h k
  have h₁ : L (b 1) = 0 := by
    apply (mul_eq_zero.mp (show (s - u) * L (b 1) = 0 by linarith)).resolve_left
    exact sub_ne_zero.mpr hne
  have h₀ : L (b 0) = 0 := by simpa [h₁] using h
  apply b.ext
  intro a
  fin_cases a
  · exact h₀
  · exact h₁
  · exact hL

lemma ae_off_small {S : Set ℝ} (hs : S.Subsingleton) : ∀ᵐ s : ℝ, s ∉ S := by
  rw [ae_iff]
  simp only [not_not, ofPred_mem_eq]
  exact hs.measure_zero volume

lemma pair_ties {L : Point →ₗ[ℝ] ℝ} (b : Frame) (hne : L ≠ 0) :
    ∀ᵐ s : ℝ, ∀ᵐ t : ℝ, L (ray b (s, t)) ≠ 0 := by
  by_cases e : L (b 2) = 0
  · have he : {s : ℝ | ∃ t, L (ray b (s, t)) = 0}.Subsingleton := by
      rintro s ⟨t, ht⟩ u ⟨v, hv⟩
      exact by_contra fun h => hne (vanish h e ht hv)
    filter_upwards [ae_off_small he] with s hs
    exact ae_of_all _ fun t ht => hs ⟨t, ht⟩
  · refine ae_of_all _ fun s => ae_off_small (S := {t | L (ray b (s, t)) = 0}) ?_
    intro t ht u hu
    change L (ray b (s, t)) = 0 at ht
    change L (ray b (s,u)) = 0 at hu
    simp only [ray, map_add, map_smul, smul_eq_mul] at ht hu
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (t - u) * L (b 2) = 0 by linarith)).resolve_right e

/-- Three genuine facet forms cannot be collinear in the dual space:
each is a strict maximizer somewhere. -/
lemma not_collinear {A : Normals n} (hA : Poly A) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (r : ℝ) :
    A k - A i ≠ r • (A j - A i) := by
  intro eq
  have e (x : Point) : A k x - A i x = r * (A j x - A i x) :=
    DFunLike.congr_fun eq x
  obtain ⟨x, hx, hx'⟩ := hA.2 i
  obtain ⟨y, hy, hy'⟩ := hA.2 j
  obtain ⟨z, hz, hz'⟩ := hA.2 k
  have hp : 0 < r := by
    by_contra! hn
    have ht : 0 ≤ r * (A j x - A i x) :=
      mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (hx ▸ (hx' j hij.symm).le))
    linarith only [e x, hx, hx' k hki, ht]
  have hl : r < 1 := by
    by_contra! hn
    have ht := mul_le_mul_of_nonneg_right hn (show 0 ≤ A j y - A i y by
      linarith only [hy, hy' i hij])
    linarith only [e y, hy, hy' k hkj, ht]
  have ht : A j z - A i z < A k z - A i z := by linarith only [hz, hz' j hkj.symm]
  have hpos : 0 < A k z - A i z := by linarith only [hz, hz' i hki.symm]
  exact (lt_irrefl _) ((e z).trans_lt
    ((mul_lt_mul_of_pos_left ht hp).trans (mul_lt_of_lt_one_left hpos hl)))

/-- Lines through any fixed triple equality have at most one parameter s.
This also handles nonsimple vertices. -/
lemma triple_ties {A : Normals n} (hA : Poly A) (b : Frame) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    {s : ℝ | ∃ t : ℝ, A j (ray b (s, t)) = A i (ray b (s, t)) ∧
      A k (ray b (s, t)) = A i (ray b (s, t))}.Subsingleton := by
  rintro s ⟨t, hj, hk⟩ u ⟨v, hj', hk'⟩
  by_contra hne
  let L := A j - A i
  let M := A k - A i
  have hl : L (ray b (s, t)) = 0 := sub_eq_zero.mpr hj
  have hl' : L (ray b (u, v)) = 0 := sub_eq_zero.mpr hj'
  have hm : M (ray b (s, t)) = 0 := sub_eq_zero.mpr hk
  have hm' : M (ray b (u, v)) = 0 := sub_eq_zero.mpr hk'
  have hb : L (b 2) ≠ 0 := fun h =>
    different hA hij.symm (sub_eq_zero.mp (vanish hne h hl hl'))
  let r := M (b 2) / L (b 2)
  apply not_collinear hA hij hki hkj r
  apply sub_eq_zero.mp
  change M - r • L = 0
  apply vanish (b := b) (t := t) (v := v) hne
  · change M (b 2) - r * L (b 2) = 0
    rw [show r * L (b 2) = M (b 2) from div_mul_cancel₀ _ hb, sub_self]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, hl, hm, smul_zero, sub_self]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, hl', hm', smul_zero, sub_self]

end

/-! ### The cover by face sections -/
section

variable {A : Normals n} {b : Frame} {s t : ℝ} {i j : Fin n}

def Regular (A : Normals n) (b : Frame) (s : ℝ) : Prop :=
  ∀ i j k, i ≠ j → k ≠ i → k ≠ j → ∀ t : ℝ,
    A j (ray b (s, t)) = A i (ray b (s, t)) → A k (ray b (s, t)) ≠ A i (ray b (s, t))

lemma regular_ae (hA : Poly A) (b : Frame) : ∀ᵐ s : ℝ, Regular A b s := by
  unfold Regular
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
    ae_all_iff.mpr fun hij => ae_all_iff.mpr fun hki => ae_all_iff.mpr fun hkj => ?_
  filter_upwards [ae_off_small (triple_ties hA b hij hki hkj)] with s hs
  exact fun t hj hk => hs ⟨t, hj, hk⟩

lemma on_edge (hA : Poly A) (o : Point) (hr : Regular A b s)
    (hij : i ≠ j) (hi : t ∈ closure (fiber (cell A b i) s))
    (hj : t ∈ closure (fiber (cell A b j) s)) :
    chart o A b (s, t) ∈ edge o A i j := by
  have hi' := at_closure hi
  have hj' := at_closure hj
  have e := le_antisymm (hi' j) (hj' i)
  refine ⟨hij, (hit o hA hi').1, (hit o hA hj').1, fun k hki hkj => ?_⟩
  exact (hit o hA hi').2 k (lt_of_le_of_ne (hi' k) (hr i j k hij hki hkj t e))

lemma covered (hA : Poly A) (b : Frame) :
    ∀ᵐ s : ℝ, ∀ᵐ t : ℝ, (s, t) ∈ square → ∃ i, (s, t) ∈ cell A b i := by
  have hp : ∀ᵐ s : ℝ, ∀ᵐ t : ℝ, ∀ i j, j ≠ i → A j (ray b (s, t)) ≠ A i (ray b (s, t)) := by
    simp only [ae_all_iff]
    intro i j h
    filter_upwards [pair_ties (L := A j - A i) b (sub_ne_zero.mpr (different hA h))] with s hs
    filter_upwards [hs] with t ht
    exact sub_ne_zero.mp ht
  filter_upwards [hp] with s hs
  filter_upwards [hs] with t ht
  intro hw
  obtain ⟨k, _⟩ := hA.1 _ (ray_ne b (s, t))
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => A i (ray b (s, t)))
    ⟨k, Finset.mem_univ _⟩
  exact ⟨i, hw, fun j h => lt_of_le_of_ne (hi j (Finset.mem_univ j)) (ht i j h)⟩

lemma measurable_square : MeasurableSet square :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma square_covered (hA : Poly A) (b : Frame) :
    ∀ᵐ p ∂volume.restrict square, ∃ i, p ∈ cell A b i := by
  rw [ae_restrict_iff' measurable_square, Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · exact covered hA b
  · simp only [imp_iff_not_or, ofPred_or, ofPred_mem_eq, ofPred_exists]
    exact measurable_square.compl.union
      (MeasurableSet.iUnion fun i => (cell_open A b i).measurableSet)

lemma closure_cover {D : Fin n → Set ℝ} (h : ∀ᵐ t : ℝ, t ∈ window → ∃ i, t ∈ D i) :
    window ⊆ ⋃ i, closure (D i) := by
  rw [← closure_iUnion_of_finite]
  intro t ht
  apply mem_closure_iff.mpr
  intro U hU htU
  have hop : IsOpen (U ∩ window) := hU.inter isOpen_Ioo
  have hm : volume (U ∩ window) ≠ 0 := (hop.measure_pos volume ⟨t, htU, ht⟩).ne'
  have hn : ∃ x ∈ U ∩ window, ∃ i, x ∈ D i := by
    by_contra! hx
    apply hm
    apply measure_mono_null _ (ae_iff.mp h)
    exact fun x a ha => by
      obtain ⟨i, hi⟩ := ha a.2
      exact hx x a i hi
  obtain ⟨x, hx, i, hix⟩ := hn
  exact ⟨x, hx.1, mem_iUnion.mpr ⟨i, hix⟩⟩

end

/-! ### Connectedness -/
section

/-- Constant offsets on the pieces of a connected interval agree everywhere
if they agree at each meeting point. Empty pieces play no role. -/
lemma offsets {D : Fin n → Set ℝ} (c : Fin n → ℝ)
    (hc : window ⊆ ⋃ i, closure (D i))
    (he : ∀ i j, ∀ t ∈ window, t ∈ closure (D i) → t ∈ closure (D j) → c i = c j) :
    ∃ z : ℝ, ∀ i, ∀ t ∈ window, t ∈ closure (D i) → c i = z := by
  have h0 : (0 : ℝ) ∈ window := by norm_num [window]
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc h0)
  refine ⟨c i, ?_⟩
  let U := ⋃ j, ⋃ (_ : c j = c i), closure (D j)
  let V := ⋃ j, ⋃ (_ : c j ≠ c i), closure (D j)
  have hu : IsClosed U := isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hv : IsClosed V := isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_closure
  have cov : window ⊆ U ∪ V := by
    intro t ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hc ht)
    by_cases h : c j = c i
    · exact Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨h, hj⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨h, hj⟩⟩)
  intro j t ht hj
  by_contra h
  have hU : (window ∩ U).Nonempty :=
    ⟨0, h0, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨rfl, hi⟩⟩⟩
  have hV : (window ∩ V).Nonempty :=
    ⟨t, ht, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨h, hj⟩⟩⟩
  obtain ⟨r, hr, ru, rv⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected window from isPreconnected_Ioo) U V hu hv cov hU hV
  obtain ⟨k, hk⟩ := mem_iUnion.mp ru
  obtain ⟨l, hl⟩ := mem_iUnion.mp rv
  obtain ⟨ek, rk⟩ := mem_iUnion.mp hk
  obtain ⟨el, rl⟩ := mem_iUnion.mp hl
  exact el ((he l k r hr rl rk).trans ek)

end

/-! ### Combining L² fields -/
section

variable {A : Normals n} {b : Frame} {s : ℝ} {i : Fin n}

/-- Assemble functions (or partial derivatives), with zero on the seams. -/
def mix (A : Normals n) (b : Frame) (G : Fin n → Plane → ℝ) (p : Plane) : ℝ :=
  ∑ i, (cell A b i).indicator (G i) p

lemma mix_eq (G : Fin n → Plane → ℝ) {p : Plane} (hp : p ∈ cell A b i) :
    mix A b G p = G i p := by
  unfold mix
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hp _
  · exact fun _ _ hj => indicator_of_notMem (cell_disjoint hp hj) _
  · simp

lemma mix_lp {G : Fin n → Plane → ℝ}
    (h : ∀ i, MemLp (G i) 2 (volume.restrict (cell A b i))) :
    MemLp (mix A b G) 2 volume :=
  memLp_finsetSum (f := fun i => (cell A b i).indicator (G i)) Finset.univ
    fun i _ => (memLp_indicator_iff_restrict (cell_open A b i).measurableSet).mpr (h i)

lemma mix_line_lp (A : Normals n) (b : Frame) {G : Fin n → Plane → ℝ}
    (h : ∀ i, MemLp (line (G i) s) 2 volume) :
    MemLp (line (mix A b G) s) 2 volume := by
  have he : line (mix A b G) s =
      fun t => ∑ i, (fiber (cell A b i) s).indicator (line (G i) s) t := by
    funext t
    unfold line mix
    apply Finset.sum_congr rfl
    intro i _
    by_cases ht : (s, t) ∈ cell A b i
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ fiber (cell A b i) s from ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ fiber (cell A b i) s from ht)]
  rw [he]
  exact memLp_finsetSum (f := fun i => (fiber (cell A b i) s).indicator (line (G i) s))
    Finset.univ fun i _ => (h i).indicator (open_section A b i s).measurableSet

lemma square_lp (hA : Poly A) (b : Frame) {u : Plane → ℝ}
    (h : ∀ i, MemLp u 2 (volume.restrict (cell A b i))) :
    MemLp u 2 (volume.restrict square) := by
  apply (MemLp.restrict square (mix_lp (G := fun _ => u) h)).ae_eq
  filter_upwards [square_covered hA b] with p hp
  obtain ⟨i, hi⟩ := hp
  exact mix_eq _ hi

end

/-! ### Integral representatives -/
section

variable {D : Set ℝ} {g h : ℝ → ℝ}

lemma intLp (hg : MemLp g 2 volume) (a b : ℝ) : IntervalIntegrable g volume a b :=
  ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

lemma prim_cont (hg : MemLp g 2 volume) (c : ℝ) :
    Continuous (prim g c) :=
  continuous_const.add (intervalIntegral.continuous_primitive (intLp hg) 0)

/-- On a single interval we may replace an L² extension of the derivative
by any other such extension, changing only the additive constant. -/
lemma change_prim (hD : D.OrdConnected)
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (he : EqOn g h D) (c : ℝ) : ∃ d : ℝ, EqOn (prim g c) (prim h d) D := by
  by_cases hn : D.Nonempty
  · obtain ⟨r, hr⟩ := hn
    refine ⟨prim g c r - prim h 0 r, ?_⟩
    intro t ht
    have hi := intervalIntegral.integral_congr (μ := volume)
      (he.mono (hD.uIcc_subset hr ht))
    rw [← intervalIntegral.integral_interval_sub_left (intLp hg 0 t) (intLp hg 0 r),
      ← intervalIntegral.integral_interval_sub_left (intLp hh 0 t) (intLp hh 0 r)] at hi
    unfold prim
    linarith
  · exact ⟨0, fun x hx => (hn ⟨x, hx⟩).elim⟩

lemma trace_unique {W : Set Plane} {f : Plane → ℝ} {s t z c : ℝ}
    (ho : IsOpen (fiber W s)) (ht : t ∈ closure (fiber W s))
    (hg : MemLp g 2 volume)
    (he : line f s =ᵐ[volume.restrict (fiber W s)] prim g c)
    (hz : TraceAt W f s t z) : prim g c t = z := by
  obtain ⟨v, hv, hv', hvz⟩ := hz
  have hc := prim_cont hg c
  have h := Measure.eqOn_open_of_ae_eq (he.symm.trans hv') ho hc.continuousOn hv.continuousOn
  exact (h.closure hc hv ht).trans hvz

end

/-! ### Necessity -/
section

variable {A : Normals n} {o : Point} {b : Frame} {i : Fin n} {s : ℝ}
  {u : Point → ℝ} {f : Fin n → Point → ℝ}

lemma on_cell (hA : Poly A) (hu : ∀ i, EqOn u (f i) (facet o A i)) :
    EqOn (u ∘ chart o A b) (f i ∘ chart o A b) (cell A b i) :=
  fun _ hp => hu i (cell_facet o hA hp)

lemma section_eq {w v : Plane → ℝ} (he : EqOn w v (cell A b i)) (s : ℝ) :
    line w s =ᵐ[volume.restrict (fiber (cell A b i) s)] line v s := by
  filter_upwards [ae_restrict_mem (open_section A b i s).measurableSet] with t ht
  exact he (show (s, t) ∈ cell A b i from ht)

lemma face_lp {w v : Plane → ℝ} (he : EqOn w v (cell A b i))
    (h : MemLp w 2 (volume.restrict (cell A b i))) :
    MemLp v 2 (volume.restrict (cell A b i)) := by
  apply h.ae_eq
  filter_upwards [ae_restrict_mem (cell_open A b i).measurableSet] with _ hp
  exact he hp

lemma from_surface (hA : Poly A) (hs : SurfaceH1 o A u)
    (hu : ∀ i, EqOn u (f i) (facet o A i)) : FaceH1 o A f ∧ Compatible o A f := by
  constructor
  · intro i b
    obtain ⟨hw, G, hg, hl⟩ := hs b
    refine ⟨face_lp (on_cell hA hu) (hw.mono_measure
      (Measure.restrict_mono_set _ (fun _ h => h.1))), G, hg, ?_⟩
    filter_upwards [hl] with s h
    obtain ⟨hlp, c, hc⟩ := h
    refine ⟨hlp, c, (section_eq (on_cell hA hu) s).symm.trans ?_⟩
    exact ae_restrict_of_ae_restrict_of_subset (fun _ h => h.1) hc
  · intro b i j
    obtain ⟨_, G, _, hl⟩ := hs b
    filter_upwards [hl] with s h
    obtain ⟨hlp, c, hc⟩ := h
    intro t _ _
    have he (k : Fin n) :
        TraceAt (cell A b k) (f k ∘ chart o A b) s t (prim (line G s) c t) := by
      refine ⟨prim (line G s) c, prim_cont hlp c, ?_, rfl⟩
      apply (section_eq (on_cell hA hu) s).symm.trans
      exact ae_restrict_of_ae_restrict_of_subset (fun _ h => h.1) hc
    exact ⟨_, he i, he j⟩

end

/-! ### A transverse section -/
section

variable {A : Normals n} {o : Point} {b : Frame} {s : ℝ}
  {u : Point → ℝ} {f : Fin n → Point → ℝ}

/-- Glue across every crossing on one good line. All pieces here have
already been expressed using the same candidate partial derivative g. -/
lemma one_line (hA : Poly A) (hu : ∀ i, EqOn u (f i) (facet o A i))
    (hr : Regular A b s)
    (hcov : ∀ᵐ t : ℝ, (s, t) ∈ square → ∃ i, (s, t) ∈ cell A b i)
    (he : ∀ i j, ∀ t : ℝ, (s, t) ∈ square → chart o A b (s, t) ∈ edge o A i j →
      ∃ z : ℝ, TraceAt (cell A b i) (f i ∘ chart o A b) s t z ∧
        TraceAt (cell A b j) (f j ∘ chart o A b) s t z)
    {g : ℝ → ℝ} (hg : MemLp g 2 volume)
    (hp : ∀ i, ∃ c : ℝ, line (f i ∘ chart o A b) s
      =ᵐ[volume.restrict (fiber (cell A b i) s)] prim g c) :
    ∃ z : ℝ, line (u ∘ chart o A b) s
      =ᵐ[volume.restrict (fiber square s)] prim g z := by
  have hw : MeasurableSet (fiber square s) :=
    measurable_square.preimage (measurable_const.prodMk measurable_id)
  by_cases hs : s ∈ window
  · let D := fun i => fiber (cell A b i) s
    choose c hc using hp
    have hD : window ⊆ ⋃ i, closure (D i) := by
      apply closure_cover
      filter_upwards [hcov] with t ht
      exact fun h => ht ⟨hs, h⟩
    have agree : ∀ i j, ∀ t ∈ window, t ∈ closure (D i) → t ∈ closure (D j) →
        c i = c j := by
      intro i j t ht hi hj
      by_cases hij : i = j
      · rw [hij]
      obtain ⟨z, zi, zj⟩ := he i j t ⟨hs, ht⟩ (on_edge hA o hr hij hi hj)
      have h₁ := trace_unique (open_section A b i s) hi hg (hc i) zi
      have h₂ := trace_unique (open_section A b j s) hj hg (hc j) zj
      exact add_right_cancel (h₁.trans h₂.symm)
    obtain ⟨z, hz⟩ := offsets c hD agree
    refine ⟨z, ?_⟩
    have hpieces : ∀ᵐ t : ℝ, ∀ i, t ∈ D i →
        line (f i ∘ chart o A b) s t = prim g (c i) t :=
      ae_all_iff.mpr fun i => (ae_restrict_iff' (open_section A b i s).measurableSet).mp (hc i)
    apply (ae_restrict_iff' hw).mpr
    filter_upwards [hcov, hpieces] with t h ht
    intro hst
    obtain ⟨i, hi⟩ := h hst
    have e := ht i hi
    rw [hz i t hst.2 (subset_closure hi)] at e
    exact (on_cell hA hu hi).trans e
  · refine ⟨0, ?_⟩
    filter_upwards [ae_restrict_mem hw] with t ht
    exact (hs ht.1).elim

end

/-! ### Sufficiency -/
section

variable {A : Normals n} {o : Point} {b : Frame} {s : ℝ}
  {u : Point → ℝ} {f : Fin n → Point → ℝ}

lemma unified {G : Fin n → Plane → ℝ}
    (hs : ∀ i, MemLp (line (G i) s) 2 volume ∧
      ∃ c : ℝ, line (f i ∘ chart o A b) s
        =ᵐ[volume.restrict (fiber (cell A b i) s)] prim (line (G i) s) c)
    (hg : MemLp (line (mix A b G) s) 2 volume) (i : Fin n) :
    ∃ d : ℝ, line (f i ∘ chart o A b) s
      =ᵐ[volume.restrict (fiber (cell A b i) s)] prim (line (mix A b G) s) d := by
  obtain ⟨hi, c, hc⟩ := hs i
  have he : EqOn (line (G i) s) (line (mix A b G) s) (fiber (cell A b i) s) :=
    fun t ht => (mix_eq G (show (s, t) ∈ cell A b i from ht)).symm
  obtain ⟨d, hd⟩ := change_prim (section_interval A b i s) hi hg he c
  refine ⟨d, hc.trans ?_⟩
  filter_upwards [ae_restrict_mem (open_section A b i s).measurableSet] with _ ht
  exact hd ht

lemma to_surface (hA : Poly A) (hu : ∀ i, EqOn u (f i) (facet o A i))
    (hf : FaceH1 o A f) (he : Compatible o A f) : SurfaceH1 o A u := by
  intro b
  refine ⟨square_lp hA b (fun i => face_lp (on_cell hA hu).symm (hf i b).1), ?_⟩
  choose G hG hl using fun i => (hf i b).2
  refine ⟨mix A b G, mix_lp (fun i => (hG i).restrict _), ?_⟩
  have htr := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => he b i j
  filter_upwards [regular_ae hA b, covered hA b, ae_all_iff.mpr hl, htr]
    with s hr hc hs ht
  have hg := mix_line_lp (G := G) A b (s := s) (fun i => (hs i).1)
  exact ⟨hg, one_line hA hu hr hc ht hg (unified hs hg)⟩

lemma realize (o : Point) (A : Normals n) (f : Fin n → Point → ℝ) :
    ∃ u : Point → ℝ, ∀ i, EqOn u (f i) (facet o A i) := by
  refine ⟨fun x => ∑ i, (facet o A i).indicator (f i) x, ?_⟩
  intro i x hx
  change (∑ j, (facet o A j).indicator (f j) x) = f i x
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => (hx.2 j hji).ne hj.1) _
  · simp

end

end
end Glue211703

open OMA.S_mo_211703 Glue211703

theorem OMA.solution : type_of% @OMA.S_mo_211703.main := by
  intro n o A hA f
  constructor
  · rintro ⟨u, hs, hu⟩
    exact from_surface hA hs hu
  · rintro ⟨hf, he⟩
    obtain ⟨u, hu⟩ := realize o A f
    exact ⟨u, to_surface hA hu hf he, hu⟩
