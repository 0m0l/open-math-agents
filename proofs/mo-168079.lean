import OMAStatements.S_mo_168079
import Mathlib

noncomputable section

namespace OMA.S_mo_168079
def Cut (f : ℝ → ℝ) (S : Finset ℝ) : Prop :=
  ∀ t ∉ S, ∀ u, MatchCell S t u → (0 < f t ↔ 0 < f u) ∧ (f t < 0 ↔ f u < 0)

section Arithmetic

open Polynomial

variable {d e : ℕ} {S T : Finset ℝ} {f g : ℝ → ℝ}

theorem PW.mono (hf : PW d S f) (h : S ⊆ T) : PW d T f := by
  intro t ht
  obtain ⟨p, hp, he⟩ := hf t (fun hs => ht (h hs))
  exact ⟨p, hp, fun u hu => he u (fun a ha => hu a (h ha))⟩

theorem Cut.mono (hf : Cut f S) (h : S ⊆ T) : Cut f T := by
  intro t ht u hu
  exact hf t (fun hs => ht (h hs)) u (fun a ha => hu a (h ha))

theorem PW.const (d : ℕ) (S : Finset ℝ) (c : ℝ) : PW d S (fun _ => c) := by
  intro _ _
  refine ⟨C c * (1+X^2)^d, (natDegree_C_mul_le _ _).trans ?_, ?_⟩
  · rw [mul_comm 2 d]
    apply natDegree_pow_le_of_le
    exact (natDegree_add_le _ _).trans (by simp)
  · intro u _
    have h : 0 < 1 + u^2 := by positivity
    simp [h.ne']

theorem PW.add (hf : PW d S f) (hg : PW d S g) : PW d S (fun t => f t + g t) := by
  intro t ht
  obtain ⟨p, hp, ep⟩ := hf t ht
  obtain ⟨q, hq, eq⟩ := hg t ht
  refine ⟨p+q, natDegree_add_le_of_degree_le hp hq, fun u hu => ?_⟩
  simp only [ep u hu, eq u hu, eval_add, add_div]

theorem PW.sub (hf : PW d S f) (hg : PW d S g) : PW d S (fun t => f t - g t) := by
  intro t ht
  obtain ⟨p, hp, ep⟩ := hf t ht
  obtain ⟨q, hq, eq⟩ := hg t ht
  refine ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq), fun u hu => ?_⟩
  simp only [ep u hu, eq u hu, eval_sub, sub_div]

theorem PW.scale (hf : PW d S f) (c : ℝ) : PW d S (fun t => c * f t) := by
  intro t ht
  obtain ⟨p, hp, ep⟩ := hf t ht
  refine ⟨C c*p, (natDegree_C_mul_le _ _).trans hp, fun u hu => ?_⟩
  simp only [ep u hu, eval_C_mul, mul_div_assoc]

theorem PW.mul (hf : PW d S f) (hg : PW e S g) : PW (d+e) S (fun t => f t * g t) := by
  intro t ht
  obtain ⟨p, hp, ep⟩ := hf t ht
  obtain ⟨q, hq, eq⟩ := hg t ht
  refine ⟨p*q, ?_, fun u hu => ?_⟩
  · rw [Nat.mul_add]
    exact natDegree_mul_le_of_le hp hq
  · simp only [ep u hu, eq u hu, eval_mul, pow_add, div_mul_div_comm]

theorem PW.sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} (hF : ∀ i, PW d S (F i)) :
    PW d S (fun t => ∑ i, F i t) := by
  classical
  suffices ∀ s : Finset ι, PW d S (fun t => ∑ i ∈ s, F i t) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using PW.const d S 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hF i).add ih

theorem PW.shiftX (R : ℝ) (S : Finset ℝ) : PW 1 S (shiftX R) := by
  intro _ _
  refine ⟨C R * (1-X^2), (natDegree_C_mul_le _ _).trans ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans (by simp)
  · intro u _
    simp [OMA.S_mo_168079.shiftX]

theorem PW.shiftY (R : ℝ) (S : Finset ℝ) : PW 1 S (shiftY R) := by
  intro _ _
  refine ⟨C R * (C 2 * X), (natDegree_C_mul_le _ _).trans ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · intro u _
    simp [OMA.S_mo_168079.shiftY]

theorem PW.pos (hf : PW 1 S f) (hc : Cut f S) : PW 1 S (fun t => max 0 (f t)) := by
  intro t ht
  by_cases hp : 0 < f t
  · obtain ⟨p, hd, he⟩ := hf t ht
    exact ⟨p, hd, fun u hu => (max_eq_right ((hc t ht u hu).1.mp hp).le).trans (he u hu)⟩
  · refine ⟨0, by simp, fun u hu => ?_⟩
    have h : f u ≤ 0 := le_of_not_gt fun h' => hp ((hc t ht u hu).1.mpr h')
    simp [max_eq_left h]

/-- The numerator of a global degree-one representation has at most two
roots. A polynomial that vanishes identically needs no events. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos704.erdos_704.variants.davies_lower.R1.H1.lean#L1697-L1755 (via LTS Wiki)
theorem cut_exists_exact (hf : PW 1 ∅ f) :
    ∃ T : Finset ℝ, T.card ≤ 2 ∧ Cut f T ∧
      ∀ t : ℝ, t ∈ T ↔ f t = 0 ∧ ∃ u, f u ≠ 0 := by
  classical
  obtain ⟨p, hp, he⟩ := hf 0 (by simp)
  have hrep (x : ℝ) : f x = p.eval x / (1+x^2) := by
    simpa using he x (by simp [MatchCell])
  refine ⟨p.roots.toFinset,
    (Multiset.toFinset_card_le _).trans (p.card_roots'.trans (by simpa using hp)), ?_, ?_⟩
  case refine_2 =>
    intro t
    have hz (u : ℝ) : f u = 0 ↔ p.eval u = 0 := by
      rw [hrep, div_eq_zero_iff]
      simp [(show 0 < 1 + u^2 by positivity).ne']
    by_cases h0 : p = 0
    · simp [hrep, h0]
    have hne : ∃ u, f u ≠ 0 := by
      by_contra! hc
      exact h0 (Polynomial.funext fun u => by simpa using (hz u).mp (hc u))
    rw [Multiset.mem_toFinset, mem_roots h0, hz]
    exact ⟨fun h => ⟨h, hne⟩, fun h => h.1⟩
  intro t ht u hu
  by_cases hp0 : p = 0
  · simp [hrep, hp0]
  have hs : 0 ∉ Set.uIcc (p.eval t) (p.eval u) := by
    intro h
    obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc (a := t) (b := u) p.continuous.continuousOn h
    have hx' : x ∈ p.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr hx0)
    have hn : t ≠ x := fun h' => ht (h'.symm ▸ hx')
    have := hu x hx'
    rw [Set.mem_uIcc] at hx
    grind
  have ht' : 0 < 1 + t^2 := by positivity
  have hu' : 0 < 1 + u^2 := by positivity
  rw [Set.mem_uIcc] at hs
  simp only [hrep, lt_div_iff₀ ht', lt_div_iff₀ hu', div_lt_iff₀ ht', div_lt_iff₀ hu', zero_mul]
  grind

theorem cut_exists (hf : PW 1 ∅ f) : ∃ T : Finset ℝ, T.card ≤ 2 ∧ Cut f T := by
  obtain ⟨T, hT, h, _⟩ := cut_exists_exact hf
  exact ⟨T, hT, h⟩

private theorem combine_cut {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, PW 1 ∅ (f i)) :
    ∃ S : Finset ℝ, S.card ≤ 2 * Fintype.card ι ∧ (∀ i, Cut (f i) S) ∧
      ∀ t : ℝ, t ∈ S ↔ ∃ i, f i t = 0 ∧ ∃ u, f i u ≠ 0 := by
  classical
  choose T hT hcut hmem using fun i => cut_exists_exact (hf i)
  refine ⟨Finset.univ.biUnion T, ?_, ?_, ?_⟩
  · simpa [Nat.mul_comm] using Finset.card_biUnion_le_card_mul Finset.univ T 2 (fun i _ => hT i)
  · exact fun i => (hcut i).mono fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  · intro t
    simp [Finset.mem_biUnion, hmem]

end Arithmetic

section VerticalArea
open Set Filter MeasureTheory
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-333683.lean#L20-L51 (via LTS Wiki)
private lemma hasDerivAt_posPart_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hEq : (fun y : ℝ => (max 0 y) ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [max_eq_left (le_of_lt hy)]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    simpa [max_eq_left (le_of_lt hx)] using h0.congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, mul_zero, zero_pow two_ne_zero, sub_zero, zero_add]
    have hnorm : Tendsto (fun t : ℝ => ‖t⁻¹ • (max 0 t) ^ 2‖) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t : ℝ => ‖t‖) (fun t => ?_) ?_
      · simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_pow, abs_abs]
        by_cases ht : t = 0
        · simp [ht]
        · have hle : |max 0 t| ≤ |t| := by
            rcases le_total 0 t with h | h
            · simp [max_eq_right h]
            · simp [max_eq_left h]
          have h1 : |max 0 t| ^ 2 ≤ |t| ^ 2 := by nlinarith [abs_nonneg (max 0 t), abs_nonneg t]
          have hpos : 0 < |t| := abs_pos.mpr ht
          calc |t|⁻¹ * |max 0 t| ^ 2 ≤ |t|⁻¹ * |t| ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hpos))
            _ = |t| := by field_simp
      · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · have hEq : (fun y : ℝ => (max 0 y) ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [max_eq_right (le_of_lt hy)]
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    simpa [max_eq_right (le_of_lt hx)] using hsq.congr_of_eventuallyEq hEq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-333683.lean#L53-L56 (via LTS Wiki)
private lemma hasDerivAt_comp' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun y => f (g y)) (f' * g') x :=
  hf.comp x hg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-333683.lean#L58-L60 (via LTS Wiki)
private lemma hasDerivAt_max_zero_sq {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => (max 0 (u s)) ^ 2) (2 * max 0 (u t) * u') t :=
  hasDerivAt_comp' hu (hasDerivAt_posPart_sq (u t))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/mo-385193.R1.lean#L116-L119 (via LTS Wiki)
private theorem overlap_interval (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = (max a (min b d)) - (max a (min b c)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The positive part of an affine function has a continuous primitive
even when the line crosses the horizontal axis. -/
private theorem ramp_integral (L U p q : ℝ) :
    ramp L U p q = ∫ x in L..U, max 0 (p*x+q) := by
  unfold ramp
  split
  · rename_i hp
    simp [hp, intervalIntegral.integral_const, smul_eq_mul]
  · rename_i hp
    rw [sub_div]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (max 0 (p*x+q))^2 / (2*p))
    · intro x _
      have hd : HasDerivAt (fun t => p*t+q) p x := by
        simpa using ((hasDerivAt_id' x).const_mul p).add_const q
      have heq : 2 * max 0 (p*x+q) * p / (2*p) = max 0 (p*x+q) := by field_simp
      have ht := (hasDerivAt_max_zero_sq hd).div_const (2*p)
      rw [heq] at ht
      exact ht
    · exact (show Continuous (fun x => max 0 (p*x+q)) by fun_prop).intervalIntegrable _ _

/-- Express the vertical intersection by inclusion and exclusion. -/
private theorem overlap_length (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) =
      max 0 (b-c) - max 0 (b-d) - max 0 (a-c) + max 0 (a-d) := by
  have clip (z : ℝ) : max a (min b z) = b - max 0 (b-z) + max 0 (a-z) := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [overlap_interval a b c d hab hcd, clip, clip]
  ring

theorem overlap_eq {P Q : Trap} (hP : P.Valid) (hQ : Q.Valid) :
    overlap P Q = formula P Q := by
  have hi (p q : ℝ) :
      IntervalIntegrable (fun x => max 0 (p*x+q)) volume (left P Q) (right P Q) :=
    (show Continuous (fun x => max 0 (p*x+q)) by fun_prop).intervalIntegrable _ _
  unfold formula overlap
  simp only [ramp_integral]
  rw [← intervalIntegral.integral_sub (hi _ _) (hi _ _),
    ← intervalIntegral.integral_sub ((hi _ _).sub (hi _ _)) (hi _ _),
    ← intervalIntegral.integral_add (((hi _ _).sub (hi _ _)).sub (hi _ _)) (hi _ _)]
  apply intervalIntegral.integral_congr_Ioo_of_le (le_max_left _ _)
  intro x hx
  obtain ⟨hL,hU⟩ := hx
  have hlo := max_lt_iff.mp hL
  have hhi := lt_min_iff.mp ((lt_max_iff.mp hU).resolve_left hL.not_gt)
  have hp := hP.2 x ⟨hlo.1.le,hhi.1.le⟩
  have hq := hQ.2 x ⟨hlo.2.le,hhi.2.le⟩
  have line (a b c d : ℝ) : (a-c)*x + (b-d) = (a*x+b) - (c*x+d) := by ring
  simp only [line]
  exact overlap_length _ _ _ _ hp hq

theorem Trap.Valid.move {P : Trap} (hP : P.Valid) (x y : ℝ) :
    (P.move x y).Valid := by
  unfold Trap.Valid Trap.move
  dsimp only
  refine ⟨add_le_add_left hP.1 _, ?_⟩
  intro z hz
  have h := hP.2 (z-x) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  linarith

end VerticalArea

/-- Under translation each slope difference is constant, including
the parallel case. The endpoints and intercepts vary continuously. -/
theorem formula_cont (P Q : Trap) :
    Continuous (fun z : ℝ × ℝ => formula P (Q.move z.1 z.2)) := by
  have term (p a b c : ℝ) : Continuous (fun z : ℝ × ℝ =>
      ramp (left P (Q.move z.1 z.2)) (right P (Q.move z.1 z.2))
        p (a - (b + z.2 - c*z.1))) := by
    simp only [ramp, right, left, Trap.move]
    by_cases hp : p = 0
    · simp only [if_pos hp]
      fun_prop
    · simp only [if_neg hp]
      exact Continuous.div_const (by fun_prop) _
  exact (((term (P.t-Q.b) P.T Q.B Q.b).sub
    (term (P.t-Q.t) P.T Q.T Q.t)).sub
    (term (P.b-Q.b) P.B Q.B Q.b)).add
    (term (P.b-Q.t) P.B Q.T Q.t)


section
open MeasureTheory

theorem Trap.measurable (P : Trap) : MeasurableSet P.region :=
  measurableSet_region_between_cc
    (f := fun x : ℝ => P.b*x + P.B) (g := fun x : ℝ => P.t*x + P.T)
    (by fun_prop) (by fun_prop) measurableSet_Icc

theorem region_move (P : Trap) (x y : ℝ) (z : ℝ × ℝ) :
    z ∈ (P.move x y).region ↔ (z.1 - x, z.2 - y) ∈ P.region := by
  simp only [Trap.move, Trap.region, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor <;> rintro ⟨⟨hl,hr⟩,hb,ht⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

-- Adapt the product-measure and indicator argument to vertical sections of closed regions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Arxiv.2607.03582.volume_lpSum_le.lean#L621-L643 (via LTS Wiki)
theorem region_area (P Q : Trap) :
    volume (P.region ∩ Q.region) = ENNReal.ofReal (overlap P Q) := by
  let S := Set.Icc (left P Q) (min P.r Q.r)
  let lo := fun x => max (P.b*x+P.B) (Q.b*x+Q.B)
  let hi := fun x => min (P.t*x+P.T) (Q.t*x+Q.T)
  let height := fun x => max 0 (hi x - lo x)
  have hsec (x y : ℝ) :
      (x,y) ∈ P.region ∩ Q.region ↔ x ∈ S ∧ y ∈ Set.Icc (lo x) (hi x) := by
    simp only [Set.mem_inter_iff, Trap.region, Set.mem_ofPred_eq, S, left, hi, lo,
      Set.mem_Icc, max_le_iff, le_min_iff]
    tauto
  have hint : overlap P Q = ∫ x in S, height x := by
    unfold overlap right
    by_cases h : left P Q ≤ min P.r Q.r
    · rw [max_eq_right h, intervalIntegral.integral_of_le h]
      exact integral_Icc_eq_integral_Ioc.symm
    · rw [max_eq_left (le_of_not_ge h), intervalIntegral.integral_same]
      simp [S, Set.Icc_eq_empty_of_lt (lt_of_not_ge h)]
  have hcont : Continuous height := by unfold height hi lo; fun_prop
  have hi' : IntegrableOn height S volume := hcont.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict S] height := Filter.Eventually.of_forall fun _ => le_max_left _ _
  rw [Measure.volume_eq_prod, Measure.prod_apply (P.measurable.inter Q.measurable),
    hint, ofReal_integral_eq_lintegral_ofReal hi' hn, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · have he : Prod.mk x ⁻¹' (P.region ∩ Q.region) = Set.Icc (lo x) (hi x) := by
      ext y
      exact (hsec x y).trans (and_iff_right hx)
    rw [he, Set.indicator_of_mem hx, Real.volume_Icc]
    simp [height]
  · have he : Prod.mk x ⁻¹' (P.region ∩ Q.region) = ∅ := by
      ext y
      exact (hsec x y).trans (by simp [hx])
    rw [he, Set.indicator_of_notMem hx, measure_empty]

end

section PolygonArea
open Set MeasureTheory

-- Apply translation invariance to the common part, as in:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/wp-reinhardt-s-conjecture.R1.lean#L94-L96 (via LTS Wiki)
private theorem move_disjoint {A B : Trap}
    (hd : AEDisjoint volume A.region B.region) (x y : ℝ) :
    AEDisjoint volume (A.move x y).region (B.move x y).region := by
  have he : (A.move x y).region ∩ (B.move x y).region =
      (fun z : ℝ × ℝ => z + (-x, -y)) ⁻¹' (A.region ∩ B.region) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, region_move, sub_eq_add_neg]
    rfl
  rw [AEDisjoint, he, measure_preimage_add_right]
  exact hd

-- The finite almost-disjoint area sum adapts this argument to product indices.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-215848.lean#L126-L137 (via LTS Wiki)
theorem poly_area {n m : ℕ} (P : Poly n) (Q : Poly m) (x y : ℝ) :
    volume (shared P Q x y) = ENNReal.ofReal (score P Q x y) := by
  let W (k : Fin n × Fin m) := (P.piece k.1).region ∩ ((Q.piece k.2).move x y).region
  have hU : shared P Q x y = ⋃ k, W k := by
    ext z
    simp only [shared, Poly.region, W, mem_inter_iff, mem_ofPred_eq, mem_iUnion,
      Prod.exists, region_move]
    exact ⟨fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨i,j,hi,hj⟩, fun ⟨i,j,hi,hj⟩ => ⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩
  have hd : Pairwise (fun k l => AEDisjoint volume (W k) (W l)) := by
    intro k l hkl
    by_cases h : k.1 = l.1
    · have h' : k.2 ≠ l.2 := fun h₂ => hkl (Prod.ext h h₂)
      exact (move_disjoint (Q.disjoint h') x y).mono inter_subset_right inter_subset_right
    · exact (P.disjoint h).mono inter_subset_left inter_subset_left
  have hm (k) : NullMeasurableSet (W k) volume :=
    ((P.piece k.1).measurable.inter ((Q.piece k.2).move x y).measurable).nullMeasurableSet
  have hpos (i j) : 0 ≤ formula (P.piece i) ((Q.piece j).move x y) := by
    rw [← overlap_eq (P.valid i) ((Q.valid j).move x y)]
    exact intervalIntegral.integral_nonneg_of_forall (le_max_left _ _) (fun _ => le_max_left _ _)
  rw [hU, measure_iUnion₀ (f := W) hd hm, tsum_fintype, Fintype.sum_prod_type, score,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hpos i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hpos i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [W]
  rw [region_area, overlap_eq (P.valid i) ((Q.valid j).move x y)]

end PolygonArea

section PairArithmetic
variable {P Q : Trap} {R : ℝ} {S : Finset ℝ}

private theorem side_pw (P Q : Trap) (R : ℝ) (S : Finset ℝ) (i : Side) :
    PW 1 S (side P Q R i) := by
  rcases i with ⟨b, c⟩
  cases b
  · exact PW.const 1 S (if c then P.r else P.l)
  · exact (PW.const 1 S (if c then Q.r else Q.l)).add (PW.shiftX R S)

private theorem offset_pw (P Q : Trap) (R : ℝ) (S : Finset ℝ) (i : Side) :
    PW 1 S (offset P Q R i) :=
  (PW.const 1 S (if i.1 then P.T else P.B)).sub
    (((PW.const 1 S (if i.2 then Q.T else Q.B)).add (PW.shiftY R S)).sub
      ((PW.shiftX R S).scale (if i.2 then Q.t else Q.b)))

private theorem test_pw (P Q : Trap) (R : ℝ) (k : TestIdx) :
    PW 1 ∅ (testLine P Q R k) := by
  rcases k with ⟨i,j⟩ | ⟨i,j⟩
  · exact (side_pw P Q R ∅ i).sub (side_pw P Q R ∅ j)
  · exact ((side_pw P Q R ∅ j).scale (slope P Q i)).add (offset_pw P Q R ∅ i)

/-- Each endpoint of the intersection strip agrees with one of the
four original endpoints throughout a cell. -/
private theorem side_choices (hc : ∀ k, Cut (testLine P Q R k) S) (t : ℝ) (ht : t ∉ S) :
    ∃ i j : Side, ∀ u, MatchCell S t u →
      left P (Q.move (shiftX R u) (shiftY R u)) = side P Q R i u ∧
      right P (Q.move (shiftX R u) (shiftY R u)) = side P Q R j u := by
  let a := side P Q R
  have mono (i j : Side) (hij : a i t ≤ a j t) (u) (hu : MatchCell S t u) :
      a i u ≤ a j u := by
    have hx : 0 < a i t - a j t ↔ 0 < a i u - a j u :=
      (hc (.inl (i,j)) t ht u hu).1
    exact sub_nonpos.mp (le_of_not_gt fun h => (not_lt.mpr (sub_nonpos.mpr hij)) (hx.mpr h))
  have mx (i j : Side) : ∃ k, ∀ u, MatchCell S t u → max (a i u) (a j u) = a k u := by
    rcases le_total (a i t) (a j t) with h | h
    · exact ⟨j, fun u hu => max_eq_right (mono i j h u hu)⟩
    · exact ⟨i, fun u hu => max_eq_left (mono j i h u hu)⟩
  have mn (i j : Side) : ∃ k, ∀ u, MatchCell S t u → min (a i u) (a j u) = a k u := by
    rcases le_total (a i t) (a j t) with h | h
    · exact ⟨i, fun u hu => min_eq_left (mono i j h u hu)⟩
    · exact ⟨j, fun u hu => min_eq_right (mono j i h u hu)⟩
  obtain ⟨i, hi⟩ := mx (false,false) (true,false)
  obtain ⟨j, hj⟩ := mn (false,true) (true,true)
  obtain ⟨k, hk⟩ := mx i j
  refine ⟨i,k,fun u hu => ⟨hi u hu, ?_⟩⟩
  change max (max (a (false,false) u) (a (true,false) u))
    (min (a (false,true) u) (a (true,true) u)) = a k u
  rw [hi u hu, hj u hu, hk u hu]

private theorem ramp_pw_fixed {L U q : ℝ → ℝ} {p : ℝ}
    (hl : PW 1 S L) (hu : PW 1 S U) (hq : PW 1 S q)
    (cl : Cut (fun t => p * L t + q t) S) (cu : Cut (fun t => p * U t + q t) S) :
    PW 2 S (fun t => ramp (L t) (U t) p (q t)) := by
  by_cases hp : p = 0
  · subst p
    simp only [zero_mul, zero_add] at cl
    simp only [ramp, if_true]
    exact (hu.sub hl).mul (hq.pos cl)
  · have bu := ((hu.scale p).add hq).pos cu
    have bl := ((hl.scale p).add hq).pos cl
    simpa only [ramp, if_neg hp, pow_two, div_eq_inv_mul] using
      (((bu.mul bu).sub (bl.mul bl)).scale ((2 * p)⁻¹))

private theorem ramp_pw (hc : ∀ k, Cut (testLine P Q R k) S) (v : Side) :
    PW 2 S (fun t =>
      let Z := Q.move (shiftX R t) (shiftY R t)
      ramp (left P Z) (right P Z) (slope P Q v) (offset P Q R v t)) := by
  intro t ht
  obtain ⟨i, j, h⟩ := side_choices hc t ht
  have H := ramp_pw_fixed (p := slope P Q v) (side_pw P Q R S i)
    (side_pw P Q R S j) (offset_pw P Q R S v) (hc (.inr (v,i))) (hc (.inr (v,j)))
  obtain ⟨p,hp,he⟩ := H t ht
  refine ⟨p,hp,fun u hu => ?_⟩
  dsimp only
  rw [(h u hu).1, (h u hu).2]
  exact he u hu

theorem formula_pw (hc : ∀ k, Cut (testLine P Q R k) S) :
    PW 2 S (fun t => formula P (Q.move (shiftX R t) (shiftY R t))) :=
  (((ramp_pw hc (true,false)).sub (ramp_pw hc (true,true))).sub
    (ramp_pw hc (false,false))).add (ramp_pw hc (false,true))

end PairArithmetic


open Polynomial in
theorem critical_card (p : Polynomial ℝ) (hp : p.natDegree ≤ 4) : (critical p).card ≤ 4 := by
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  rw [critPoly, coeff_sub, coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_mul_X p (k+1),
    coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k+2+1)]
  by_cases hk : k = 3
  · subst k
    norm_num
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k+1)]
    ring

-- The two cases below use the local extremum and zero-derivative arguments from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-47078.lean#L36-L63 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-390388.R1.H2.lean#L1019-L1024 (via LTS Wiki)
theorem critical_min (p : Polynomial ℝ) (t : ℝ)
    (h : IsLocalMin (fun s : ℝ => p.eval s / (1+s^2)^2) t) :
    t ∈ critical p ∨ ∀ a b : ℝ, p.eval a / (1+a^2)^2 = p.eval b / (1+b^2)^2 := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => p.eval u / (1+u^2)^2)
      ((critPoly p).eval s / (1+s^2)^3) s := by
    have hd₁ := ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id' s).pow 2)).pow 2
    have hpos : 0 < 1 + s^2 := by positivity
    convert! (p.hasDerivAt s).div hd₁ (by dsimp; positivity) using 1
    simp [critPoly]
    field_simp
    ring
  by_cases hc : critPoly p = 0
  · right
    apply is_const_of_deriv_eq_zero (f := fun u : ℝ => p.eval u / (1+u^2)^2)
      (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv, hc]
    simp
  · left
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hc).mpr
    exact (div_eq_zero_iff.mp (h.hasDerivAt_eq_zero (hd t))).resolve_right (by positivity)

section CellCandidates
open Finset Filter Topology

-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Library/L3467.lean#L24-L28 (via LTS Wiki)
private theorem cell_union_bound {β γ : Type} [DecidableEq γ] (s : Finset β) (t : β → Finset γ) (c : ℕ)
    (h : ∀ x ∈ s, (t x).card ≤ c) : (s.biUnion t).card ≤ s.card * c := by
  calc (s.biUnion t).card ≤ ∑ x ∈ s, (t x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by rw [Finset.sum_const, smul_eq_mul]

private theorem match_by_rank {S : Finset ℝ} {t u : ℝ} (ht : t ∉ S) (hu : u ∉ S)
    (he : cellRank S t = cellRank S u) : MatchCell S t u := by
  have mono (x y : ℝ) (hxy : x ≤ y) :
      S.filter (· < x) ⊆ S.filter (· < y) := by
    intro a ha
    obtain ⟨hm, hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hm, hl.trans_le hxy⟩
  have hf : S.filter (· < t) = S.filter (· < u) := by
    rcases le_total t u with h | h
    · exact eq_of_subset_of_card_le (mono t u h) he.ge
    · exact (eq_of_subset_of_card_le (mono u t h) he.le).symm
  intro a ha
  have hi : a < t ↔ a < u := by
    have h := Finset.ext_iff.mp hf a
    simpa [ha] using h
  have hta : t ≠ a := fun h => ht (h.symm ▸ ha)
  have hua : u ≠ a := fun h => hu (h.symm ▸ ha)
  exact ⟨⟨fun h => lt_of_le_of_ne (le_of_not_gt (mt hi.mpr (not_lt_of_ge h.le))) hua,
    fun h => lt_of_le_of_ne (le_of_not_gt (mt hi.mp (not_lt_of_ge h.le))) hta⟩, hi⟩

private theorem match_near {S : Finset ℝ} {t u : ℝ} (ht : t ∉ S)
    (h : MatchCell S u t) : ∀ᶠ z in 𝓝 t, MatchCell S u z := by
  unfold MatchCell
  rw [eventually_all_finset]
  intro a ha
  have hta : t ≠ a := fun he => ht (he.symm ▸ ha)
  rcases lt_or_gt_of_ne hta with hlt | hgt
  · have hua := (h a ha).1.mpr hlt
    filter_upwards [gt_mem_nhds hlt] with z hz
    exact ⟨iff_of_true hua hz, iff_of_false hua.not_gt (show z < a from hz).not_gt⟩
  · have hau := (h a ha).2.mpr hgt
    filter_upwards [lt_mem_nhds hgt] with z hz
    exact ⟨iff_of_false hau.not_gt (show a < z from hz).not_gt, iff_of_true hau hz⟩

/-- The size and completeness guarantees hold for every choice of samples
and polynomial representatives allowed by the rule. -/
theorem candidate_spec {S T : Finset ℝ} {F : ℝ → ℝ} (h : CandidateList S F T) :
    T.card ≤ 6*S.card + 5 ∧ ∀ t, IsLocalMin F t → ∃ u ∈ T, F t = F u := by
  obtain ⟨I, a, p, hI, hrep, rfl⟩ := h
  constructor
  · have hsubset : I ⊆ range (S.card + 1) := by
      intro i hi
      obtain ⟨t, _, rfl⟩ := (hI i).mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
    have hcard := card_le_card hsubset
    rw [card_range] at hcard
    refine (card_union_le _ _).trans ?_
    have hbound := cell_union_bound I (fun i => insert (a i) (critical (p i))) 5
      (fun i hi => (card_insert_le _ _).trans
        (Nat.succ_le_succ (critical_card (p i) (hrep i hi).2.2.1)))
    omega
  intro t ht
  by_cases hts : t ∈ S
  · exact ⟨t, mem_union_left _ hts, rfl⟩
  let i := cellRank S t
  have hi : i ∈ I := (hI i).mpr ⟨t, hts, rfl⟩
  obtain ⟨hos, hr, _, he⟩ := hrep i hi
  have hm := match_by_rank hos hts hr
  have heq : F =ᶠ[𝓝 t] fun z => (p i).eval z / (1 + z^2)^2 :=
    (match_near hts hm).mono he
  rcases critical_min (p i) t (ht.congr heq) with hc | hc
  · exact ⟨t, mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_insert_of_mem hc⟩), rfl⟩
  refine ⟨a i, mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_insert_self _ _⟩), ?_⟩
  rw [he t hm, he (a i) (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)]
  exact hc _ _

theorem candidates {S : Finset ℝ} {F : ℝ → ℝ} (h : PW 2 S F) :
    ∃ T, CandidateList S F T ∧ T.card ≤ 6*S.card + 5 ∧
      ∀ t, IsLocalMin F t → ∃ u ∈ T, F t = F u := by
  classical
  let I := (range (S.card + 1)).filter (fun i => ∃ t ∉ S, cellRank S t = i)
  have hI (i : ℕ) : i ∈ I ↔ ∃ t ∉ S, cellRank S t = i := by
    refine ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨?_, hi⟩⟩
    obtain ⟨t, _, rfl⟩ := hi
    exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
  choose! a ha hr using fun i hi => (hI i).mp hi
  choose! p hp hf using fun i hi => h (a i) (ha i hi)
  let T := S ∪ I.biUnion (fun i => insert (a i) (critical (p i)))
  have hlist : CandidateList S F T :=
    ⟨I, a, p, hI, fun i hi => ⟨ha i hi, hr i hi, hp i hi, hf i hi⟩, rfl⟩
  exact ⟨T, hlist, candidate_spec hlist⟩

end CellCandidates

theorem dirs_card (R : ℝ) (T : Finset ℝ) : (dirs R T).card ≤ T.card + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)

private theorem chart_radius (R t : ℝ) : shiftX R t ^ 2 + shiftY R t ^ 2 = R ^ 2 := by
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  unfold shiftX shiftY
  field_simp
  ring

theorem dirs_valid {R : ℝ} {T : Finset ℝ} :
    ∀ z ∈ dirs R T, z.1^2 + z.2^2 = R^2 := by
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · simp
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    exact chart_radius R t

/-- Recover the rational parameter away from the omitted point. -/
private theorem chart_recover {R x y : ℝ} (hz : x^2+y^2 = R^2) (hne : R+x ≠ 0) :
    shiftX R (y/(R+x)) = x ∧ shiftY R (y/(R+x)) = y := by
  have hd : 1 + (y / (R + x)) ^ 2 ≠ 0 := by positivity
  constructor
  · rw [shiftX, div_eq_iff hd]
    field_simp
    linear_combination -(R+x)*hz
  · rw [shiftY, div_eq_iff hd]
    field_simp
    linear_combination -y*hz

theorem circle_min {G : ℝ → ℝ → ℝ} (h : Continuous (fun z : ℝ × ℝ => G z.1 z.2))
    {R : ℝ} (hr : 0 < R) {T : Finset ℝ}
    (hc : ∀ t, IsLocalMin (fun u => G (shiftX R u) (shiftY R u)) t →
      ∃ u ∈ T, G (shiftX R t) (shiftY R t) = G (shiftX R u) (shiftY R u)) :
    ∃ z ∈ dirs R T, z.1^2 + z.2^2 = R^2 ∧
      ∀ x y : ℝ, x^2+y^2 = R^2 → G z.1 z.2 ≤ G x y := by
  let K := {z : ℝ × ℝ | z.1^2 + z.2^2 = R^2}
  have hK : IsCompact K := by
    refine (isCompact_Icc (a := (-R,-R)) (b := (R,R))).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) ?_
    rintro ⟨x,y⟩ hxy
    change x^2 + y^2 = R^2 at hxy
    have hx := sq_le_sq.mp (show x^2 ≤ R^2 by nlinarith [sq_nonneg y])
    have hy := sq_le_sq.mp (show y^2 ≤ R^2 by nlinarith [sq_nonneg x])
    rw [abs_of_pos hr, abs_le] at hx hy
    exact ⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩
  have hzero : (-R, (0:ℝ)) ∈ K := by simp [K]
  obtain ⟨⟨x,y⟩, hxy, hmin⟩ := hK.exists_isMinOn ⟨_, hzero⟩ h.continuousOn
  change x^2+y^2 = R^2 at hxy
  have hbest (a b : ℝ) (hab : a^2+b^2 = R^2) : G x y ≤ G a b :=
    hmin (show (a,b) ∈ K from hab)
  by_cases hne : R+x = 0
  · have hx : x = -R := by linarith
    have hy : y = 0 := by rw [hx] at hxy; nlinarith
    refine ⟨(-R,0), Finset.mem_insert_self _ _, hzero, ?_⟩
    simpa only [hx, hy] using hbest
  let t := y/(R+x)
  obtain ⟨hx,hy⟩ := chart_recover hxy hne
  have hlocal : IsLocalMin (fun u => G (shiftX R u) (shiftY R u)) t := by
    apply Filter.Eventually.of_forall
    intro u
    change G (shiftX R (y/(R+x))) (shiftY R (y/(R+x))) ≤ G (shiftX R u) (shiftY R u)
    rw [hx, hy]
    exact hbest _ _ (chart_radius R u)
  obtain ⟨u,hu,he⟩ := hc t hlocal
  refine ⟨(shiftX R u, shiftY R u),
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu), chart_radius R u, ?_⟩
  intro a b hab
  change G (shiftX R u) (shiftY R u) ≤ G a b
  rw [← he, show t = y/(R+x) from rfl, hx, hy]
  exact hbest a b hab

end OMA.S_mo_168079

open OMA.S_mo_168079

theorem OMA.solution : type_of% @OMA.S_mo_168079.main := by
  intro n m P Q R hR
  let L := fun k : Fin n × Fin m × TestIdx =>
    testLine (P.piece k.1) (Q.piece k.2.1) R k.2.2
  obtain ⟨B, hb, hc, he⟩ := combine_cut L (fun _ => test_pw _ _ _ _)
  refine ⟨poly_area P Q, ⟨B,he⟩, ?_⟩
  intro S hs
  have hsb : S = B := Finset.ext fun t => (hs t).trans (he t).symm
  subst S
  have hb' : B.card ≤ 64*n*m := by
    refine hb.trans (le_of_eq ?_)
    simp [TestIdx, Side, Fintype.card_sum, Fintype.card_prod]
    ring
  let g := fun i j t => formula (P.piece i) ((Q.piece j).move (shiftX R t) (shiftY R t))
  have hp : PW 2 B (along P Q R) :=
    PW.sum (F := fun i t => ∑ j, g i j t) (fun i =>
      PW.sum (F := g i) (fun j => formula_pw (fun k => hc (i,j,k))))
  obtain ⟨T, hT, _⟩ := candidates hp
  refine ⟨hb', hp, ⟨T,hT⟩, ?_⟩
  intro U hu
  obtain ⟨hcU, hlocal⟩ := candidate_spec hu
  have hcscore : Continuous (fun z : ℝ × ℝ => score P Q z.1 z.2) := by
    unfold score
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      formula_cont (P.piece i) (Q.piece j)
  have hmin : ∃ z ∈ dirs R U, z.1^2 + z.2^2 = R^2 ∧
      ∀ x y : ℝ, x^2 + y^2 = R^2 → score P Q z.1 z.2 ≤ score P Q x y := by
    rcases hR.eq_or_lt with h | h
    · subst R
      refine ⟨(-0,0), Finset.mem_insert_self _ _, by simp, ?_⟩
      intro x y hxy
      have hx : x = 0 := by nlinarith [sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x]
      simp [hx, hy]
    · exact circle_min (G := score P Q) hcscore h hlocal
  obtain ⟨z, hz, _, hbest⟩ := hmin
  refine ⟨?_, dirs_valid, ⟨z,hz,fun w hw => hbest w.1 w.2 (dirs_valid w hw)⟩, ?_⟩
  · have hc := dirs_card R U
    linarith
  · intro w _ hw x y hxy
    rw [poly_area, poly_area]
    exact ENNReal.ofReal_le_ofReal ((hw z hz).trans (hbest x y hxy))

end
