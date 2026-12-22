import OMAStatements.S_mo_357519
import Mathlib

/-!
# A linear Cauchy test and the circular exception
Source: https://mathoverflow.net/questions/357519
Credit: @Cameron-Lyons

A folded continuous trace avoiding a point has a continuous logarithm about
that point. After the simple pole is cleared the boundary winds once.
We count interior zeros by elementary factorization and uniqueness of
lifts for the exponential covering. The image of a Lipschitz interval
has empty interior, so no interior point can land on the trace. The same
argument with zero winding proves rigidity of the linear test. Comparing
different poles then reduces to preservation of length under a reciprocal
map. The reflected solution exists for every circular trace.
-/

namespace OMA.S_mo_357519

open Filter Set Function Metric Complex MeasureTheory
open scoped Topology BigOperators Real NNReal ENNReal ComplexConjugate

noncomputable section

/-! ## The fold on the boundary -/

lemma disk_sub : disk ⊆ disc := ball_subset_closedBall

lemma rim_sub : rim ⊆ disc := sphere_subset_closedBall

lemma in_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk]

lemma on_rim {z : ℂ} : z ∈ rim ↔ ‖z‖ = 1 := by simp [rim]

lemma rim_ex {z : ℂ} (hz : z ∈ rim) : z ∉ disk :=
  fun h => (in_disk.mp h).ne (on_rim.mp hz)

lemma rim_ne {z a : ℂ} (hz : z ∈ rim) (ha : a ∈ disk) : z - a ≠ 0 :=
  sub_ne_zero.mpr (fun he => rim_ex hz (he.symm ▸ ha))

lemma rim_or_disk {z : ℂ} (hz : z ∈ disc) : z ∈ rim ∨ z ∈ disk :=
  (le_iff_eq_or_lt.mp (show dist z (0 : ℂ) ≤ 1 from hz))

lemma cl_disk : closure disk = disc := closure_ball _ (by norm_num)

lemma rim_mem {z : ℂ} (hz : z ∈ rim) : z ∈ closure disk := cl_disk.symm ▸ rim_sub hz

lemma disk0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos

lemma rim1 : (1 : ℂ) ∈ rim := on_rim.mpr norm_one

lemma fold_conj {z : ℂ} (hz : z ∈ rim) : conj z ∈ rim := by
  rw [on_rim, norm_conj, on_rim.mp hz]

lemma fold_mem (h : Welding) (z : ℂ) : foldValue h z ∈ segmentI := by
  unfold foldValue
  split_ifs with hz
  · have hn := on_rim.mp (h ⟨conj z, hz⟩).property
    have he := abs_le.mp (abs_re_le_norm (h ⟨conj z, hz⟩).val)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by norm_num, by norm_num⟩

lemma fold_cont (h : Welding) : ContinuousOn (foldValue h) rim := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e (z : ↥rim) : ↥rim := ⟨conj z.val, fold_conj z.property⟩
  have he : Continuous e :=
    (continuous_conj.comp continuous_subtype_val).subtype_mk _
  have heq : rim.domRestrict (foldValue h) = fun z => 2 * (h (e z)).val.re := by
    ext z
    simp [Set.domRestrict, foldValue, e]
  rw [heq]
  exact continuous_const.mul
    (continuous_re.comp (continuous_subtype_val.comp (h.continuous.comp he)))

/-! ## A logarithmic representation and its unique index -/

def orbit (t : ℝ) := exp ((t : ℂ) * I)

lemma orbit_mem (t : ℝ) : orbit t ∈ rim :=
  on_rim.mpr (norm_exp_ofReal_mul_I _)

lemma fold_onto (h : Welding) (x : ℝ) (hx : x ∈ segmentI) :
    ∃ z ∈ rim, foldValue h z = x := by
  let t := Real.arccos (x / 2)
  let w : ↥rim := ⟨orbit t, orbit_mem t⟩
  let z := h.symm w
  refine ⟨conj z.val, fold_conj z.property, ?_⟩
  have h₁ := hx.1
  have h₂ := hx.2
  have he : foldValue h (conj z.val) = 2 * w.val.re := by
    unfold foldValue
    rw [dif_pos (fold_conj (fold_conj z.property))]
    have hzz : (⟨conj (conj z.val), fold_conj (fold_conj z.property)⟩ : ↥rim) = z :=
      Subtype.ext (starRingEnd_self_apply _)
    rw [hzz]
    simp [z]
  rw [he]
  change 2 * (exp ((t : ℂ) * I)).re = x
  rw [exp_ofReal_mul_I_re, Real.cos_arccos (by linarith) (by linarith)]
  ring

def Turn (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ l : ℂ → ℂ, ContinuousOn l rim ∧ ∀ z ∈ rim, f z = z ^ n * exp (l z)

lemma turn_unique {f : ℂ → ℂ} {m n : ℕ} (hm : Turn f m) (hn : Turn f n) : m = n := by
  obtain ⟨l, hl, h₁⟩ := hm
  obtain ⟨k, hk, h₂⟩ := hn
  let u (t : ℝ) := ((m : ℂ) * (t * I) + l (orbit t)) -
    ((n : ℂ) * (t * I) + k (orbit t))
  have ho : Continuous orbit := by unfold orbit; fun_prop
  have hu : Continuous u := by
    have hl' : Continuous (l ∘ orbit) := hl.comp_continuous ho (fun t => orbit_mem t)
    have hk' : Continuous (k ∘ orbit) := hk.comp_continuous ho (fun t => orbit_mem t)
    unfold u
    exact (Continuous.add (by fun_prop) hl').sub (Continuous.add (by fun_prop) hk')
  have hex : ∀ t : ℝ, exp (u t) = 1 := by
    intro t
    have he := (h₁ _ (orbit_mem t)).symm.trans (h₂ _ (orbit_mem t))
    unfold u
    rw [exp_sub]
    refine (div_eq_one_iff_eq (exp_ne_zero _)).mpr ?_
    rw [exp_add, exp_add, exp_nat_mul, exp_nat_mul]
    exact he
  have heq : u = fun _ => u 0 := by
    refine isCoveringMap_exp.eq_of_comp_eq hu continuous_const ?_ 0 rfl
    ext1 s
    exact Subtype.ext ((hex s).trans (hex 0).symm)
  have he := congrFun heq (2 * π)
  simp only [u, orbit, ofReal_mul, ofReal_ofNat, ofReal_zero, zero_mul, mul_zero,
    exp_two_pi_mul_I, exp_zero, zero_add] at he
  have hh : (m : ℂ) * (2 * π * I) = (n : ℂ) * (2 * π * I) := by
    linear_combination he
  exact_mod_cast mul_right_cancel₀
    (show (2 * π * I : ℂ) ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hh

/-! ## Logarithms on convex sets and a linear factor -/

lemma convex_log {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty)
    {f : E → ℂ} (hf : ContinuousOn f s) (h₀ : ∀ x ∈ s, f x ≠ 0) :
    ∃ l : E → ℂ, ContinuousOn l s ∧ ∀ x ∈ s, f x = exp (l x) := by
  classical
  let _ := hs.contractibleSpace hne
  let _ := hs.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := hne
  let p : ↥s := ⟨a, ha⟩
  let F : C(↥s, ℂ) := ⟨s.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (a₀ := p) (e₀ := log (f a)) (exp_log (h₀ a ha))
    (fun x => h₀ x.val x.property)
  refine ⟨fun z => if hz : z ∈ s then L ⟨z,hz⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert L.continuous using 1
    ext1 z
    simp [Set.domRestrict]
  · intro z hz
    simp only [dif_pos hz]
    exact (congrFun hL ⟨z,hz⟩).symm

lemma turn_zero {f : ℂ → ℂ} (hf : ContinuousOn f disc) (h : ∀ z ∈ disc, f z ≠ 0) :
    Turn f 0 := by
  obtain ⟨l, hl, he⟩ := convex_log (convex_closedBall (0 : ℂ) 1) ⟨0, disk_sub disk0⟩ hf h
  exact ⟨l, hl.mono rim_sub, fun z hz => by simpa using he z (rim_sub hz)⟩

lemma turn_linear {a : ℂ} (ha : a ∈ disk) : Turn (fun z => z - a) 1 := by
  let g (z : ℂ) := 1 - a * conj z
  have hg : ∀ z ∈ disc, g z ≠ 0 := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa [disc] using hz
    have hlt : ‖a * conj z‖ < 1 := by
      rw [norm_mul, norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg a) hn).trans_lt (in_disk.mp ha)
    exact sub_ne_zero.mpr (fun he => hlt.ne (by rw [← he, norm_one]))
  obtain ⟨l, hl, he⟩ := convex_log (convex_closedBall (0 : ℂ) 1) ⟨0, disk_sub disk0⟩
    (by unfold g; fun_prop : ContinuousOn g disc) hg
  refine ⟨l, hl.mono rim_sub, fun z hz => ?_⟩
  rw [pow_one, ← he z (rim_sub hz)]
  have hmul : z * conj z = 1 := by rw [mul_conj', on_rim.mp hz]; norm_num
  unfold g
  linear_combination a * hmul

/-! ## Index rules and finiteness of the zero set -/

lemma Turn.ne {f : ℂ → ℂ} {n : ℕ} (ht : Turn f n) : ∀ z ∈ rim, f z ≠ 0 := by
  obtain ⟨g, -, hg⟩ := ht
  intro z hz
  have h : z ≠ 0 := by
    intro h
    simpa [h] using on_rim.mp hz
  rw [hg z hz]
  exact mul_ne_zero (pow_ne_zero n h) (exp_ne_zero _)

lemma Turn.congr {f g : ℂ → ℂ} {n : ℕ} (ht : Turn f n) (he : EqOn g f rim) :
    Turn g n := by
  obtain ⟨l, hl, h⟩ := ht
  exact ⟨l, hl, fun z hz => (he hz).trans (h z hz)⟩

lemma Turn.mul {f g : ℂ → ℂ} {m n : ℕ} (hf : Turn f m) (hg : Turn g n) :
    Turn (fun z => f z * g z) (m + n) := by
  obtain ⟨l, hl, h⟩ := hf
  obtain ⟨k, hk, h'⟩ := hg
  refine ⟨l + k, hl.add hk, fun z hz => ?_⟩
  simp only [h z hz, h' z hz, Pi.add_apply, exp_add, pow_add]
  ring

lemma turn_power {a : ℂ} (ha : a ∈ disk) (n : ℕ) : Turn (fun z => (z - a)^n) n := by
  obtain ⟨l, hl, h⟩ := turn_linear ha
  refine ⟨fun z => n * l z, continuousOn_const.mul hl, fun z hz => ?_⟩
  simp only [h z hz, pow_one, exp_nat_mul, mul_pow]

lemma disk_analytic {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f disk) :
    AnalyticOnNhd ℂ f disk :=
  hf.differentiableOn.analyticOnNhd isOpen_ball

lemma not_zero_near {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f disk)
    (h : ∀ z ∈ rim, f z ≠ 0) {a : ℂ} (ha : a ∈ disk) :
    ¬ ∀ᶠ z in 𝓝 a, f z = 0 := by
  intro he
  have heq : EqOn f (fun _ => 0) disk := (disk_analytic hf).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected ha he
  exact h 1 rim1 (heq.of_subset_closure hf.continuousOn_ball continuousOn_const
    disk_sub cl_disk.ge (rim_sub rim1))

lemma finite_zeros {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f disk)
    (h : ∀ z ∈ rim, f z ≠ 0) :
    (disc \ {z | f z ≠ 0}).Finite := by
  apply (isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro z hz
  rcases rim_or_disk hz with hr | hd
  · have hh : ∀ᶠ w in 𝓝[disc] z, f w ≠ 0 :=
      (hf.continuousOn_ball z hz).eventually (eventually_ne_nhds (h z hr))
    refine mem_of_superset (nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hh))
      (fun w hw => or_iff_not_imp_right.mpr fun he => hw (not_not.mp he))
  · have h' := ((disk_analytic hf z hd).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      (not_zero_near hf h hd)
    exact mem_of_superset h' fun _ ht => Or.inl ht

/-! ## Remove an interior zero at full multiplicity -/

lemma factor_at {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f disk)
    (h : ∀ z ∈ rim, f z ≠ 0) {a : ℂ} (ha : a ∈ disk) (hfa : f a = 0) :
    ∃ (n : ℕ) (g : ℂ → ℂ), 0 < n ∧ DiffContOnCl ℂ g disk ∧ g a ≠ 0 ∧
      ∀ z, f z = (z - a)^n * g z := by
  obtain ⟨n, u, hu, hn, he⟩ :=
    (disk_analytic hf a ha).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
      (not_zero_near hf h ha)
  simp only [smul_eq_mul] at he
  have hn' : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := he.self_of_nhds
    rw [hz, pow_zero, one_mul, hfa] at hh
    exact hn hh.symm
  let g (z : ℂ) := if z = a then u a else f z / (z - a)^n
  have hgu : g =ᶠ[𝓝 a] u := by
    filter_upwards [he] with z hz
    by_cases hza : z = a
    · simp [g, hza]
    · rw [show g z = f z / (z - a)^n from if_neg hza, hz,
        mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hza))]
  have hg (z : ℂ) (hz : z ≠ a) :
      g =ᶠ[𝓝 z] (fun w => f w / (w - a)^n) := by
    filter_upwards [eventually_ne_nhds hz] with w hw using if_neg hw
  have hd (z : ℂ) (hz : z ∈ disk) : DifferentiableAt ℂ g z := by
    by_cases hza : z = a
    · subst z
      exact (hu.congr hgu.symm).differentiableAt
    · apply DifferentiableAt.congr_of_eventuallyEq _ (hg z hza)
      exact (hf.differentiableAt isOpen_ball hz).div (by fun_prop)
        (pow_ne_zero _ (sub_ne_zero.mpr hza))
  refine ⟨n, g, hn', ⟨fun z hz => (hd z hz).differentiableWithinAt, ?_⟩, by simpa [g], ?_⟩
  · intro z hz
    by_cases hza : z = a
    · subst z
      exact (hd a ha).continuousAt.continuousWithinAt
    · refine ContinuousWithinAt.congr_of_eventuallyEq ?_
        ((hg z hza).filter_mono nhdsWithin_le_nhds) (hg z hza).eq_of_nhds
      exact (hf.continuousOn z hz).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hza))
  · intro z
    by_cases hza : z = a
    · simp [hza, hfa, zero_pow hn'.ne']
    · rw [(hg z hza).eq_of_nhds]
      exact (mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.mpr hza))).symm

/-! ## Zero counting without differentiating the boundary data -/

lemma has_turn_aux {s : Set ℂ} (hs : s.Finite) :
    ∀ f : ℂ → ℂ, DiffContOnCl ℂ f disk → (∀ z ∈ rim, f z ≠ 0) →
      (∀ z ∈ disc, f z = 0 → z ∈ s) → ∃ n, Turn f n := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro f hf _ hz
    exact ⟨0, turn_zero hf.continuousOn_ball fun z hm h => hz z hm h⟩
  | @insert a s _ _ ih =>
    intro f hf hr hz
    by_cases ha : a ∈ disc ∧ f a = 0
    · have ha' := (rim_or_disk ha.1).resolve_left fun h => hr _ h ha.2
      obtain ⟨k, g, -, hg, hga, he⟩ := factor_at hf hr ha' ha.2
      have hn : ∀ z, g z = 0 → f z = 0 := fun z h => by rw [he, h, mul_zero]
      obtain ⟨n, h⟩ := ih g hg (fun z h h' => hr z h (hn z h')) (fun z h h' =>
        (hz z h (hn z h')).resolve_left fun hza => hga (hza ▸ h'))
      exact ⟨k+n, ((turn_power ha' k).mul h).congr fun z _ => he z⟩
    · exact ih f hf hr (fun z h h' => (hz z h h').resolve_left
        fun hza => ha (hza ▸ And.intro h h'))

lemma has_turn {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f disk) (h : ∀ z ∈ rim, f z ≠ 0) :
    ∃ n, Turn f n :=
  has_turn_aux (finite_zeros hf h) f hf h fun _ hz he => ⟨hz, fun hh => hh he⟩

lemma pull_factor {f : ℂ → ℂ} {N : ℕ} (hf : DiffContOnCl ℂ f disk) (ht : Turn f N)
    {a : ℂ} (ha : a ∈ disk) (hfa : f a = 0) :
    ∃ (k n : ℕ) (g : ℂ → ℂ), 0 < k ∧ k+n = N ∧ DiffContOnCl ℂ g disk ∧
      Turn g n ∧ ∀ z, f z = (z - a)^k * g z := by
  obtain ⟨k, g, hk, hg, -, he⟩ := factor_at hf ht.ne ha hfa
  obtain ⟨n, hn⟩ := has_turn hg (fun z h h' => ht.ne z h (by rw [he, h', mul_zero]))
  have h : Turn f (k+n) := ((turn_power ha k).mul hn).congr fun z _ => he z
  exact ⟨k, n, g, hk, turn_unique h ht, hg, hn, he⟩

lemma nowhere_zero {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f disk) (ht : Turn f 0) :
    ∀ a ∈ disc, f a ≠ 0 := by
  intro a ha hfa
  have ha' := (rim_or_disk ha).resolve_left fun hr => ht.ne _ hr hfa
  obtain ⟨k, n, -, hk, hn, -⟩ := pull_factor hf ht ha' hfa
  omega

lemma single_root {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f disk) (ht : Turn f 1) :
    ∃ a ∈ disk, ∃ g : ℂ → ℂ, DiffContOnCl ℂ g disk ∧ (∀ z ∈ disc, g z ≠ 0) ∧
      ∀ z, f z = (z - a) * g z := by
  have he : ∃ a ∈ disc, f a = 0 := by
    by_contra! h
    exact zero_ne_one (turn_unique (turn_zero hf.continuousOn_ball h) ht)
  obtain ⟨a, ha, hfa⟩ := he
  have ha' := (rim_or_disk ha).resolve_left fun hr => ht.ne _ hr hfa
  obtain ⟨k, n, g, hk, hn, hg, ht', he⟩ := pull_factor hf ht ha' hfa
  have he₁ : k = 1 := by omega
  have he₀ : n = 0 := by omega
  subst k n
  exact ⟨a, ha', g, hg, nowhere_zero hg ht', fun z => by simpa using he z⟩

/-! ## Solving the linear boundary condition -/

lemma projection_data {h : Welding} {a z : ℂ} {g : ℝ → ℂ} (hz : z ∈ rim) :
    projection h a g z = traceData h a g z := by
  unfold projection
  rw [if_neg (rim_ex hz)]

lemma passes_hol {h : Welding} {a : ℂ} {g : ℝ → ℂ} (hp : Passes h a g) :
    DiffContOnCl ℂ (projection h a g) disk := by
  refine ⟨?_, cl_disk.symm ▸ hp.2⟩
  obtain ⟨K, hK⟩ := hp.1
  have hc : ContinuousOn (traceData h a g) rim :=
    (continuousOn_id.sub continuousOn_const).mul (hK.continuousOn.comp
      (fold_cont h) (fun z _ => fold_mem h z))
  have hd := (hasFPowerSeriesOn_cauchy_integral (R := 1) (c := 0)
    (f := traceData h a g) (by simpa using hc.circleIntegrable (by norm_num))
      one_pos).differentiableOn
  rw [Metric.eball_coe, NNReal.coe_one] at hd
  exact hd.congr fun z hz => by unfold projection; rw [if_pos hz]

lemma cauchy_recovery {h : Welding} {a : ℂ} {g : ℝ → ℂ} {P : ℂ → ℂ}
    (hP : DiffContOnCl ℂ P disk) (he : EqOn P (traceData h a g) rim) :
    EqOn (projection h a g) P disc := by
  intro w hw
  rcases rim_or_disk hw with hr | hd
  · exact (projection_data hr).trans (he hr).symm
  · unfold projection
    rw [if_pos hd]
    refine Eq.trans ?_ (hP.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hd)
    exact congrArg ((2 * π * I : ℂ)⁻¹ • ·) (circleIntegral.integral_congr
      (by norm_num) (fun z hz => by rw [he hz]))

lemma test_necessary {h : Welding} {a : ℂ} {g : ℝ → ℂ} {P : ℂ → ℂ}
    (hP : Weld h a g P) : Passes h a g :=
  ⟨⟨1, hP.2.1.1⟩, hP.2.2.1.continuousOn_ball.congr
    (cauchy_recovery hP.2.2.1 hP.2.2.2.2.1)⟩

/-! ## A holomorphic function with folded rectifiable trace is constant -/

def Regular (g : ℝ → ℂ) := ∃ K : ℝ≥0, LipschitzOnWith K g segmentI

lemma thin {g : ℝ → ℂ} (hg : Regular g) :
    ¬ (interior (g '' segmentI)).Nonempty := by
  intro ho
  obtain ⟨K, hK⟩ := hg
  have hle := hK.dimH_image_le.trans (dimH_mono (subset_univ segmentI))
  rw [Real.dimH_of_nonempty_interior ho, finrank_real_complex, Real.dimH_univ] at hle
  norm_num at hle

lemma trace_turn (h : Welding) {g : ℝ → ℂ} (hg : Regular g) {w : ℂ}
    (hw : w ∉ g '' segmentI) :
    Turn (fun z => g (foldValue h z) - w) 0 := by
  obtain ⟨K, hK⟩ := hg
  obtain ⟨l, hl, he⟩ := convex_log (convex_Icc (-2 : ℝ) 2)
    ⟨0, by norm_num⟩ (f := fun t => g t - w)
      (hK.continuousOn.sub continuousOn_const)
      (fun t ht => sub_ne_zero.mpr fun h => hw ⟨t, ht, h⟩)
  refine ⟨l ∘ foldValue h, hl.comp (fold_cont h) (fun z _ => fold_mem h z), fun z _ => ?_⟩
  simpa using he (foldValue h z) (fold_mem h z)

lemma folded_constant (h : Welding) {g : ℝ → ℂ} (hg : Regular g)
    {P : ℂ → ℂ} (hf : DiffContOnCl ℂ P disk)
    (hP : ∀ z ∈ rim, P z = g (foldValue h z)) :
    ∃ b, (∀ z ∈ disc, P z = b) ∧ (∀ t ∈ segmentI, g t = b) := by
  have hi : P '' disk ⊆ g '' segmentI := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hw
    have ht : Turn (fun y => P y - P z) 0 :=
      (trace_turn h hg hw).congr (fun y hy => by rw [hP y hy])
    exact nowhere_zero (hf.sub diffContOnCl_const) ht z (disk_sub hz) (sub_self _)
  obtain ⟨b, hb⟩ | ho := (disk_analytic hf).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected
  · have he : EqOn P (fun _ => b) disc :=
      (show EqOn P (fun _ => b) disk from fun z hz => hb z hz).of_subset_closure
        hf.continuousOn_ball continuousOn_const disk_sub cl_disk.ge
    refine ⟨b, fun _ hz => he hz, ?_⟩
    intro t ht
    obtain ⟨z, hz, rfl⟩ := fold_onto h _ ht
    exact (hP z hz).symm.trans (he (rim_sub hz))
  · exact (thin hg ((show (P '' disk).Nonempty from ⟨P 0, 0, disk0, rfl⟩).mono
      (interior_maximal hi (ho disk Subset.rfl isOpen_ball)))).elim

/-! ## Cancellation of the residue gives uniqueness modulo constants -/

lemma no_pole {h : Welding} {g : ℝ → ℂ} {P : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ disk) (hg : Regular g) (hP : DiffContOnCl ℂ P disk)
    (he : EqOn P (traceData h a g) rim) (h₀ : P a = 0) :
    ∃ b, ∀ t ∈ segmentI, g t = b := by
  have hd : DiffContOnCl ℂ (dslope P a) disk := by
    have hn : disk ∈ 𝓝 a := isOpen_ball.mem_nhds ha
    exact ⟨(differentiableOn_dslope hn).mpr hP.differentiableOn,
      (continuousOn_dslope (mem_of_superset hn subset_closure)).mpr
        ⟨hP.continuousOn, hP.differentiableAt isOpen_ball ha⟩⟩
  have hb (z : ℂ) (hz : z ∈ rim) : dslope P a z = g (foldValue h z) := by
    apply mul_left_cancel₀ (rim_ne hz ha)
    have hh := sub_smul_dslope P a z
    rw [smul_eq_mul, h₀, sub_zero, he hz] at hh
    exact hh
  obtain ⟨b, -, h⟩ := folded_constant h hg hd hb
  exact ⟨b,h⟩

lemma genuine_pole {h : Welding} {g : ℝ → ℂ} {P : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ disk) (hg : UnitSpeed g) (hP : DiffContOnCl ℂ P disk)
    (he : EqOn P (traceData h a g) rim) : P a ≠ 0 := by
  intro h₀
  obtain ⟨b, hb⟩ := no_pole ha ⟨1,hg.1⟩ hP he h₀
  have hv : eVariationOn g segmentI = 0 :=
    (eVariationOn.eq_zero_iff _).mpr fun x hx y hy => by rw [hb x hx, hb y hy, edist_self]
  have heq := hg.2 (-2) (by norm_num [segmentI]) 2 (by norm_num [segmentI]) (by norm_num)
  unfold segmentI at hv
  rw [hv] at heq
  norm_num at heq

lemma Regular.scale {g : ℝ → ℂ} (hg : Regular g) (c : ℂ) :
    Regular (fun t => c * g t) := by
  obtain ⟨K,hK⟩ := hg
  refine ⟨‖c‖₊ * K, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  simp only [NNReal.coe_mul, coe_nnnorm, dist_eq_norm, ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hK.dist_le_mul x hx y hy)
    (norm_nonneg _)

lemma compare_trace {h : Welding} {g k : ℝ → ℂ} {P Q : ℂ → ℂ} {a c : ℂ}
    (ha : a ∈ disk) (hg : Regular g) (hk : Regular k)
    (hP : DiffContOnCl ℂ P disk) (hQ : DiffContOnCl ℂ Q disk)
    (he : EqOn P (traceData h a g) rim) (hf : EqOn Q (traceData h a k) rim)
    (hc : Q a = c * P a) : ∃ b, ∀ t ∈ segmentI, k t = c * g t + b := by
  let F := fun z => Q z - c * P z
  obtain ⟨L, hL⟩ := hg.scale c
  obtain ⟨K, hK⟩ := hk
  have hd : DiffContOnCl ℂ F disk :=
    ⟨hQ.differentiableOn.sub (hP.differentiableOn.const_mul c),
      hQ.continuousOn.sub (continuousOn_const.mul hP.continuousOn)⟩
  have hb : EqOn F (traceData h a (fun t => k t - c * g t)) rim := by
    intro z hz
    unfold F
    rw [he hz, hf hz]
    unfold traceData
    ring
  obtain ⟨b, hb⟩ := no_pole ha ⟨K+L, hK.sub hL⟩ hd hb (sub_eq_zero.mpr hc)
  exact ⟨b, fun t ht => sub_eq_iff_eq_add'.mp (hb t ht)⟩

/-! ## Each value off the curve has exactly one preimage -/

def clear (P : ℂ → ℂ) (a w z : ℂ) := P z - (z - a) * w

def ratio (P : ℂ → ℂ) (a z : ℂ) := P z / (z - a)

lemma clear_hol {P : ℂ → ℂ} (hP : DiffContOnCl ℂ P disk) (a w : ℂ) :
    DiffContOnCl ℂ (clear P a w) disk :=
  ⟨hP.differentiableOn.sub (by fun_prop), hP.continuousOn.sub (by fun_prop)⟩

lemma clear_one {h : Welding} {a w : ℂ} {P : ℂ → ℂ} {g : ℝ → ℂ}
    (ha : a ∈ disk) (hg : Regular g)
    (he : EqOn P (traceData h a g) rim) (hw : w ∉ g '' segmentI) :
    Turn (clear P a w) 1 := by
  refine ((turn_linear ha).mul (trace_turn h hg hw)).congr ?_
  intro z hz
  unfold clear
  rw [he hz]
  unfold traceData
  ring

lemma clear_iff {P : ℂ → ℂ} {a z w : ℂ} (hz : z ≠ a) :
    clear P a w z = 0 ↔ ratio P a z = w := by
  unfold clear ratio
  rw [sub_eq_zero, div_eq_iff (sub_ne_zero.mpr hz), mul_comm w]

lemma fiber {h : Welding} {a w : ℂ} {P : ℂ → ℂ} {g : ℝ → ℂ}
    (ha : a ∈ disk) (hg : Regular g) (hd : DiffContOnCl ℂ P disk) (hn : P a ≠ 0)
    (he : EqOn P (traceData h a g) rim) (hw : w ∉ g '' segmentI) :
    ∃ z ∈ disk \ {a}, ratio P a z = w ∧
      ∀ y ∈ disk \ {a}, ratio P a y = w → y = z := by
  obtain ⟨z,hz,F,-,hF,heq⟩ :=
    single_root (clear_hol hd a w) (clear_one ha hg he hw)
  have hf : clear P a w z = 0 := by rw [heq, sub_self, zero_mul]
  have hza : z ≠ a := by
    intro e
    subst z
    exact hn (by simpa [clear] using hf)
  refine ⟨z, ⟨hz, hza⟩, (clear_iff hza).mp hf, ?_⟩
  intro y hy hr
  have hy' : y ≠ a := hy.2
  have hh := (clear_iff hy').mpr hr
  rw [heq] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (hF y (disk_sub hy.1)))

/-! ## No point of the curve is attained inside -/

lemma puncture_open (a : ℂ) : IsOpen (disk \ {a}) :=
  isOpen_ball.sdiff isClosed_singleton

lemma ratio_open {a : ℂ} {P : ℂ → ℂ} (ha : a ∈ disk) (hd : DiffContOnCl ℂ P disk)
    (hn : P a ≠ 0) {z : ℂ} (hz : z ∈ disk \ {a}) :
    𝓝 (ratio P a z) ≤ map (ratio P a) (𝓝 z) := by
  have hd' : DifferentiableOn ℂ (ratio P a) (disk \ {a}) :=
    (hd.differentiableOn.mono sdiff_subset).div (by fun_prop)
      fun _ h => sub_ne_zero.mpr h.2
  have he := hd'.analyticOnNhd (puncture_open a) z hz
  apply he.eventually_constant_or_nhds_le_map_nhds.resolve_left
  intro h
  let w := ratio P a z
  have hh : clear P a w =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [h, (puncture_open a).mem_nhds hz] with y hy hy'
    exact (clear_iff (show y ≠ a from hy'.2)).mpr hy
  have hzero := (disk_analytic (clear_hol hd a w)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected hz.1 hh
  exact hn (by simpa [clear] using hzero ha)

lemma ratio_boundary {h : Welding} {g : ℝ → ℂ} {P : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ disk) (he : EqOn P (traceData h a g) rim) {z : ℂ} (hz : z ∈ rim) :
    ratio P a z = g (foldValue h z) := by
  unfold ratio
  rw [he hz]
  exact mul_div_cancel_left₀ _ (rim_ne hz ha)

lemma excludes {h : Welding} {g : ℝ → ℂ} {P : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ disk) (hg : Regular g) (hd : DiffContOnCl ℂ P disk)
    (hn : P a ≠ 0) (he : EqOn P (traceData h a g) rim) :
    MapsTo (ratio P a) (disk \ {a}) (g '' segmentI)ᶜ := by
  intro x hx
  rintro ⟨t, ht, ht'⟩
  obtain ⟨z, hz, rfl⟩ := fold_onto h _ ht
  have heq := (ratio_boundary ha he hz).trans ht'
  have hne : x ≠ z := fun hh => rim_ex hz (hh ▸ hx.1)
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.disjoint_iff.mp (disjoint_nhds_nhds.mpr hne)
  let X := U ∩ (disk \ {a})
  let Y := V ∩ (disk \ {a})
  let O := interior (ratio P a '' X)
  have ho : O ∈ 𝓝 (ratio P a z) := by
    rw [heq]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr
      (ratio_open ha hd hn hx (image_mem_map (inter_mem hU ((puncture_open a).mem_nhds hx)))))
  have hc : ContinuousWithinAt (ratio P a) disk z :=
    ((hd.continuousOn_ball z (rim_sub hz)).mono disk_sub).div (by fun_prop) (rim_ne hz ha)
  have hza : z ≠ a := sub_ne_zero.mp (rim_ne hz ha)
  let _ := mem_closure_iff_nhdsWithin_neBot.mp (rim_mem hz)
  obtain ⟨y, hyV, hyO, hyd, hya⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hV)) (inter_mem
      (hc.preimage_mem_nhdsWithin ho) (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hza)))))
  have hy : y ∈ disk \ {a} := ⟨hyd, hya⟩
  have hYo : ratio P a '' Y ∈ 𝓝 (ratio P a y) := by
    exact ratio_open ha hd hn hy (image_mem_map (inter_mem
      (mem_interior_iff_mem_nhds.mp hyV) ((puncture_open a).mem_nhds hy)))
  have hinc : O ∩ (ratio P a '' Y) ⊆ g '' segmentI := by
    rintro w ⟨hw, y', hy', hyw⟩
    obtain ⟨x', hx', hxw⟩ := interior_subset hw
    by_contra hc'
    obtain ⟨j, -, -, hj⟩ := fiber ha hg hd hn he hc'
    have he' := (hj _ hx'.2 hxw).trans (hj _ hy'.2 hyw).symm
    exact Set.disjoint_left.mp hUV hx'.1 (he'.symm ▸ hy'.1)
  exact thin hg ⟨_, mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (inter_mem (isOpen_interior.mem_nhds hyO) hYo) hinc)⟩

/-! ## The test and its normalization -/

lemma boundary_solution (h : Welding) (a : ℂ) (ha : a ∈ disk) (g : ℝ → ℂ)
    (hg : UnitSpeed g) : Passes h a g ↔ ∃ P, Weld h a g P := by
  constructor
  · intro hp
    let P := projection h a g
    have hd : DiffContOnCl ℂ P disk := passes_hol hp
    have he : EqOn P (traceData h a g) rim := fun _ hz => projection_data hz
    have hn := genuine_pole ha hg hd he
    have hr : Regular g := hp.1
    have hm := excludes ha hr hd hn he
    refine ⟨P, ha, hg, hd, hn, he, hm, ?_, ?_⟩
    · intro x hx y hy heq
      obtain ⟨z, -, -, hu⟩ := fiber ha hr hd hn he (hm hy)
      exact (hu x hx heq).trans (hu y hy rfl).symm
    · intro w hw
      obtain ⟨z, hz, he', -⟩ := fiber ha hr hd hn he hw
      exact ⟨z, hz, he'⟩
  · rintro ⟨P, hP⟩
    exact test_necessary hP

lemma normalized (h : Welding) (a : ℂ) (ha : a ∈ disk)
    (g k : ℝ → ℂ) (hg : Passes h a g) (hk : Passes h a k)
    (he : projection h a g a = projection h a k a) :
    ∃ b : ℂ, ∀ t ∈ segmentI, k t = g t + b := by
  have hc := compare_trace (h := h) (c := 1) (g := g) (k := k)
    ha hg.1 hk.1 (passes_hol hg) (passes_hol hk)
    (fun _ hz => projection_data hz) (fun _ hz => projection_data hz)
    (by rw [one_mul, he])
  simpa only [one_mul] using hc

/-! ## Detect local changes in length from chord lengths -/

lemma speed_bound {g : ℝ → ℂ} (hg : UnitSpeed g) {u v : ℝ}
    (hu : u ∈ segmentI) (hv : v ∈ segmentI) (huv : u < v) {C : ℝ}
    (hc : 0 ≤ C) (hl : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      dist (g x) (g y) ≤ C * dist x y) : 1 ≤ C := by
  let L : ℝ≥0 := ⟨C, hc⟩
  have hk : LipschitzOnWith L g (Icc u v) := lipschitzOnWith_iff_dist_le_mul.mpr hl
  have hm := hk.comp_eVariationOn_le (g := id) (s := Icc u v) (fun _ h => h)
  rw [comp_id, hg.2 u hu v hv huv.le, eVariationOn_id_Icc] at hm
  have hr := ENNReal.toReal_mono (by finiteness) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le),
    ENNReal.coe_toReal] at hr
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (sub_pos.mpr huv)

lemma diagonal_le {g k : ℝ → ℂ} (hg : UnitSpeed g) (hk : UnitSpeed k)
    {R S : ℝ × ℝ → ℝ} (hR : ContinuousOn R (segmentI ×ˢ segmentI))
    (hS : ContinuousOn S (segmentI ×ˢ segmentI))
    (h₀ : ∀ x ∈ segmentI, 0 < R (x,x)) (h₁ : ∀ x ∈ segmentI, 0 < S (x,x))
    (he : ∀ x ∈ segmentI, ∀ y ∈ segmentI,
      R (x,y) * dist (g x) (g y) = S (x,y) * dist (k x) (k y))
    (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) : R (t,t) ≤ S (t,t) := by
  by_contra! h
  have hn : segmentI ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hm : t ∈ segmentI := mem_of_mem_nhds hn
  have hp := h₀ t hm
  have hp' := h₁ t hm
  obtain ⟨C, hC, hC'⟩ := exists_between ((div_lt_one hp).mpr h)
  have hc := (div_pos hp' hp).trans hC
  have hq : (segmentI ×ˢ segmentI) ∈ 𝓝 (t,t) := prod_mem_nhds hn hn
  have hr := hR.continuousAt hq
  have hs := hS.continuousAt hq
  have ha : ∀ᶠ p in 𝓝 (t,t), 0 < R p ∧ S p < C * R p :=
    (hr.eventually (lt_mem_nhds hp)).and
      (hs.eventually_lt (continuousAt_const.mul hr) ((div_lt_iff₀ hp).mp hC))
  obtain ⟨A,hA,B,hB,hsb⟩ := mem_nhds_prod_iff.mp ha
  obtain ⟨l,r,hlr,hinc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hn (inter_mem hA hB))
  obtain ⟨v,htv,hvr⟩ := exists_between hlr.2
  have hseg := (Icc_subset_Ioo hlr.1 hvr).trans hinc
  refine hC'.not_ge (speed_bound hg hm (hseg (right_mem_Icc.mpr htv.le)).1 htv hc.le ?_)
  intro x hx y hy
  have hxx := hseg hx
  have hyy := hseg hy
  have ht' : 0 < R (x,y) ∧ S (x,y) < C * R (x,y) := hsb ⟨hxx.2.1, hyy.2.2⟩
  have hle : dist (k x) (k y) ≤ dist x y := by
    simpa using hk.1.dist_le_mul x hxx.1 y hyy.1
  apply le_of_mul_le_mul_left _ ht'.1
  rw [he x hxx.1 y hyy.1]
  calc
    _ ≤ (C * R (x,y)) * dist (k x) (k y) := mul_le_mul_of_nonneg_right ht'.2.le dist_nonneg
    _ ≤ (C * R (x,y)) * dist x y := mul_le_mul_of_nonneg_left hle (mul_pos hc ht'.1).le
    _ = _ := by ring

/-! ## Rigid motions at a fixed pole -/

lemma diagonal_eq {g k : ℝ → ℂ} (hg : UnitSpeed g) (hk : UnitSpeed k)
    {R S : ℝ × ℝ → ℝ} (hR : ContinuousOn R (segmentI ×ˢ segmentI))
    (hS : ContinuousOn S (segmentI ×ˢ segmentI))
    (h₀ : ∀ x ∈ segmentI, 0 < R (x,x)) (h₁ : ∀ x ∈ segmentI, 0 < S (x,x))
    (he : ∀ x ∈ segmentI, ∀ y ∈ segmentI,
      R (x,y) * dist (g x) (g y) = S (x,y) * dist (k x) (k y)) :
    ∀ t ∈ segmentI, R (t,t) = S (t,t) := by
  have hh : EqOn (fun t => R (t,t)) (fun t => S (t,t)) (Ioo (-2 : ℝ) 2) := by
    intro t ht
    exact le_antisymm (diagonal_le hg hk hR hS h₀ h₁ he t ht)
      (diagonal_le hk hg hS hR h₁ h₀ (fun x hx y hy => (he x hx y hy).symm) t ht)
  have hm : MapsTo (fun t => (t,t)) segmentI (segmentI ×ˢ segmentI) :=
    fun _ h => ⟨h,h⟩
  have hc : ContinuousOn (fun t : ℝ => (t,t)) segmentI := by fun_prop
  exact fun _ ht => hh.of_subset_closure (hR.comp hc hm) (hS.comp hc hm)
    Ioo_subset_Icc_self (closure_Ioo (by norm_num : (-2:ℝ) ≠ 2)).ge ht

lemma same_pole {h : Welding} {a : ℂ} {g k : ℝ → ℂ} {P Q : ℂ → ℂ}
    (hp : Weld h a g P) (hq : Weld h a k Q) :
    ∃ c b : ℂ, ‖c‖ = 1 ∧ ∀ t ∈ segmentI, k t = c * g t + b := by
  obtain ⟨ha,hg,hP,hpa,hpe,-⟩ := hp
  obtain ⟨-,hk,hQ,hqa,hqe,-⟩ := hq
  let c := Q a / P a
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (div_ne_zero hqa hpa)
  obtain ⟨b,hb⟩ := compare_trace (c := c) ha ⟨1,hg.1⟩ ⟨1,hk.1⟩ hP hQ hpe hqe
    (div_mul_cancel₀ _ hpa).symm
  refine ⟨c,b,?_,hb⟩
  have he : ∀ x ∈ segmentI, ∀ y ∈ segmentI,
      ‖c‖ * dist (g x) (g y) = 1 * dist (k x) (k y) := by
    intro x hx y hy
    rw [hb x hx, hb y hy, one_mul, dist_add_right, dist_eq_norm,
      dist_eq_norm, ← mul_sub, norm_mul]
  exact diagonal_eq hg hk (R := fun _ => ‖c‖) (S := fun _ => 1)
    continuousOn_const continuousOn_const (fun _ _ => hc) (fun _ _ => one_pos)
    he 0 (by norm_num [segmentI])

/-! ## Length under a reciprocal transformation -/

lemma avoid {g : ℝ → ℂ} {o : ℂ} (ho : o ∉ g '' segmentI)
    {x : ℝ} (hx : x ∈ segmentI) : g x - o ≠ 0 :=
  sub_ne_zero.mpr fun he => ho ⟨x,hx,he⟩

lemma inv_dist {g : ℝ → ℂ} {o : ℂ} (ho : o ∉ g '' segmentI)
    {x y : ℝ} (hx : x ∈ segmentI) (hy : y ∈ segmentI) :
    dist (g x - o)⁻¹ (g y - o)⁻¹ =
      dist (g x) (g y) / (‖g x - o‖ * ‖g y - o‖) := by
  rw [dist_eq_norm, inv_sub_inv (avoid ho hx) (avoid ho hy),
    sub_sub_sub_cancel_right, norm_div, norm_mul, norm_sub_rev, dist_eq_norm]

lemma inv_regular {g : ℝ → ℂ} (hg : UnitSpeed g) {o : ℂ} (ho : o ∉ g '' segmentI) :
    Regular (fun t => (g t - o)⁻¹) := by
  obtain ⟨m,hm,hb⟩ := isCompact_Icc.exists_forall_le' (s := segmentI)
    (f := fun x => ‖g x - o‖) (hg.1.continuousOn.sub continuousOn_const).norm
    (a := 0) (fun _ h => norm_pos_iff.mpr (avoid ho h))
  refine ⟨⟨(m*m)⁻¹, by positivity⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  rw [inv_dist ho hx hy]
  change _ ≤ (m*m)⁻¹ * dist x y
  rw [inv_mul_eq_div]
  have hh : dist (g x) (g y) ≤ dist x y := by simpa using hg.1.dist_le_mul x hx y hy
  exact div_le_div₀ dist_nonneg hh (mul_pos hm hm)
    (mul_le_mul (hb x hx) (hb y hy) hm.le (norm_nonneg _))

lemma circular {g k : ℝ → ℂ} (hg : UnitSpeed g) (hk : UnitSpeed k) {o c b : ℂ}
    (ho : o ∉ g '' segmentI) (hc : c ≠ 0)
    (he : ∀ t ∈ segmentI, k t = c * (g t - o)⁻¹ + b) :
    ∀ t ∈ segmentI, ‖g t - o‖ ^ 2 = ‖c‖ := by
  let R (p : ℝ × ℝ) := ‖g p.1 - o‖ * ‖g p.2 - o‖
  have hr : ContinuousOn R (segmentI ×ˢ segmentI) :=
    (((hg.1.continuousOn.comp continuousOn_fst (fun _ h => h.1)).sub continuousOn_const).norm).mul
      (((hg.1.continuousOn.comp continuousOn_snd (fun _ h => h.2)).sub continuousOn_const).norm)
  have hp (x : ℝ) (hx : x ∈ segmentI) := norm_pos_iff.mpr (avoid ho hx)
  have h : ∀ x ∈ segmentI, ∀ y ∈ segmentI,
      R (x,y) * dist (k x) (k y) = ‖c‖ * dist (g x) (g y) := by
    intro x hx y hy
    have hm : dist (k x) (k y) = ‖c‖ * dist (g x - o)⁻¹ (g y - o)⁻¹ := by
      rw [he x hx, he y hy, dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, dist_eq_norm]
    rw [hm, inv_dist ho hx hy, mul_left_comm]
    exact congrArg (‖c‖ * ·) (mul_div_cancel₀ _ (mul_pos (hp x hx) (hp y hy)).ne')
  intro x hx
  rw [sq]
  exact diagonal_eq hk hg hr (S := fun _ => ‖c‖) continuousOn_const
    (fun t ht => mul_pos (hp t ht) (hp t ht)) (fun _ _ => norm_pos_iff.mpr hc) h x hx

/-! ## Compare distinct poles -/

lemma change_pole {h : Welding} {a d : ℂ} {g : ℝ → ℂ} {P : ℂ → ℂ}
    (hp : Weld h a g P) (hd : d ∈ disk) (hne : a ≠ d) :
    ∃ o ∉ g '' segmentI, o = ratio P a d ∧ ∃ R : ℂ → ℂ, DiffContOnCl ℂ R disk ∧ R d ≠ 0 ∧
      EqOn R (traceData h d (fun x => (g x - o)⁻¹)) rim := by
  obtain ⟨ha,hg,hP,-,hpe,hbij⟩ := hp
  let o := ratio P a d
  have ho : o ∉ g '' segmentI := hbij.1 ⟨hd,hne.symm⟩
  obtain ⟨s, -, G, hG, hGn, he⟩ := single_root (clear_hol hP a o)
    (clear_one ha ⟨1, hg.1⟩ hpe ho)
  have hr : clear P a o d = 0 := (clear_iff hne.symm).mpr rfl
  rw [he] at hr
  have hds : d = s := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right (hGn d (disk_sub hd)))
  subst s
  let R (z : ℂ) := (z - a) / G z
  have hR : DiffContOnCl ℂ R disk :=
    ⟨(differentiableOn_id.sub (differentiableOn_const a)).div hG.differentiableOn
      (fun z hz => hGn z (disk_sub hz)),
      (continuousOn_id.sub continuousOn_const).div hG.continuousOn
        (fun z hz => hGn z (cl_disk ▸ hz))⟩
  refine ⟨o,ho,rfl,R,hR,div_ne_zero (sub_ne_zero.mpr hne.symm) (hGn d (disk_sub hd)),?_⟩
  intro z hz
  have hh := he z
  unfold clear at hh
  rw [hpe hz] at hh
  unfold traceData at hh
  change (z - a) / G z = (z - d) * (g (foldValue h z) - o)⁻¹
  rw [← div_eq_mul_inv, div_eq_div_iff (hGn z (rim_sub hz)) (avoid ho (fold_mem h z))]
  linear_combination hh

lemma other_pole {h : Welding} {a d : ℂ} {g k : ℝ → ℂ} {P Q : ℂ → ℂ}
    (hp : Weld h a g P) (hq : Weld h d k Q) (hne : a ≠ d) :
    ∃ c b o : ℂ, c ≠ 0 ∧ ∀ t ∈ segmentI,
      ‖g t - o‖ ^ 2 = ‖c‖ ∧ k t = c / (g t - o) + b := by
  obtain ⟨hd,hk,hQ,hqa,hqe,-⟩ := hq
  obtain ⟨o,ho,-,R,hR,hRn,hRe⟩ := change_pole hp hd hne
  let c := Q d / R d
  have hc : c ≠ 0 := div_ne_zero hqa hRn
  obtain ⟨b,hb⟩ := compare_trace (c := c) hd (inv_regular hp.2.1 ho)
    ⟨1,hk.1⟩ hR hQ hRe hqe (div_mul_cancel₀ _ hRn).symm
  have hh := circular hp.2.1 hk ho hc hb
  exact ⟨c,b,o,hc,fun t ht => ⟨hh t ht, by rw [div_eq_mul_inv]; exact hb t ht⟩⟩

/-! ## Circular arcs admit the second pole -/

lemma conjugate_unit {g : ℝ → ℂ} (hg : UnitSpeed g) :
    UnitSpeed (fun t => conj (g t)) := by
  constructor
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_conj_conj]
    exact hg.1.dist_le_mul x hx y hy
  · intro x hx y hy hxy
    rw [← hg.2 x hx y hy hxy]
    simp only [eVariationOn, isometry_conj.edist_eq]

lemma reflection {h : Welding} {a : ℂ} {g : ℝ → ℂ} {P : ℂ → ℂ}
    (hp : Weld h a g P) (o : ℂ) (r : ℝ) (hr : 0 < r)
    (hc : ∀ t ∈ segmentI, ‖g t - o‖ ^ 2 = r) :
    ∃ d ≠ a, ∃ Q, Weld h d (fun t => conj (g t)) Q := by
  have ho : o ∉ g '' segmentI := by
    rintro ⟨t, ht, he⟩
    have ht' := hc t ht
    rw [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht'
    exact hr.ne ht'
  obtain ⟨d,hd,he⟩ := hp.2.2.2.2.2.2.2 (show o ∈ (g '' segmentI)ᶜ from ho)
  have hda : d ≠ a := hd.2
  have hed : ratio P a d = o := he
  obtain ⟨w,-,hw,R,hR,-,heR⟩ := change_pole hp hd.1 hda.symm
  have hwo := hw.trans hed
  subst w
  let Q (z : ℂ) := (r : ℂ) * R z + (z - d) * conj o
  have hQ : DiffContOnCl ℂ Q disk :=
    ⟨(hR.differentiableOn.const_mul _).add (by fun_prop),
      (continuousOn_const.mul hR.continuousOn).add (by fun_prop)⟩
  have heQ : EqOn Q (traceData h d (fun t => conj (g t))) rim := by
    intro z hz
    have hgz := avoid ho (fold_mem h z)
    have hmul : (r : ℂ) * (g (foldValue h z) - o)⁻¹ = conj (g (foldValue h z)) - conj o := by
      rw [← div_eq_mul_inv, div_eq_iff hgz, ← map_sub, mul_comm, mul_conj,
        normSq_eq_norm_sq, hc _ (fold_mem h z)]
    unfold Q
    rw [heR hz, hed]
    unfold traceData
    linear_combination (z-d) * hmul
  have hu := conjugate_unit hp.2.1
  exact ⟨d,hda,(boundary_solution h d hd.1 _ hu).mp
    ⟨⟨1,hu.1⟩, hQ.continuousOn_ball.congr (cauchy_recovery hQ heQ)⟩⟩

end

end OMA.S_mo_357519

open OMA.S_mo_357519

theorem OMA.solution : type_of% @OMA.S_mo_357519.main := by
  intro h
  refine ⟨boundary_solution h, normalized h, ?_, ?_⟩
  · intro a d g k P Q hp hq
    by_cases heq : a = d
    · subst d
      exact Or.inl ⟨rfl, same_pole hp hq⟩
    · exact Or.inr ⟨heq, other_pole hp hq heq⟩
  · intro a g P hp
    exact reflection hp
