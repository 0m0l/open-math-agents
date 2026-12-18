import OMAStatements.S_mo_456388
import Mathlib

namespace OMA.Aux456388
open Filter
open scoped Topology ComplexConjugate
variable {A : Type*} [NonUnitalCStarAlgebra A]

noncomputable def phase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

lemma phase_norm (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h, phase]
  · simp [phase, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, norm_nonneg, h]

lemma phase_value (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [h, phase]
  · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    rw [phase, div_mul_eq_mul_div, RCLike.conj_mul]
    push_cast
    field_simp <;> rfl

lemma move_norm (a w : A) {t : ℝ} (ht : 0 < t) (ha : ‖a‖ ≤ 1) (hw : ‖w‖ ≤ 2)
    (hc : ‖star a * w‖ ≤ t) : ‖a + (t : ℂ) • w‖ ≤ 1 + 3 * t^2 := by
  let v : A := (t : ℂ) • w
  have hv : ‖v‖ ≤ 2*t := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    linarith [mul_le_mul_of_nonneg_left hw ht.le]
  have hcv : ‖star a * v‖ ≤ t^2 := by
    dsimp [v]
    rw [mul_smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos ht, sq]
    gcongr
  have hvc : ‖star v * a‖ ≤ t^2 := by
    simpa only [star_mul, star_star, norm_star] using
      (show ‖star (star a * v)‖ ≤ t^2 by rwa [norm_star])
  have hsq : ‖a+v‖ * ‖a+v‖ ≤ (‖a‖*‖a‖ + ‖star v*a‖) + (‖star a*v‖ + ‖v‖*‖v‖) := by
    rw [← CStarRing.norm_star_mul_self, star_add, mul_add, add_mul, add_mul]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = _ := by rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self]
  change ‖a+v‖ ≤ _
  nlinarith [mul_self_le_mul_self (norm_nonneg a) ha,
    mul_self_le_mul_self (norm_nonneg v) hv, sq_nonneg (3*t^2), sq_nonneg t,
    norm_nonneg (a+v)]

lemma norming (B : Submodule ℂ A) (f : StrongDual ℂ A) {e : ℝ} (he : 0 < e) :
    ∃ a ∈ B, ‖a‖ ≤ 1 ∧ ∃ t > 0, ∀ w ∈ B, ‖w‖ ≤ 2 → ‖star a * w‖ ≤ t → ‖f w‖ < e := by
  let F := f.comp B.subtypeL
  let N := ‖F‖
  have hN : 0 ≤ N := norm_nonneg F
  let t := e / (12*(N+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hte : t * (12*(N+1)) = e := by dsimp [t]; field_simp
  obtain ⟨v,hv,hfv⟩ := F.exists_lt_apply_of_lt_opNorm (r := N - t*e/4) (by change _ < N; nlinarith [mul_pos ht he])
  let a : B := phase (F v) • v
  have ha : ‖a‖ ≤ 1 := calc
    _ = _ := norm_smul _ _
    _ ≤ 1*1 := mul_le_mul (phase_norm _) hv.le (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
  have hfa : f (a:A) = (‖F v‖:ℂ) := by
    change F (phase (F v) • v) = _
    rw [map_smul, smul_eq_mul, phase_value]
  refine ⟨a,a.property,ha,t,ht,?_⟩
  intro w hB hw hc
  let w' : B := phase (f w) • (⟨w,hB⟩ : B)
  have hw' : ‖(w':A)‖ ≤ 2 := calc
    _ = ‖phase (f w)‖ * ‖w‖ := norm_smul _ _
    _ ≤ 1*2 := mul_le_mul (phase_norm _) hw (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
  have hc' : ‖star (a:A) * (w':A)‖ ≤ t := by
    change ‖star (a:A) * (phase (f w) • w)‖ ≤ t
    rw [mul_smul_comm, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (phase_norm _)).trans hc
  have hfw : f (w':A) = (‖f w‖:ℂ) := by
    change f (phase (f w) • w) = _
    rw [map_smul, smul_eq_mul, phase_value]
  have hbound := F.le_opNorm (a + (t : ℂ) • w')
  have hsize : ‖a + (t:ℂ) • w'‖ ≤ 1+3*t^2 := move_norm (a:A) (w':A) ht ha hw' hc'
  have hvalue : F (a+(t:ℂ) • w') = ((‖F v‖ + t * ‖f w‖ : ℝ) : ℂ) := by
    change f ((a:A) + (t:ℂ) • (w':A)) = _
    rw [map_add, map_smul, hfa, hfw, smul_eq_mul]
    push_cast
    rfl
  rw [hvalue, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbound
  change _ ≤ N * _ at hbound
  have hs := hbound.trans (mul_le_mul_of_nonneg_left hsize hN)
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h ht.le,
    mul_nonneg ht.le (show 0 ≤ t*N by positivity), mul_pos ht he,
    congrArg (fun s : ℝ => t*s) hte]

noncomputable def left (f : StrongDual ℂ A) (u : A) : StrongDual ℂ A :=
  f.comp (ContinuousLinearMap.mul ℂ A u)

lemma left_apply (f : StrongDual ℂ A) (u b : A) : left f u b = f (u*b) := rfl

lemma two_mul_bounds {u b : A} (hu : ‖u‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖u*b‖ ≤ 1 := by
  exact (norm_mul_le _ _).trans ((mul_le_mul hu hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

lemma cross_diff {u a b : A} (hu : star u = u) :
    star a * (u*b - b) = star (u*a-a) * b := by
  rw [star_sub, star_mul, hu, sub_mul, mul_sub, mul_assoc]

lemma left_approx (f : StrongDual ℂ A) {e : ℝ} (he : 0 < e)
    [PartialOrder A] [StarOrderedRing A] :
    ∀ᶠ u in CStarAlgebra.approximateUnit A, ‖left f u - f‖ ≤ e := by
  obtain ⟨a,_,ha,t,ht,hsmall⟩ := norming (⊤ : Submodule ℂ A) f he
  have hu := CStarAlgebra.increasingApproximateUnit A
  have hnear := (Metric.tendsto_nhds.mp (hu.tendsto_mul_right a) t ht)
  filter_upwards [hu.eventually_norm, hu.eventually_star_eq, hnear] with u hun hus hua
  rw [dist_eq_norm] at hua
  by_contra! hn
  obtain ⟨b,hb,hbad⟩ := (left f u - f).exists_lt_apply_of_lt_opNorm hn
  change e < ‖f (u*b) - f b‖ at hbad
  rw [← map_sub] at hbad
  apply (not_lt_of_ge (hsmall (u*b-b) (by trivial) ?_ ?_).le) hbad
  · linarith [norm_sub_le (u*b) b, two_mul_bounds hun hb.le]
  · rw [cross_diff hus]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb.le).trans (by simpa only [norm_star] using hua.le))

noncomputable def rate (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

lemma rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

lemma rate_lim : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def Good (f : StrongDual ℂ A) (n : ℕ) (prev : Fin n → A) (u : A) : Prop :=
  star u = u ∧ ‖u‖ ≤ 1 ∧ ‖left f u - f‖ ≤ rate n ∧
    ∀ k, ‖u * prev k - prev k‖ ≤ rate n

lemma exists_good (f : StrongDual ℂ A) (n : ℕ) (prev : Fin n → A) :
    ∃ u, Good f n prev u := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hu := CStarAlgebra.increasingApproximateUnit A
  have hall : ∀ᶠ u in CStarAlgebra.approximateUnit A, ∀ k, ‖u * prev k - prev k‖ ≤ rate n := by
    apply Filter.eventually_all.mpr
    intro k
    filter_upwards [Metric.tendsto_nhds.mp (hu.tendsto_mul_right (prev k)) _ (rate_pos n)] with u h
    simpa only [dist_eq_norm] using h.le
  exact (show ∀ᶠ u in CStarAlgebra.approximateUnit A, Good f n prev u from by
    filter_upwards [hu.eventually_star_eq, hu.eventually_norm, left_approx f (rate_pos n), hall]
      with u hs hn ha hm
    exact ⟨hs,hn,ha,hm⟩).exists

noncomputable def units (y : ℕ → StrongDual ℂ A) (n : ℕ) : A :=
  Classical.choose (exists_good (y n) n (fun k => units y k.val))
termination_by n
decreasing_by exact k.isLt

lemma units_good (y : ℕ → StrongDual ℂ A) (n : ℕ) :
    Good (y n) n (fun k : Fin n => units y k.val) (units y n) := by
  conv_rhs => rw [units]
  exact Classical.choose_spec (exists_good (y n) n _)

lemma units_fix (y : ℕ → StrongDual ℂ A) (k : ℕ) :
    Tendsto (fun n => units y n * units y k) atTop (𝓝 (units y k)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [eventually_gt_atTop k, rate_lim.eventually (gt_mem_nhds he)] with n hkn hn
  rw [dist_eq_norm]
  exact ((units_good y n).2.2.2 ⟨k,hkn⟩).trans_lt hn

def fixedSpace (u : ℕ → A) : Submodule ℂ A where
  carrier := {a | Tendsto (fun n => u n * a) atTop (𝓝 a)}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; simpa only [Set.mem_setOf_eq, mul_add] using ha.add hb
  smul_mem' := by intro z a ha; simpa only [Set.mem_setOf_eq, mul_smul_comm] using (tendsto_const_nhds (x := z)).smul ha

lemma units_limit (y : ℕ → StrongDual ℂ A) (f : StrongDual ℂ A) :
    ∃ g, Tendsto (fun n => left f (units y n)) atTop (𝓝 g) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro e he
  let u := units y
  let B := fixedSpace u
  obtain ⟨a,ha,_,t,ht,hsmall⟩ := norming B f (half_pos he)
  have hfix : Tendsto (fun n => u n*a) atTop (𝓝 a) := ha
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hfix.cauchySeq t ht
  refine ⟨K,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  by_contra! hh
  obtain ⟨b,hb,hbad⟩ := (left f (u m) - left f (u n)).exists_lt_apply_of_lt_opNorm hh
  change e/2 < ‖f (u m*b) - f (u n*b)‖ at hbad
  rw [← map_sub] at hbad
  have hmem (k : ℕ) : u k*b ∈ B := by
    change Tendsto (fun n => u n*(u k*b)) atTop (𝓝 (u k*b))
    simpa only [mul_assoc] using (units_fix y k).mul_const b
  apply (not_lt_of_ge (hsmall _ (B.sub_mem (hmem m) (hmem n)) ?_ ?_).le) hbad
  · linarith [norm_sub_le (u m*b) (u n*b), two_mul_bounds (units_good y m).2.1 hb.le,
      two_mul_bounds (units_good y n).2.1 hb.le]
  · have hid : star a*(u m*b-u n*b) = star (u m*a-u n*a)*b := by
      rw [star_sub, star_mul, star_mul, (units_good y m).1, (units_good y n).1, sub_mul, mul_sub,
        mul_assoc, mul_assoc]
    rw [hid]
    have hd := hK m hm n hn
    rw [dist_eq_norm] at hd
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb.le).trans
      (by simpa only [norm_star] using hd.le))

lemma pair_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : ℕ → StrongDual ℂ E} {v : ℕ → E} {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M)
    (hv : Tendsto (fun n => ‖v n‖) atTop (𝓝 0)) : Tendsto (fun n => x n (v n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n => (x n).le_opNorm (v n) |>.trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)))
  simpa only [mul_zero] using hv.const_mul M

end OMA.Aux456388

open Filter OMA.Aux456388 OMA.S_mo_456388
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_456388.main := by
  intro A _ hDP y x hy hmul hx
  obtain ⟨M,hM⟩ := banach_steinhaus (g := x) (fun f => by
    obtain ⟨C,hC⟩ := (hx f).norm.bddAbove_range
    exact ⟨C,fun n => hC (Set.mem_range_self n)⟩)
  let u := units y
  choose b c hc using fun n => hmul n (u n)
  have hweak : WeaklyNull c := by
    intro f
    obtain ⟨g,hg⟩ := units_limit y f
    have hd : Tendsto (fun n => ‖left f (u n) - g‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hg.sub (tendsto_const_nhds (x := g))).norm
    have hh := (pair_small hM hd).add (hx g)
    apply (show Tendsto _ _ (𝓝 (0:ℂ)) from by simpa only [zero_add] using hh).congr
    intro n
    rw [map_sub, sub_add_cancel]
    exact (hc n f).2
  let J := NormedSpace.inclusionInDoubleDual ℂ A
  have hj : WeaklyNull (fun n => J (c n)) := fun phi => hweak (phi.comp J)
  have H := hDP y (fun n => J (c n)) hy hj
  have hn : Tendsto (fun n => ‖left (y n) (u n) - y n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => (units_good y n).2.2.1) rate_lim
  have hdiff := pair_small hM hn
  have hmain := H.sub hdiff
  apply (show Tendsto _ _ (𝓝 (0:ℂ)) from by simpa only [sub_self] using hmain).congr
  intro n
  change y n (c n) - x n (left (y n) (u n) - y n) = _
  rw [map_sub, ← (hc n (y n)).2]
  change x n (left (y n) (u n)) - (x n (left (y n) (u n)) - x n (y n)) = _
  abel

