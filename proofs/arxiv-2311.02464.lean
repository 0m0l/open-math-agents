import OMAStatements.S_arxiv_2311_02464
import Mathlib

-- Problem: arxiv-2311.02464
-- Upstream: https://arxiv.org/abs/2311.02464
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory Set


namespace OMA.Aux_arxiv_2311_02464
open Measure OMA.S_arxiv_2311_02464
noncomputable section

abbrev B := ℕ → Bool
abbrev W := B × unitInterval
def coin := (PMF.uniformOfFintype Bool).toMeasure
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
def law := infinitePi (fun _ : ℕ => coin)
instance : IsProbabilityMeasure law := by unfold law; infer_instance
def P : Measure W := law.prod volume
instance : IsProbabilityMeasure P := by unfold P; infer_instance

def bit (i : ℕ) (w : W) := w.1 i
lemma mb (i : ℕ) : Measurable (bit i) := (measurable_pi_apply i).comp measurable_fst
lemma distB (i : ℕ) : P.map (bit i) = coin := by
  change P.map ((fun b : B => b i) ∘ Prod.fst) = coin
  rw [← map_map (measurable_pi_apply i) measurable_fst]
  have h : P.map Prod.fst = law := measurePreserving_fst.map_eq
  rw [h]
  exact infinitePi_map_eval (fun _ : ℕ => coin) i

lemma indB : iIndepFun bit P := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map mb]
  simp_rw [distB]
  exact measurePreserving_fst.map_eq

def step (k : ℕ) (b : Bool) : ℝ := if b then 3 / (4*k) else 1 / (4*k)
def T (k i : ℕ) := step k ∘ bit i
lemma ms (k : ℕ) : Measurable (step k) := measurable_of_countable _
lemma avg (k i : ℕ) : ∫ w, T k i w ∂P = 1 / (2*(k : ℝ)) := by
  unfold T
  rw [Function.comp_def, ← integral_map (mb i).aemeasurable (ms k).aestronglyMeasurable,
    distB, integral_fintype (Integrable.of_finite)]
  simp [coin, real_def, PMF.uniformOfFintype_apply, step]
  ring

def pat (k i : ℕ) : Bool := decide (i < k)
def E (k : ℕ) : Set B := (↑(Finset.range (k+k)) : Set ℕ).pi fun i => {pat k i}
lemma me (k : ℕ) : MeasurableSet (E k) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_singleton _)
lemma pos (k : ℕ) : 0 < law.real (E k) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  unfold law E
  rw [infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp [coin, PMF.uniformOfFintype_apply]

lemma bounds {k : ℕ} (hk : 0 < (k : ℝ)) (i : ℕ) (w : W) :
    1 / (4*(k : ℝ)) ≤ T k i w ∧ T k i w ≤ 2 / (2*(k : ℝ)) := by
  simp only [T, Function.comp_apply, step]
  split <;> constructor <;> field_simp <;> norm_num

lemma monoA {k : ℕ} (hk : 0 < (k : ℝ)) (w : W) :
    StrictMono (fun j => arrival (T k) j w) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [arrival, Finset.sum_range_succ, lt_add_iff_pos_right]
  exact lt_of_lt_of_le (by positivity) (bounds hk j w).1

lemma stop {k : ℕ} (hk : 1 ≤ (k : ℝ)) :
    ∃ M : W → ℕ, Measurable M ∧ ∀ w, 0 < M w ∧
      arrival (T k) (M w) w ≤ 1 ∧ 1 < arrival (T k) (M w + 1) w := by
  have hp : 0 < (k : ℝ) := by linarith
  have ex (w : W) : ∃ j : ℕ, 1 < arrival (T k) (j+1) w := by
    refine ⟨4*k, lt_of_lt_of_le ?_ (Finset.sum_le_sum (s := Finset.range (4*k+1))
      (fun i _ => (bounds hp i w).1))⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
    linarith
  refine ⟨fun w => Nat.find (ex w), measurable_find ex ?_, fun w => ?_⟩
  · intro j
    apply measurableSet_lt measurable_const
    unfold arrival T
    exact Finset.measurable_fun_sum _ (fun i _ => (ms k).comp (mb i))
  · have h := Nat.find_spec (ex w)
    have hn : Nat.find (ex w) ≠ 0 := by
      intro he
      rw [he] at h
      simp [arrival] at h
      have hh := (bounds hp 0 w).2
      have : 2 / (2*(k : ℝ)) ≤ 1 := by field_simp; linarith
      linarith
    refine ⟨Nat.pos_of_ne_zero hn, ?_, h⟩
    have hl := Nat.find_min (ex w) (show Nat.find (ex w) - 1 < Nat.find (ex w) by omega)
    rw [Nat.sub_add_cancel (by omega)] at hl
    exact le_of_not_gt hl

lemma far {k : ℕ} (hk : 0 < (k : ℝ)) (w : W) (hw : w.1 ∈ E k)
    (m : ℕ) (hm : 1 < arrival (T k) (m+1) w) :
    3/4 ≤ arrival (T k) ((m-1)/2+1) w := by
  have ht (i : ℕ) (hi : i < k+k) : w.1 i = pat k i :=
    hw i (Finset.mem_range.mpr hi)
  have h1 : arrival (T k) k w = 3/4 := by
    unfold arrival
    rw [Finset.sum_congr rfl (g := fun _ => 3 / (4*(k : ℝ))) (by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [T, step, bit, ht i (by omega), pat, hi']),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have h2 : arrival (T k) (k+k) w = 1 := by
    unfold arrival at *
    rw [Finset.sum_range_add, h1,
      Finset.sum_congr (s₁ := Finset.range k) rfl (g := fun _ => 1 / (4*(k : ℝ))) (by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [T, step, bit, ht (k+i) (by omega), pat]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  have hl : k+k < m+1 := (monoA hk w).lt_iff_lt.mp (h2.trans_lt hm)
  rw [← h1]
  exact (monoA hk w).monotone (by omega)

open scoped Classical
def Y (k : ℕ) (w : W) : ℝ :=
  if w.1 ∈ E k then 1 + (w.2 : ℝ) else 1 + (w.2 : ℝ) / law.real (E k)

def X (k : ℕ) (z : ℝ × W) := Y k z.2 - 8 * (z.1 - 1/2)

lemma mx (k : ℕ) : Measurable (X k) := by
  have my : Measurable (Y k) := by
    unfold Y
    apply Measurable.ite ((me k).preimage measurable_fst) <;> fun_prop
  unfold X
  fun_prop

lemma ybound (k : ℕ) (w : W) : 0 < Y k w ∧ Y k w ≤ 2 + 1 / law.real (E k) := by
  have hp := pos k
  have h0 := w.2.property.1
  have h1 := w.2.property.2
  unfold Y
  split
  · constructor <;> linarith [one_div_pos.mpr hp]
  · constructor
    · positivity
    · linarith [div_le_div_of_nonneg_right h1 hp.le]

def J (a b : ℝ) : Set unitInterval := Subtype.val ⁻¹' Ioc a b
lemma len {a b : ℝ} (h : a ≤ b) : volume.real (J a b) ≤ b-a := by
  unfold J
  rw [unitInterval.measurePreserving_coe.measureReal_preimage measurableSet_Ioc.nullMeasurableSet,
    measureReal_restrict_apply measurableSet_Ioc]
  exact (measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; finiteness)).trans (by
    rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr h)])

lemma density (k : ℕ) (u v : ℝ) (hu : u ≤ v) :
    P.real {w | X k (1/2,w) ∈ Ioc u v} ≤ 2 * law.real (E k) * (v-u) := by
  let p := law.real (E k)
  have hp : 0 < p := pos k
  let s := E k ×ˢ J (u-1) (v-1)
  let t := (univ : Set B) ×ˢ J ((u-1)*p) ((v-1)*p)
  have sub : {w | X k (1/2,w) ∈ Ioc u v} ⊆ s ∪ t := by
    intro w hw
    simp only [mem_ofPred_eq, X, sub_self, mul_zero, sub_zero, Y, mem_Ioc] at hw
    split at hw
    next h => exact Or.inl ⟨h, by change u-1 < (w.2 : ℝ) ∧ (w.2 : ℝ) ≤ v-1; constructor <;> linarith⟩
    next =>
      right
      refine ⟨mem_univ _, (lt_div_iff₀ hp).mp ?_, (div_le_iff₀ hp).mp ?_⟩ <;>
        unfold p <;> linarith
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le s t).trans
  unfold P s t
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, one_mul]
  have h := mul_le_mul_of_nonneg_left (len (show u-1 ≤ v-1 by linarith)) hp.le
  have g := len (mul_le_mul_of_nonneg_right (show u-1 ≤ v-1 by linarith) hp.le)
  unfold p at *
  linarith

lemma gap {k : ℕ} (hk : 0 < (k : ℝ)) (M : W → ℕ)
    (hm : ∀ w, 1 < arrival (T k) (M w + 1) w) :
    law.real (E k) ≤ |OMA.S_arxiv_2311_02464.cdf P (fun w => X k (1/2,w)) 0 -
      OMA.S_arxiv_2311_02464.cdf P
        (fun w => X k (arrival (T k) ((M w-1)/2+1) w,w)) 0| := by
  have he : {w : W | X k (1/2,w) ≤ 0} = ∅ := by
    ext w
    simp [X, (ybound k w).1.not_ge]
  unfold OMA.S_arxiv_2311_02464.cdf
  rw [he, measureReal_empty, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
  have h : P.real (E k ×ˢ (univ : Set unitInterval)) = law.real (E k) := by
    rw [P, measureReal_prod_prod, probReal_univ, mul_one]
  rw [← h]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  have hh := far hk w hw.1 (M w) (hm w)
  simp only [mem_ofPred_eq, X, Y, if_pos hw.1]
  linarith [w.2.property.2]

lemma small {C t : ℝ} (hc : 0 ≤ C) (ht : 100000 + C < t) :
    8 * (2 / (2*t)) * Real.sqrt ((2*t+1)/4+C) < 1/8 := by
  have hp : 0 < t := by linarith
  have h : Real.sqrt ((2*t+1)/4+C) < t/64 := by
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    nlinarith [mul_pos hp (show 0 < t-100000 by linarith)]
  rw [show (2*t+1)/4+C = (2*t+1+4*C)/4 by ring] at h
  field_simp
  linarith

lemma fail {p a : ℝ} (hp : 0 < p) (hu : p ≤ 1) (ha : 0 ≤ a) (hs : a < 1/8) :
    a^2 / (1/p)^2 + 2 * (2*p) * a < p := by
  rw [show a^2 / (1/p)^2 = (a*p)^2 by field_simp]
  have h : a*p < p/8 := by nlinarith
  have g : a*p < 1/8 := by linarith
  nlinarith [mul_nonneg ha hp.le, mul_nonneg (mul_nonneg ha hp.le) (sub_nonneg.mpr g.le)]

end
end OMA.Aux_arxiv_2311_02464

open OMA.Aux_arxiv_2311_02464

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_02464.main) := by
  rintro ⟨C, hc, H⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (100000 + C)
  have kt : 1 ≤ (k : ℝ) := by linarith
  have kp : 0 < (k : ℝ) := by linarith
  obtain ⟨M, mM, hm⟩ := stop kt
  have hp := pos k
  have hi : iIndepFun (T k) P := indB.comp (fun _ => step k) (fun _ => ms k)
  have hd (i : ℕ) : P.map (T k i) = P.map (T k 0) := by
    unfold T
    rw [← Measure.map_map (ms k) (mb i), ← Measure.map_map (ms k) (mb 0), distB, distB]
  have h := H W P (2*k) 8 (2 * law.real (E k)) (10 + 1 / law.real (E k)) (T k) M (X k)
    (by positivity) (by norm_num) (by positivity) (by positivity)
    (fun i => (ms k).comp (mb i)) hi hd (avg k)
    (fun i w => ⟨lt_of_lt_of_le (by positivity) (bounds kp i w).1, (bounds kp i w).2⟩)
    mM hm (mx k) (by
      intro r hr w
      unfold X
      apply abs_le.mpr
      constructor <;> linarith [hr.1, hr.2, (ybound k w).1, (ybound k w).2])
    (by
      intro r _ t _ w
      simp only [X]
      rw [show Y k w - 8*(r-1/2) - (Y k w - 8*(t-1/2)) = -(8*(r-t)) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)])
    (density k) 0 (1 / law.real (E k)) (by positivity)
  exact (fail hp measureReal_le_one (by positivity) (small hc hk)).not_ge
    ((gap kp M (fun w => (hm w).2.2)).trans h)
