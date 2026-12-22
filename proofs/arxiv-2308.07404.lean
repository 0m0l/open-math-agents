import OMAStatements.S_arxiv_2308_07404

theorem OMA.S_arxiv_2308_07404.childSides_apply {m : ℕ} (x : Sides m) (p : Cuts m) (b : Child m) (i : Fin m) :
    childSides x p b i = x i * childFactors p b i := rfl

theorem OMA.S_arxiv_2308_07404.childFactors_false {m : ℕ} (p : Cuts m) (b : Child m) (i : Fin m)
    (h : b i = false) : childFactors p b i = 1 - p (cutIndex b i) := by simp [childFactors, h]

namespace OMA.S_arxiv_2308_07404
theorem childFactors_mem_Ioo {m : ℕ} (p : Cuts m) (b : Child m) (hp : ∀ q, p q ∈ Set.Ioo 0 1) (i : Fin m) : childFactors p b i ∈ Set.Ioo 0 1 := by
  cases h : b i with
  | false =>
    rw [childFactors_false p b i h]
    exact ⟨sub_pos.mpr (hp _).2, sub_lt_self _ (hp _).1⟩
  | true => simpa [childFactors, h] using hp (cutIndex b i)
end OMA.S_arxiv_2308_07404

open MeasureTheory

theorem OMA.S_arxiv_2308_07404.uniformCut_prob : IsProbabilityMeasure uniformCut := by
  constructor
  simp [uniformCut, Real.volume_Ioo]

theorem OMA.S_arxiv_2308_07404.cutLaw_prob (m : ℕ) : IsProbabilityMeasure (cutLaw m) := by
  letI := uniformCut_prob
  unfold cutLaw
  infer_instance

theorem OMA.S_arxiv_2308_07404.child_card (m : ℕ) : Fintype.card (Child m) = 2^m := by simp

namespace OMA.S_arxiv_2308_07404
theorem childSides_pos_of_pos {m : ℕ} (x : Sides m) (p : Cuts m) (b : Child m)
    (hx : ∀ i, 0 < x i) (hp : ∀ q, p q ∈ Set.Ioo 0 1) (i : Fin m) :
    0 < childSides x p b i := by
  rw [childSides_apply]
  exact mul_pos (hx i) (childFactors_mem_Ioo p b hp i).1
end OMA.S_arxiv_2308_07404

namespace OMA.S_arxiv_2308_07404
end OMA.S_arxiv_2308_07404

namespace OMA.S_arxiv_2308_07404
section
open MeasureTheory
end
end OMA.S_arxiv_2308_07404

namespace OMA.S_arxiv_2308_07404
section
open MeasureTheory
end
end OMA.S_arxiv_2308_07404

namespace OMA.S_arxiv_2308_07404
section
open MeasureTheory
end
end OMA.S_arxiv_2308_07404

theorem OMA.S_arxiv_2308_07404.frameVolume_scale {m d : ℕ} (a : ℝ) (x : Sides m) :
    frameVolume d (fun i => a * x i) = a ^ d * frameVolume d x := by
  unfold frameVolume
  rw [mul_left_comm (a^d)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

theorem OMA.S_arxiv_2308_07404.childSides_scale {m : ℕ} (a : ℝ) (x : Sides m) (p : Cuts m) (b : Child m) :
    childSides (fun i => a * x i) p b = fun i => a * childSides x p b i := by
  funext i
  simp only [childSides_apply, mul_assoc]

namespace OMA.S_arxiv_2308_07404
section
open MeasureTheory
theorem frameVolume_pos_of_pos {m d : ℕ} (hd : d ≤ m) (x : Sides m)
    (hx : ∀ i, 0 < x i) : 0 < frameVolume d x := by
  unfold frameVolume
  have hpow : (0 : ℝ) < 2 ^ (m - d) := by positivity
  have hsum : 0 < ∑ t ∈ Finset.univ.powersetCard d, ∏ i ∈ t, x i := by
    apply Finset.sum_pos'
    · intro t ht
      exact (Finset.prod_pos (fun i (_ : i ∈ t) => hx i)).le
    · obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (n := d) (by simpa using hd)
      exact ⟨t, Finset.mem_powersetCard.mpr ⟨ht,hcard⟩, Finset.prod_pos (fun i _ => hx i)⟩
  exact mul_pos hpow hsum
end
end OMA.S_arxiv_2308_07404

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
lemma childSum_bound {m : ℕ} (f : Child m → ℝ) (C : ℝ) (h : ∀ b, |f b| ≤ C) : |∑ b, f b| ≤ 2^m*C := by
  calc _ ≤ ∑ b, |f b| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ : Child m, C := Finset.sum_le_sum fun i _ => h i
       _ = _ := by simp [child_card]
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
lemma cut_integral_bound {m : ℕ} (f : Cuts m → ℝ) (C : ℝ) (h : ∀ᵐ p ∂cutLaw m, |f p| ≤ C) : |∫ p, f p ∂cutLaw m| ≤ C := by
  letI := cutLaw_prob m
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (by simpa [Real.norm_eq_abs] using h : ∀ᵐ p ∂cutLaw m, ‖f p‖ ≤ C)
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
lemma mean_uniform_bound {m : ℕ} {g : Sides m → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) (n : ℕ) (x : Sides m) : |mean g n x| ≤ C := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih =>
    rw [mean]
    apply cut_integral_bound
    apply Filter.Eventually.of_forall
    intro p
    rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ)^m), div_le_iff₀ (by positivity)]
    simpa [mul_comm] using childSum_bound (fun b => mean g n (childSides x p b)) C (fun b => ih _)
end

open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology

theorem oma_phase_shift {m d : ℕ} (hd : 0 < d) (hm : d < m) (x : Sides m) (hx : ∀ i, 0 < x i) (u : ℝ) :
    Real.logb 10 (frameVolume d (fun i => (10 : ℝ) ^ (u / d) * x i)) = u + Real.logb 10 (frameVolume d x) := by
  have h : 0 < (10 : ℝ) ^ (u / d) := Real.rpow_pos_of_pos (by norm_num) _
  rw [frameVolume_scale, Real.logb_mul (pow_ne_zero _ h.ne') (frameVolume_pos_of_pos hm.le x hx).ne', Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)]
  field_simp [show (d:ℝ) ≠ 0 by positivity]

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
lemma cutLaw_ae_interior (m : ℕ) : ∀ᵐ p ∂cutLaw m, ∀ i, p i ∈ Set.Ioo (0:ℝ) 1 := by
  letI := uniformCut_prob
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin m × Child m => uniformCut) i).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
end

open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology

theorem oma_phase_integral_base {a : ℝ} (ha : 0 ≤ a) (hb : a < 1) :
    (∫ u in (0:ℝ)..1, (if Int.fract u ≤ a then 1-a else -a)) = 0 := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hg : Integrable ((Set.Iic a).indicator (fun _ : ℝ => (1:ℝ))) μ := (integrable_const _).indicator measurableSet_Iic
  calc
    _ = ∫ u, ((Set.Iic a).indicator (fun _ : ℝ => (1:ℝ)) u - a) ∂μ := by
      apply integral_congr_ae
      have H : ∀ᵐ u ∂volume.restrict (Set.Ioc (0:ℝ) 1), u ∈ Set.Ioo (0:ℝ) 1 := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [H] with u hu
      rw [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
      by_cases h : u ≤ a <;> simp [Set.indicator, h]
    _ = _ := by
      rw [integral_sub hg (integrable_const a), integral_indicator measurableSet_Iic]
      dsimp [μ]; rw [Measure.restrict_restrict measurableSet_Iic]
      have he : Set.Iic a ∩ Set.Ioc (0:ℝ) 1 = Set.Ioc 0 a := by ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]; constructor <;> intro h <;> constructor <;> grind
      rw [he]; simp [Real.volume_real_Ioc, ha]

theorem oma_phase_integral {a : ℝ} (ha : 0 ≤ a) (hb : a < 1) (t : ℝ) :
    (∫ u in (0:ℝ)..1, (if Int.fract (u+t) ≤ a then 1-a else -a)) = 0 := by
  let f := fun u : ℝ => if Int.fract u ≤ a then 1-a else -a
  have hf : Function.Periodic f 1 := by intro u; simp only [f, Int.fract_add_one]
  change (∫ u in (0:ℝ)..1, f (u+t)) = 0
  rw [intervalIntegral.integral_comp_add_right]; simp only [zero_add, add_comm (1:ℝ) t]
  rw [hf.intervalIntegral_add_eq t 0]; simpa [f] using oma_phase_integral_base ha hb

open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology

theorem oma_phase_centered {m d : ℕ} (hd : 0 < d) (hm : d < m) (x : Sides m) (hx : ∀ i, 0 < x i) {s : ℝ} (hs : 1 ≤ s) (ht : s < 10) :
    (∫ u, observation d s (fun i => (10:ℝ) ^ (u / d) * x i) ∂uniformCut) = 0 := by
  rw [uniformCut, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp only [observation, oma_phase_shift hd hm x hx]
  apply oma_phase_integral (Real.logb_nonneg (by norm_num) hs)
  have h := Real.strictMonoOn_logb (by norm_num : (1:ℝ) < 10) (show s ∈ Set.Ioi 0 by exact lt_of_lt_of_le zero_lt_one hs) (show (10:ℝ) ∈ Set.Ioi 0 by norm_num) ht
  simpa using h

theorem oma_child_meas {m : ℕ} (b : Child m) : Measurable (fun z : Sides m × Cuts m => childSides z.1 z.2 b) := by
  apply measurable_pi_lambda; intro i
  simp only [childSides, childFactors]; split <;> fun_prop

open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology

open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology

theorem oma_mean_meas {m : ℕ} {g : Sides m → ℝ} (hg : Measurable g) (n : ℕ) : Measurable (mean g n) := by
  letI := cutLaw_prob m
  induction n with
  | zero => exact hg
  | succ n ih =>
    have h : Measurable (fun z : Sides m × Cuts m => (∑ b : Child m, mean g n (childSides z.1 z.2 b)) / (2:ℝ)^m) := by
      apply Measurable.div_const
      apply Finset.measurable_sum
      intro b _
      exact ih.comp (oma_child_meas b)
    exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem oma_obs_meas {m : ℕ} (d : ℕ) (s : ℝ) : Measurable (observation (m:=m) d s) := by
  unfold observation; apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_le _ measurable_const
  apply measurable_fract.comp
  unfold Real.logb frameVolume; fun_prop

open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology

theorem oma_centered_step {m : ℕ} {f : Sides m → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {a : ℝ → ℝ} (ha : Measurable a) (hc : ∀ x : Sides m, (∀ i, 0 < x i) → (∫ u, f (fun i => a u * x i) ∂uniformCut) = 0) (x : Sides m) (hx : ∀ i, 0 < x i) :
    (∫ u, mean f 1 (fun i => a u * x i) ∂uniformCut) = 0 := by
  letI := uniformCut_prob
  letI := cutLaw_prob m
  let F := fun (b : Child m) (z : ℝ × Cuts m) => f (fun i => a z.1 * childSides x z.2 b i)
  have hF (b : Child m) : Measurable (F b) := by
    apply hf.comp
    apply measurable_pi_lambda; intro i
    apply (ha.comp measurable_fst).mul
    unfold childSides childFactors; split <;> fun_prop
  have hI (b : Child m) : Integrable (F b) (uniformCut.prod (cutLaw m)) :=
    Integrable.of_bound (hF b).aestronglyMeasurable C (ae_of_all _ fun z => hC _)
  let G := fun z : ℝ × Cuts m => (∑ b, F b z) / (2:ℝ)^m
  have hG : Integrable G (uniformCut.prod (cutLaw m)) := (integrable_finset_sum _ fun b _ => hI b).div_const _
  simp only [mean, childSides_scale]
  change (∫ u, ∫ p, G (u,p) ∂cutLaw m ∂uniformCut) = 0
  rw [integral_integral_swap hG]
  apply integral_eq_zero_of_ae
  filter_upwards [cutLaw_ae_interior m] with p hp
  dsimp [G]; rw [integral_div, integral_finset_sum]
  · simp only [F, hc _ (fun i => childSides_pos_of_pos x p _ hx hp i), Finset.sum_const_zero, zero_div]
  · intro b _
    apply Integrable.of_bound ((hF b).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
    exact ae_of_all _ fun _ => hC _

open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology

theorem oma_recursive_centered {m d : ℕ} (hd : 0 < d) (hm : d < m) {s : ℝ} (hs : 1 ≤ s) (ht : s < 10) (n : ℕ) (x : Sides m) (hx : ∀ i, 0 < x i) :
    (∫ u, mean (observation d s) n (fun i => (10:ℝ) ^ (u / d) * x i) ∂uniformCut) = 0 := by
  induction n generalizing x with
  | zero => exact oma_phase_centered hd hm x hx hs ht
  | succ n ih =>
    have hh : ∀ y : Sides m, |observation d s y| ≤ 1 := by
      intro y
      have h := Real.strictMonoOn_logb (by norm_num : (1:ℝ) < 10) (show s ∈ Set.Ioi 0 by exact lt_of_lt_of_le zero_lt_one hs) (show (10:ℝ) ∈ Set.Ioi 0 by norm_num) ht
      have h1 : Real.logb 10 s < 1 := by simpa using h
      have h0 := Real.logb_nonneg (by norm_num : (1:ℝ) < 10) hs
      unfold observation; split <;> rw [abs_le] <;> constructor <;> linarith
    exact oma_centered_step (oma_mean_meas (oma_obs_meas d s) n) (mean_uniform_bound hh n) (by fun_prop) ih x hx

open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology

theorem oma_true_child_dilate {m : ℕ} (x : Sides m) (p : Cuts m) (a : ℝ) : childSides x (fun q => a * p q) (fun _ => true) = (fun i => a * childSides x p (fun _ => true) i) := by
  funext i; simp [childSides, childFactors]; ring

theorem oma_true_child_scramble {m d : ℕ} (hd : 0 < d) (hm : d < m) (x : Sides m) (hx : ∀ i, 0 < x i) {s : ℝ} (hs : 1 ≤ s) (ht : s < 10) (n : ℕ) :
    ∀ᵐ p ∂cutLaw m, (∫ u, mean (observation d s) n (childSides x (fun q => ((10:ℝ) ^ (u / d) / 10) * p q) (fun _ => true)) ∂uniformCut) = 0 := by
  filter_upwards [cutLaw_ae_interior m] with p hp
  simp only [oma_true_child_dilate]
  convert oma_recursive_centered hd hm hs ht n (fun i => (1/10:ℝ) * childSides x p (fun _ => true) i) (fun i => mul_pos (by norm_num) (childSides_pos_of_pos x p _ hx hp i)) using 1
  congr 1; ext u; congr 1; funext i; ring

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
lemma obs_abs_bound {m : ℕ} (d : ℕ) {s : ℝ} (hs : 1 ≤ s) (ht : s < 10) (x : Sides m) : |observation d s x| ≤ 1 := by
  have ha : 0 ≤ Real.logb 10 s := Real.logb_nonneg (by norm_num) hs
  have hb : Real.logb 10 s < 1 := by
    rw [Real.logb, div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by linarith) ht
  unfold observation
  split <;> rw [abs_le] <;> constructor <;> linarith
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
lemma obs_sq_le_one {m : ℕ} (d : ℕ) {s : ℝ} (hs : 1 ≤ s) (ht : s < 10) (x : Sides m) : (observation d s x)^2 ≤ 1 := by
  have h := obs_abs_bound d hs ht x
  set_option maxHeartbeats 200000 in
  all_goals (first
    | (rfl; done)
    | (assumption; done)
    | (omega; done)
    | (linarith; done)
    | (nlinarith; done)
    | (ring; done)
    | (norm_num; done)
    | (positivity; done)
    | (simp; done)
    | (simp_all; done)
    | (grind; done))
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
open scoped BigOperators
lemma oma_diag_bound {m : ℕ} (f : Child m → ℝ) (g : Child m → ℝ) (b : Child m) (A B : ℝ)
    (hf : |f b| ≤ A) (hg : ∀ c, |g c| ≤ B) (hB : 0 ≤ B) :
    |∑ c, (if b = c then f b else g c)| ≤ A + (2:ℝ)^m * B := by
  classical
  calc
    _ ≤ ∑ c : Child m, |if b = c then f b else g c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Child m, ((if b = c then A else 0) + B) := by
      apply Finset.sum_le_sum; intro c _; split <;> simp_all <;> linarith
    _ = _ := by simp [Finset.sum_add_distrib, child_card, nsmul_eq_mul]
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
open scoped BigOperators
lemma oma_sq_step {m : ℕ} (g : Sides m → ℝ) (n : ℕ) (A B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ x : Sides m, (∀ i, 0 < x i) → |squareMean g n x| ≤ A)
    (hb : ∀ x : Sides m, (∀ i, 0 < x i) → |mean g n x| ≤ B)
    (x : Sides m) (hx : ∀ i, 0 < x i) :
    |squareMean g (n+1) x| ≤ A/(2:ℝ)^m + B^2 := by
  rw [squareMean]; apply cut_integral_bound
  filter_upwards [cutLaw_ae_interior m] with p hp
  have hb' (b : Child m) := hb _ (childSides_pos_of_pos x p b hx hp)
  rw [abs_div, abs_of_pos (by positivity : 0 < ((2:ℝ)^m)^2)]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ (2:ℝ)^m * (A + 2^m * B^2) := by
      apply childSum_bound; intro b
      apply oma_diag_bound (fun b => squareMean g n (childSides x p b)) _ b A (B^2) (ha _ (childSides_pos_of_pos x p b hx hp)) _ (sq_nonneg _)
      intro c; rw [abs_mul, pow_two]; exact mul_le_mul (hb' b) (hb' c) (abs_nonneg _) hB
    _ = _ := by field_simp <;> ring
end

open MeasureTheory Filter Topology OMA.S_arxiv_2308_07404

open scoped BigOperators

def omaCube (m : ℕ) : Set (Cuts m) := Set.univ.pi (fun _ => Set.Ioo 0 1)

lemma oma_cut_cube (m : ℕ) : cutLaw m = (volume : Measure (Cuts m)).restrict (omaCube m) := by
  symm
  exact Measure.restrict_pi_pi (fun _ => volume) (fun _ => Set.Ioo (0:ℝ) 1)

lemma oma_dilate_dom (m : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (cutLaw m).map (fun p : Cuts m => a • p) ≤ ENNReal.ofReal |(a ^ Module.finrank ℝ (Cuts m))⁻¹| • cutLaw m := by
  rw [oma_cut_cube]
  apply Measure.le_iff.mpr
  intro s hs
  have hF : Measurable (fun p : Cuts m => a • p) := by fun_prop
  rw [Measure.map_apply hF hs, Measure.restrict_apply (hF hs), Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  rw [← Measure.addHaar_preimage_smul volume ha.ne']
  apply measure_mono
  intro p hp
  refine ⟨hp.1, ?_⟩
  intro i hi
  have h := hp.2 i hi
  change 0 < a * p i ∧ a * p i < 1
  exact ⟨mul_pos ha h.1, lt_of_le_of_lt (mul_le_of_le_one_left h.1.le ha') h.2⟩

open MeasureTheory Filter Topology OMA.S_arxiv_2308_07404

noncomputable def omaJac (m : ℕ) : ℝ := 10 ^ Module.finrank ℝ (Cuts m)

lemma omaJac_ge (m : ℕ) : 1 ≤ omaJac m := one_le_pow₀ (by norm_num)

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
open scoped BigOperators
lemma oma_mean_one_saving {m : ℕ} (g : Sides m → ℝ) (hg : Measurable g) (n : ℕ) (x : Sides m) (hx : ∀ i, 0 < x i) (C D : ℝ)
    (hc : ∀ y, (∀ i, 0 < y i) → |mean g n y| ≤ C)
    (hd : |∫ p, mean g n (childSides x p (fun _ => true)) ∂cutLaw m| ≤ C-D) :
    |mean g (n+1) x| ≤ C - D/(2:ℝ)^m := by
  classical
  letI := cutLaw_prob m
  let F := fun (b : Child m) (p : Cuts m) => mean g n (childSides x p b)
  have hb (b : Child m) : ∀ᵐ p ∂cutLaw m, |F b p| ≤ C := by
    filter_upwards [cutLaw_ae_interior m] with p hp
    exact hc _ (childSides_pos_of_pos x p b hx hp)
  have hI (b : Child m) : Integrable (F b) (cutLaw m) := Integrable.of_bound (((oma_mean_meas hg n).comp ((oma_child_meas b).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) C (hb b)
  change |∫ p, (∑ b, F b p)/(2:ℝ)^m ∂cutLaw m| ≤ _
  rw [integral_div, integral_finset_sum _ (fun b _ => hI b), abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^m), div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ b, |∫ p, F b p ∂cutLaw m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Child m, (C - if b = (fun _ => true) then D else 0) := by
      apply Finset.sum_le_sum; intro b _; split
      · rename_i h; subst b; exact hd
      · simpa using cut_integral_bound (F b) C (hb b)
    _ = _ := by simp [Finset.sum_sub_distrib, child_card, nsmul_eq_mul]; field_simp <;> ring
end

lemma oma_dilate_uniform (m : ℕ) {a : ℝ} (ha : 1 / 10 ≤ a) (ha' : a ≤ 1) :
    (cutLaw m).map (fun p : Cuts m => a • p) ≤ ENNReal.ofReal (omaJac m) • cutLaw m := by
  have hpos : 0 < a := by linarith
  refine (oma_dilate_dom m hpos ha').trans ?_
  apply Measure.le_iff.mpr
  intro t ht
  simp only [Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_pos (inv_pos.mpr (pow_pos hpos _)), ← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) ((inv_le_comm₀ hpos (by norm_num : 0 < (10:ℝ))).mpr (by linarith)) _

lemma oma_scale_range {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    1 / 10 ≤ (10:ℝ) ^ (u / d) / 10 ∧ (10:ℝ) ^ (u / d) / 10 ≤ 1 := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ u / d := div_nonneg hu.1.le (by linarith)
  have h1 : u / d ≤ 1 := (div_le_one (by linarith)).mpr (hu.2.le.trans h)
  constructor
  · have := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 10) h0; linarith
  · have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10) h1; rw [Real.rpow_one] at this; linarith

open MeasureTheory Filter Topology OMA.S_arxiv_2308_07404

lemma oma_compare_dil {m : ℕ} {f : Cuts m → ℝ} (hf : Measurable f) {B C : ℝ} (hB : ∀ p, |f p| ≤ B)
    (hC : ∀ᵐ p ∂cutLaw m, f p ≤ C) {a : ℝ} (ha : 1 / 10 ≤ a) (ha' : a ≤ 1) :
    C - (∫ p, f (a • p) ∂cutLaw m) ≤ omaJac m * (C - ∫ p, f p ∂cutLaw m) := by
  letI := cutLaw_prob m
  let k := ENNReal.ofReal (omaJac m)
  let T := fun p : Cuts m => a • p
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hi (μ : Measure (Cuts m)) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)
  have hk : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hh : Integrable (fun p => C - f p) (k • cutLaw m) :=
    ((integrable_const C).sub (hi (cutLaw m))).smul_measure hk
  have hn : 0 ≤ᵐ[k • cutLaw m] (fun p => C - f p) := by
    rw [EventuallyLE, ae_iff] at *
    rw [Measure.smul_apply, smul_eq_mul]
    have h : (cutLaw m) {p | ¬ 0 ≤ C - f p} = 0 := by
      apply measure_mono_null _ hC
      intro p hp hp'; exact hp (sub_nonneg.mpr hp')
    exact (mul_eq_zero_of_right k h)
  have H := integral_mono_measure (oma_dilate_uniform m ha ha') hn hh
  have hG : Measurable (fun p => C - f p) := measurable_const.sub hf
  rw [integral_map hT.aemeasurable hG.aestronglyMeasurable, integral_smul_measure] at H
  have hiT : Integrable (fun p => f (T p)) (cutLaw m) := Integrable.of_bound (hf.comp hT).aestronglyMeasurable B (.of_forall (fun p => hB _))
  change (∫ p, C - f (T p) ∂cutLaw m) ≤ _ at H
  rw [integral_sub (integrable_const C) hiT, integral_sub (integrable_const C) (hi _)] at H
  simpa [k, ENNReal.toReal_ofReal (show 0 ≤ omaJac m by linarith [omaJac_ge m]), smul_eq_mul] using H

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
open scoped BigOperators
open OMA.S_arxiv_2308_07404
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
open scoped BigOperators
open OMA.S_arxiv_2308_07404
end

section
open MeasureTheory
open OMA.S_arxiv_2308_07404 MeasureTheory Filter Topology
open scoped BigOperators
open OMA.S_arxiv_2308_07404
lemma oma_integrate_defect {m d : ℕ} (hd : 0 < d) {f : Cuts m → ℝ} (hf : Measurable f) {B C : ℝ} (hB : ∀ p, |f p| ≤ B)
    (hcmp : ∀ a : ℝ, 1/10 ≤ a → a ≤ 1 → C - (∫ p, f (a • p) ∂cutLaw m) ≤ omaJac m * (C - ∫ p, f p ∂cutLaw m))
    (hzero : (∫ u, ∫ p, f (((10:ℝ)^(u/d)/10) • p) ∂cutLaw m ∂uniformCut) = 0) :
    (∫ p, f p ∂cutLaw m) ≤ C - C/omaJac m := by
  letI := uniformCut_prob
  letI := cutLaw_prob m
  let F := fun z : ℝ × Cuts m => f (((10:ℝ)^(z.1/d)/10) • z.2)
  have hmF : Measurable F := by apply hf.comp; fun_prop
  have hi : Integrable F (uniformCut.prod (cutLaw m)) := Integrable.of_bound hmF.aestronglyMeasurable B (.of_forall (fun z => hB _))
  have hu : ∀ᵐ u ∂uniformCut, u ∈ Set.Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have h := integral_mono_ae ((integrable_const C).sub hi.integral_prod_left) (integrable_const (omaJac m * (C - ∫ p, f p ∂cutLaw m))) (by
    filter_upwards [hu] with u hu
    exact hcmp _ (oma_scale_range hd hu).1 (oma_scale_range hd hu).2)
  simp only [Pi.sub_apply, integral_sub (integrable_const C) hi.integral_prod_left, F, hzero, sub_zero, integral_const, probReal_univ, one_smul] at h
  have hpos := lt_of_lt_of_le zero_lt_one (omaJac_ge m)
  have : C/omaJac m ≤ C - ∫ p, f p ∂cutLaw m := (div_le_iff₀ hpos).mpr (by linarith only [h, mul_comm (omaJac m) (C - ∫ p, f p ∂cutLaw m)])
  linarith
end

open MeasureTheory Filter Topology OMA.S_arxiv_2308_07404

lemma oma_upper_gain {m d : ℕ} (hd : 0 < d) {f : Cuts m → ℝ} (hf : Measurable f) {B C : ℝ} (hB : ∀ p, |f p| ≤ B)
    (hC : ∀ᵐ p ∂cutLaw m, f p ≤ C) (hz : (∫ u, ∫ p, f (((10:ℝ)^(u/d)/10) • p) ∂cutLaw m ∂uniformCut) = 0) :
    (∫ p, f p ∂cutLaw m) ≤ C - C / omaJac m := by
  have h := oma_integrate_defect hd hf hB (fun a ha ha' => oma_compare_dil hf hB hC ha ha') hz
  have hJ : 0 < omaJac m := by linarith [omaJac_ge m]
  first | exact h | linarith [(div_le_iff₀ hJ).2 (show C ≤ (C - ∫ p, f p ∂cutLaw m) * omaJac m by linarith)]

lemma oma_gain_absolute {m d : ℕ} (hd : 0 < d) {f : Cuts m → ℝ} (hf : Measurable f) {B C : ℝ} (hB : ∀ p, |f p| ≤ B)
    (hC : ∀ᵐ p ∂cutLaw m, |f p| ≤ C) (hz : (∫ u, ∫ p, f (((10:ℝ)^(u/d)/10) • p) ∂cutLaw m ∂uniformCut) = 0) :
    |∫ p, f p ∂cutLaw m| ≤ C - C / omaJac m := by
  have h1 := oma_upper_gain hd hf hB (hC.mono (fun p hp => (le_abs_self _).trans hp)) hz
  have h2 := oma_upper_gain hd (f:=fun p => -f p) hf.neg (B:=B) (by simpa using hB) (C:=C) (hC.mono (fun p hp => (neg_le_abs _).trans hp)) (by simpa [integral_neg] using congrArg Neg.neg hz)
  rw [abs_le]
  simp only [integral_neg] at h2
  exact ⟨by linarith, h1⟩

open MeasureTheory Filter Topology OMA.S_arxiv_2308_07404

lemma oma_true_gain_final {m d : ℕ} (hd : 0 < d) (hm : d < m) {s : ℝ} (hs : 1 ≤ s) (ht : s < 10) (n : ℕ) (B : ℝ) (hb : ∀ y : Sides m, (∀ i, 0 < y i) → |mean (observation d s) n y| ≤ B) (y : Sides m) (hy : ∀ i, 0 < y i) :
    |∫ p, mean (observation d s) n (childSides y p (fun _ => true)) ∂cutLaw m| ≤ B - B / omaJac m := by
  let f := fun p : Cuts m => mean (observation d s) n (childSides y p (fun _ => true))
  have hf : Measurable f := (oma_mean_meas (oma_obs_meas d s) n).comp ((oma_child_meas _).comp (measurable_const.prodMk measurable_id))
  apply oma_gain_absolute hd hf (fun p => mean_uniform_bound (obs_abs_bound d hs ht) n _)
  · filter_upwards [cutLaw_ae_interior m] with p hp
    exact hb _ (childSides_pos_of_pos y p _ hy hp)
  · first | exact oma_scramble_swap hd hm y hy hs ht n | skip
    letI := uniformCut_prob
    letI := cutLaw_prob m
    let F := fun z : ℝ × Cuts m => f (((10:ℝ)^(z.1/d)/10) • z.2)
    have hF : Measurable F := by apply hf.comp; fun_prop
    have hI : Integrable F (uniformCut.prod (cutLaw m)) := Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun _ => mean_uniform_bound (obs_abs_bound d hs ht) n _)
    change (∫ u, ∫ p, F (u,p) ∂cutLaw m ∂uniformCut) = 0
    rw [integral_integral_swap hI]
    exact integral_eq_zero_of_ae (oma_true_child_scramble hd hm y hy hs ht n)

lemma oma_obs_rate {m d : ℕ} (hd : 0 < d) (hm : d < m) {s : ℝ} (hs : 1 ≤ s) (ht : s < 10) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n (x : Sides m), (∀ i, 0 < x i) → |mean (observation d s) n x| ≤ r^n := by
  have hJ := omaJac_ge m
  have h2 : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  let r := 1 - 1 / (omaJac m * 2^m)
  have hden : 1 ≤ omaJac m * 2^m := one_le_mul_of_one_le_of_one_le hJ h2
  have hp := lt_of_lt_of_le zero_lt_one hden
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hden))
  refine ⟨r, hr, sub_lt_self _ (one_div_pos.mpr hp), ?_⟩
  intro n
  induction n with
  | zero => intro x hx; simpa [mean] using obs_abs_bound d hs ht x
  | succ n ih =>
    intro x hx
    have h := oma_mean_one_saving _ (oma_obs_meas d s) n x hx (r^n) (r^n / omaJac m) ih (oma_true_gain_final hd hm hs ht n _ ih x hx)
    convert h using 1
    rw [pow_succ r]; dsimp [r]; ring

open MeasureTheory Filter Topology OMA.S_arxiv_2308_07404

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_07404.main := by
  intro m d hd hm x hx s hs ht
  obtain ⟨r,hr,hr1,hg⟩ := oma_obs_rate hd hm hs ht
  first | exact oma_limits_of_rate (by omega) _ hr hr1 hg x hx | skip
  let g : Sides m → ℝ := observation d s
  let t := max (3/4:ℝ) r
  have ht3 : 3/4 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t < 1 := max_lt (by norm_num) hr1
  have h2 : (2:ℝ) ≤ 2^m := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ m) : 2^1 ≤ (2:ℝ)^m)
  have sqrate (n : ℕ) : ∀ y : Sides m, (∀ i, 0 < y i) → |squareMean g n y| ≤ 4 * t^n := by
    induction n with
    | zero => intro y hy; simp [squareMean, g]; linarith [obs_sq_le_one d hs ht y]
    | succ n ih =>
      intro y hy
      apply (oma_sq_step g n (4*t^n) (r^n) (pow_nonneg hr _) ih (hg n) y hy).trans
      have hdiv : 4*t^n/(2:ℝ)^m ≤ 2*t^n := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (pow_nonneg ht0 n)]
      have hpow : (r^n)^2 ≤ t^n := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        apply pow_le_pow_left₀ (sq_nonneg _) _ _
        exact le_trans (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)] : r^2 ≤ r) (le_max_right _ _)
      rw [pow_succ t]; nlinarith [mul_nonneg (sub_nonneg.mpr ht3) (pow_nonneg ht0 n)]
  have h := squeeze_zero_norm (f := fun n => mean g n x) (fun n => hg n x hx) (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1)
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1
  have hs' : Tendsto (fun n => squareMean g n x) atTop (𝓝 0) := squeeze_zero_norm (fun n => sqrate n x hx) (by simpa using hh.const_mul 4)
  exact ⟨h, by simpa using hs'.sub (h.pow 2)⟩
