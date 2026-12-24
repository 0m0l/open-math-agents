import OMAStatements.S_mo_259205
import Mathlib

open Filter Topology

namespace OMA_Helpers

variable {P : Type} {K : Type} [NormedField K] [CompleteSpace K]

noncomputable def spl [DecidableEq P] (q : P) (T : Finset P) (hq : q ∉ T) :
    ℕ × {f : P →₀ ℕ // f.support ⊆ T} ≃ {f : P →₀ ℕ // f.support ⊆ insert q T} where
  toFun x := ⟨Finsupp.single q x.1 + x.2.1, by
    intro p hp
    by_cases h : p = q
    · simp [h]
    · refine Finset.mem_insert_of_mem (x.2.2 ?_)
      simpa [Finsupp.single_apply, Ne.symm h] using hp⟩
  invFun f := (f.1 q, ⟨f.1.erase q, by
    intro p hp
    rw [Finsupp.support_erase, Finset.mem_erase] at hp
    exact (Finset.mem_insert.1 (f.2 hp.2)).resolve_left hp.1⟩)
  left_inv x := by
    obtain ⟨n, f, hf⟩ := x
    have h0 : f q = 0 := by
      by_contra h
      exact hq (hf (Finsupp.mem_support_iff.2 h))
    ext p
    · simp [h0]
    · by_cases h : p = q
      · simp [h, h0]
      · simp [h, Finsupp.single_apply, Ne.symm h]
  right_inv f := by
    ext p
    simp [Finsupp.single_add_erase]

lemma fin_sum (a : P → K) (ha : ∀ p, ‖a p‖ < 1) (T : Finset P) :
    Summable (fun f : {f : P →₀ ℕ // f.support ⊆ T} ↦ ‖f.1.prod (fun p e ↦ a p ^ e)‖) ∧
    ∑' f : {f : P →₀ ℕ // f.support ⊆ T}, f.1.prod (fun p e ↦ a p ^ e)
      = ∏ p ∈ T, (1 - a p)⁻¹ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    haveI : Unique {f : P →₀ ℕ // f.support ⊆ ∅} :=
      ⟨⟨⟨0, by simp⟩⟩, fun f ↦ Subtype.ext (by simpa using f.2)⟩
    have hd : (default : {f : P →₀ ℕ // f.support ⊆ ∅}).1 = 0 := by
      simpa using (default : {f : P →₀ ℕ // f.support ⊆ ∅}).2
    refine ⟨(hasSum_unique _).summable, ?_⟩
    rw [(hasSum_unique _).tsum_eq, hd]; simp
  | insert q T hq ih =>
    have key : ∀ x, (spl q T hq x).1.prod (fun p e ↦ a p ^ e)
        = a q ^ x.1 * x.2.1.prod (fun p e ↦ a p ^ e) := by
      intro x
      change (Finsupp.single q x.1 + x.2.1).prod _ = _
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp)]
    have hg : Summable (fun n : ℕ ↦ ‖a q ^ n‖) := by
      simpa using summable_geometric_of_lt_one (norm_nonneg (a q)) (ha q)
    constructor
    · rw [← (spl q T hq).summable_iff]
      refine (hg.mul_norm ih.1).congr fun x ↦ ?_
      simp only [Function.comp_apply, key]
    · rw [← (spl q T hq).tsum_eq, Finset.prod_insert hq, ← ih.2,
        ← tsum_geometric_of_norm_lt_one (ha q), tsum_mul_tsum_of_summable_norm hg ih.1]
      exact tsum_congr key

lemma mult (a : P → K) (hs : Summable (fun p ↦ ‖a p‖)) (ha : ∀ p, ‖a p‖ < 1) :
    Multipliable (fun p ↦ (1 - a p)⁻¹) := by
  have h : Summable (fun p ↦ ‖a p * (1 - a p)⁻¹‖) := by
    refine Summable.of_norm_bounded_eventually (hs.mul_left 2) ?_
    filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
      with p hp
    have h1 : 1 - ‖a p‖ ≤ ‖1 - a p‖ := by simpa using norm_sub_norm_le 1 (a p)
    have h2 : ‖1 - a p‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [norm_norm, norm_mul, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  refine (multipliable_one_add_of_summable h).congr fun p ↦ ?_
  have : 1 - a p ≠ 0 := by
    intro h0
    have h1 := ha p
    rw [← sub_eq_zero.1 h0, norm_one] at h1
    exact lt_irrefl _ h1
  field_simp
  ring

lemma norm_pr (a : P → K) (f : P →₀ ℕ) :
    ‖f.prod (fun p e ↦ a p ^ e)‖ = f.prod (fun p e ↦ ‖a p‖ ^ e) := by
  simp [Finsupp.prod, norm_prod]

lemma summ (a : P → K) (hs : Summable (fun p ↦ ‖a p‖)) (ha : ∀ p, ‖a p‖ < 1) :
    Summable (fun f : P →₀ ℕ ↦ ‖f.prod (fun p e ↦ a p ^ e)‖) := by
  classical
  have hr : ∀ p, ‖(‖a p‖)‖ < 1 := by simpa using ha
  have hm := (mult (fun p ↦ ‖a p‖) (by simpa using hs) hr).hasProd
  have hmono : Monotone (fun T : Finset P ↦ ∏ p ∈ T, (1 - ‖a p‖)⁻¹) := by
    intro S T hST
    change ∏ p ∈ S, (1 - ‖a p‖)⁻¹ ≤ ∏ p ∈ T, (1 - ‖a p‖)⁻¹
    rw [← Finset.prod_sdiff hST]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun p _ ↦ ?_) ?_
    · have := ha p; exact inv_nonneg.2 (by linarith)
    · refine Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
        (fun _ _ h1 h2 ↦ one_le_mul_of_one_le_of_one_le h1 h2) le_rfl fun p _ ↦ ?_
      exact (one_le_inv₀ (by linarith [ha p])).2 (by linarith [norm_nonneg (a p)])
  refine summable_of_sum_le (c := ∏' p, (1 - ‖a p‖)⁻¹) (fun _ ↦ norm_nonneg _) fun U ↦ ?_
  have hfs := fin_sum (fun p ↦ ‖a p‖) hr (U.sup Finsupp.support)
  refine le_trans ?_ (hmono.ge_of_tendsto hm (U.sup Finsupp.support))
  simp only [← hfs.2]
  have hU : ∀ f ∈ U, f.support ⊆ U.sup Finsupp.support := fun f hf ↦ Finset.le_sup hf
  rw [← Finset.sum_subtype_of_mem _ hU]
  simp only [norm_pr]
  refine Summable.sum_le_tsum _ (fun f _ ↦ ?_) hfs.1.of_norm
  exact Finset.prod_nonneg fun p _ ↦ pow_nonneg (norm_nonneg _) _

lemma euler (a : P → K) (hs : Summable (fun p ↦ ‖a p‖)) (ha : ∀ p, ‖a p‖ < 1) :
    ∑' f : P →₀ ℕ, f.prod (fun p e ↦ a p ^ e) = ∏' p, (1 - a p)⁻¹ := by
  classical
  have hm := (mult a hs ha).hasProd
  have ht : Tendsto (fun T : Finset P ↦ ∑' f : P →₀ ℕ,
      Set.indicator {f : P →₀ ℕ | f.support ⊆ T} (fun f ↦ f.prod (fun p e ↦ a p ^ e)) f) atTop
      (𝓝 (∑' f : P →₀ ℕ, f.prod (fun p e ↦ a p ^ e))) := by
    refine tendsto_tsum_of_dominated_convergence (summ a hs ha) (fun f ↦ ?_)
      (Eventually.of_forall fun T f ↦ norm_indicator_le_norm_self _ _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop f.support] with T hT
    rw [Set.indicator_of_mem]
    exact hT
  refine tendsto_nhds_unique ht (Tendsto.congr (fun T ↦ ?_) hm)
  rw [← (fin_sum a ha T).2]
  exact tsum_subtype {f : P →₀ ℕ | f.support ⊆ T} (fun f ↦ f.prod (fun p e ↦ a p ^ e))

lemma cp (x : ℝ) (hx : 0 ≤ x) (s : ℂ) (n : ℕ) :
    ((x ^ n : ℝ) : ℂ) ^ s = ((x : ℂ) ^ s) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (pow_nonneg hx n) hx, ih,
      pow_succ]

lemma cprod (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) (s : ℂ) (e : P → ℕ) (S : Finset P) :
    ((∏ p ∈ S, N p ^ e p : ℝ) : ℂ) ^ s = ∏ p ∈ S, ((N p : ℂ) ^ s) ^ e p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (pow_nonneg (hN q) _)
        (Finset.prod_nonneg fun p _ ↦ pow_nonneg (hN p) _), ih, cp _ (hN q)]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_259205.main := by
  intro P N hN χ hχ s hs hsum
  have h0 : ∀ p, 0 < N p := fun p ↦ one_pos.trans (hN p)
  have hle : ∀ p, ‖χ p * ((N p : ℝ) : ℂ) ^ (-s)‖ ≤ (N p) ^ (-s.re) := by
    intro p
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (h0 p), Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (h0 p).le _) (hχ p)
  have ha : ∀ p, ‖χ p * ((N p : ℝ) : ℂ) ^ (-s)‖ < 1 := fun p ↦
    (hle p).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (hN p) (by linarith))
  have hsa : Summable (fun p ↦ ‖χ p * ((N p : ℝ) : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum
  have key : ∀ f : P →₀ ℕ,
      (f.prod (fun p e ↦ χ p ^ e)) * ((f.prod (fun p e ↦ N p ^ e) : ℝ) : ℂ) ^ (-s)
        = f.prod (fun p e ↦ (χ p * ((N p : ℝ) : ℂ) ^ (-s)) ^ e) := by
    intro f
    simp only [Finsupp.prod]
    rw [OMA_Helpers.cprod N (fun p ↦ (h0 p).le), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ (mul_pow _ _ _).symm
  simp only [key]
  exact ⟨OMA_Helpers.summ _ hsa ha, OMA_Helpers.mult _ hsa ha, OMA_Helpers.euler _ hsa ha⟩
