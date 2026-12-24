import OMAReductions.R_arxiv_2603_00344_R1
import Mathlib

open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

private theorem return_range (o : Offspring) (n : ℕ) (v : Vertex) :
    0 ≤ returnFrom o n v ∧ returnFrom o n v ≤ 1 := by
  induction n generalizing v with
  | zero => by_cases hv : v = [] <;> simp [returnFrom,hv]
  | succ n ih =>
    rw [returnFrom]
    let S := neighbors o v
    constructor
    · exact div_nonneg (sum_nonneg (fun j _ => (ih j).1)) (by positivity)
    · by_cases h : 0 < S.card
      · rw [div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < S.card),one_mul]
        exact (sum_le_sum (s := S) (fun j _ => (ih j).2)).trans_eq (by simp)
      · have : S = ∅ := card_eq_zero.mp (by omega)
        simp [show neighbors o v = ∅ from this]

private theorem return_meas (n : ℕ) (v : Vertex) :
    Measurable (fun o => returnFrom o n v) := by
  induction n generalizing v with
  | zero => simp only [returnFrom]; exact measurable_const
  | succ n ih =>
    let S (k : ℕ) : Finset Vertex :=
      let ch := (range k).image (fun j => j :: v)
      match v with
      | [] => ch
      | _ :: p => insert p ch
    let g (p : Offspring × ℕ) := (∑ j ∈ S p.2, returnFrom p.1 n j) / ((S p.2).card:ℝ)
    have h : Measurable g := measurable_from_prod_countable_left fun k =>
      (Finset.measurable_sum (S k) fun j _ => ih j).div_const ((S k).card:ℝ)
    exact h.comp (measurable_id.prodMk (measurable_pi_apply v))

private theorem adjacent (o : Offspring) {v j : Vertex} (h : present o v)
    (hj : j ∈ neighbors o v) : present o j ∧ v ∈ neighbors o j := by
  cases v with
  | nil =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨⟨h,mem_range.mp hi⟩,by simp [neighbors]⟩
  | cons i p =>
    have hp : present o p ∧ i < o p := h
    rcases mem_insert.mp hj with rfl | hj
    · refine ⟨hp.1,?_⟩
      cases j <;> simp [neighbors,hp.2]
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact ⟨⟨h,mem_range.mp hk⟩,by simp [neighbors]⟩

private theorem root_degree (o : Offspring) (h : survives o) :
    0 < (neighbors o []).card := by
  obtain ⟨v,hv,hp⟩ := h 1
  match v with
  | [] => simp at hv
  | i :: p =>
    have he : p = [] := by simpa using hv
    subst p
    have hh : present o [] ∧ i < o [] := hp
    exact card_pos.mpr ⟨[i],mem_image.mpr ⟨i,mem_range.mpr hh.2,rfl⟩⟩

private theorem step_eq (o : Offspring) (n : ℕ) (v : Vertex) :
    ((neighbors o v).card:ℝ) * returnFrom o (n+1) v =
      ∑ j ∈ neighbors o v, returnFrom o n j := by
  rw [returnFrom]
  by_cases h : (neighbors o v).card = 0
  · simp [card_eq_zero.mp h]
  · exact mul_div_cancel₀ _ (by exact_mod_cast h)

private theorem interchange (o : Offspring) (S T : Finset Vertex)
    (hs : ∀ v ∈ S, present o v) (ht : ∀ v ∈ T, present o v) (f g : Vertex → ℝ) :
    (∑ v ∈ S, f v * ∑ j ∈ neighbors o v ∩ T, g j) =
    ∑ j ∈ T, g j * ∑ v ∈ neighbors o j ∩ S, f v := by
  have swap (v : Vertex) (U : Finset Vertex) : neighbors o v ∩ U =
      U.filter fun i => i ∈ neighbors o v := by ext; simp [and_comm]
  simp_rw [swap,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  have he : j ∈ neighbors o i ↔ i ∈ neighbors o j :=
    ⟨fun h => (adjacent o (hs i hi) h).2,fun h => (adjacent o (ht j hj) h).2⟩
  simp [he,mul_comm]

private theorem return_energy (o : Offspring) (n m : ℕ) (S : Finset Vertex)
    (hs : ∀ v ∈ S, present o v) :
    (∑ v ∈ S, ((neighbors o v).card:ℝ) * returnFrom o n v * returnFrom o m v) ≤
      ((neighbors o []).card:ℝ) * returnFrom o (n+m) [] := by
  induction n generalizing m S with
  | zero =>
    simp only [returnFrom,zero_add,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (return_range _ _ _).1
  | succ n ih =>
    let T := S.biUnion (neighbors o)
    have ht (j) (hj : j ∈ T) : present o j := by
      obtain ⟨v,hv,he⟩ := mem_biUnion.mp hj
      exact (adjacent o (hs v hv) he).1
    rw [show n+1+m = n+(m+1) by omega]
    refine le_trans (le_of_eq (Eq.trans ?_ (interchange o S T hs ht (returnFrom o m)
      (returnFrom o n)))) (le_trans ?_ (ih (m+1) T ht))
    · apply sum_congr rfl
      intro v hv
      have sub : neighbors o v ⊆ T := fun j hj => mem_biUnion.mpr ⟨v,hv,hj⟩
      rw [step_eq,inter_eq_left.mpr sub,mul_comm]
    · apply sum_le_sum
      intro j hj
      rw [mul_comm _ (returnFrom o n j),mul_assoc,step_eq]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inter_subset_left
        (fun v _ _ => (return_range _ _ _).1)) (return_range _ _ _).1

private theorem subsolution (o : Offspring) (ho : survives o) (n : ℕ)
    (L B : ℝ) (hL : 0 < L) (hB : 0 < B) (S : Finset Vertex) (w : Vertex → ℝ)
    (hr : [] ∈ S) (h0 : w [] = 1) (hs : ∀ v ∈ S, present o v ∧ 0 ≤ w v)
    (hw : ∀ v ∈ S, L * (neighbors o v).card * w v ≤ ∑ j ∈ neighbors o v ∩ S, w j)
    (hm : (∑ v ∈ S, (neighbors o v).card * (w v)^2) ≤ B) :
    L^(2*n)/B ≤ returnFrom o (2*n) [] := by
  let d (v) : ℝ := (neighbors o v).card
  have hd (v) : 0 ≤ d v := by unfold d; positivity
  have hroot : 1 ≤ d [] := by unfold d; exact_mod_cast root_degree o ho
  have d0 : 0 < d [] := by linarith
  have pr (v) (hv : v ∈ S) := (hs v hv).1
  have a (k : ℕ) : d [] * L^k ≤ ∑ v ∈ S, d v * returnFrom o k v * w v := by
    induction k with
    | zero => simp [returnFrom,ite_mul,mul_ite,sum_ite_eq',hr,h0]
    | succ k ih =>
      rw [pow_succ,← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ih hL.le) ?_
      rw [sum_mul]
      refine le_trans ?_ (le_trans (le_of_eq
        (interchange o S S pr pr (returnFrom o k) w)) ?_)
      · apply sum_le_sum
        intro v hv
        exact le_trans (le_of_eq (by unfold d; ring))
          (mul_le_mul_of_nonneg_left (hw v hv) (return_range _ _ _).1)
      · apply sum_le_sum
        intro v hv
        unfold d
        rw [step_eq,mul_comm _ (w v)]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inter_subset_left
          (fun i _ _ => (return_range _ _ _).1)) (hs v hv).2
  have cs := sum_mul_sq_le_sq_mul_sq S
    (fun v => Real.sqrt (d v) * returnFrom o n v) (fun v => Real.sqrt (d v) * w v)
  simp_rw [mul_pow,Real.sq_sqrt (hd _),
    show ∀ v, Real.sqrt (d v) * returnFrom o n v * (Real.sqrt (d v) * w v) =
      d v * returnFrom o n v * w v from fun v => by
        rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt (hd _),← mul_assoc]] at cs
  have e : (∑ v ∈ S, d v * (returnFrom o n v)^2) ≤ d [] * returnFrom o (2*n) [] := by
    simp_rw [pow_two,← mul_assoc,two_mul]
    exact return_energy o n n S pr
  have pos := (return_range o (2*n) []).1
  have aux : d [] * (L^(2*n)) ≤ d [] * (returnFrom o (2*n) [] * B) := by
    calc
      _ ≤ (d [] * L^n)^2 := by
        rw [Nat.mul_comm,pow_mul,mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ ≤ _ := by
        refine le_trans (pow_le_pow_left₀ (by positivity) (a n) 2) (le_trans cs ?_)
        rw [← mul_assoc]
        exact mul_le_mul e hm (sum_nonneg fun v _ => mul_nonneg (hd v) (sq_nonneg _))
          (mul_nonneg d0.le pos)
  exact (div_le_iff₀ hB).mpr (le_of_mul_le_mul_left aux d0)

theorem OMA.solution : OMA.R_arxiv_2603_00344_R1.H2 := by
  intro μ n L B hL hB E me hs he
  let P := treeLaw μ
  have hp : IsProbabilityMeasure P := by unfold P treeLaw; infer_instance
  let F (o) := returnFrom o (2*n) []
  have hi : Integrable F P := by
    refine (integrable_const (1:ℝ)).mono' (return_meas _ _).aestronglyMeasurable ?_
    filter_upwards with o
    rw [Real.norm_eq_abs,abs_of_nonneg (return_range _ _ _).1]
    exact (return_range _ _ _).2
  have hl : P.real E * (L^(2*n)/B) ≤ ∫ o in {o | survives o}, F o ∂P := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply le_trans _ (setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall fun o => (return_range _ _ _).1) (Eventually.of_forall hs))
    apply setIntegral_mono_on (integrableOn_const) hi.integrableOn me
    intro o ho
    obtain ⟨S,w,hr,h0,hv,hw,hm⟩ := he o ho
    exact subsolution o (hs ho) n L B hL hB S w hr h0 hv hw hm
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hl ENNReal.toReal_nonneg
