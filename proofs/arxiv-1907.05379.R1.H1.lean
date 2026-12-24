import OMAReductions.R_arxiv_1907_05379_R1
import Mathlib
open Filter Topology

theorem OMA.solution : OMA.R_arxiv_1907_05379_R1.H1 := by
  intro f g c inc lim sup
  have neg : Subadditive (fun t => -g t) := by
    intro m n
    simpa only [neg_add] using neg_le_neg (sup m n)
  have past {r : ℝ} {t : ℕ} (ht : 0 < t) (h : r < g t / t) :
      ∀ᶠ n : ℕ in atTop, r < g n / n := by
    have low : -g t / t < -r := by rwa [neg_div,neg_lt_neg_iff]
    simpa only [neg_div,neg_lt_neg_iff] using
      neg.eventually_div_lt_of_div_lt ht.ne' low
  have small (t m : ℕ) : f t m / t ≤ g t / t := by
    have h : f t m ≤ g t :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (lim t)
        ((eventually_ge_atTop m).mono fun _ e => inc t e)
    exact div_le_div_of_nonneg_right h (by positivity)
  constructor
  · intro l
    constructor
    · intro t ht m
      refine (small t m).trans ?_
      by_contra! h
      obtain ⟨r,hr,hr'⟩ := exists_between h
      obtain ⟨n,u,v⟩ := ((past ht hr').and (l.eventually (gt_mem_nhds hr))).exists
      exact (lt_asymm u v)
    · intro r hr
      obtain ⟨t,ht,u⟩ := ((eventually_gt_atTop (0 : ℕ)).and
        (l.eventually (lt_mem_nhds hr))).exists
      obtain ⟨m,hm⟩ := (((lim t).div_const (t : ℝ)).eventually (lt_mem_nhds u)).exists
      exact ⟨t,ht,m,hm⟩
  · rintro ⟨ub,lb⟩
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro r hr
      obtain ⟨t,ht,m,hm⟩ := lb r hr
      exact past ht (hm.trans_le (small t m))
    · intro r hr
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
      exact lt_of_le_of_lt (le_of_tendsto ((lim t).div_const (t : ℝ))
        (Eventually.of_forall (ub t ht))) hr
