import OMAStatements.S_mo_444125
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

open OMA.S_mo_444125

theorem OMA.solution : type_of% @OMA.S_mo_444125.main := by
  constructor
  · intro M K _ _ _ _ P π γ ℓ hP hπ hγ hLip
    let f (r : ℝ) (k : K) := dist (π k) (P (γ k (ℓ + r)))
    let F (r : ℝ) := sSup (Set.range (f r))
    change LipschitzWith 1 F
    have hmax (r : ℝ) : ∃ k, F r = f r k ∧ ∀ j, f r j ≤ f r k := by
      have hc : Continuous (f r) := hπ.dist (hP.continuous.comp (hγ (ℓ + r)))
      obtain ⟨k, _, hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
      have hle : ∀ j, f r j ≤ f r k := isMaxOn_univ_iff.mp hk
      have hg : IsGreatest (Set.range (f r)) (f r k) := by
        refine ⟨⟨k, rfl⟩, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact hle j
      exact ⟨k, hg.csSup_eq, hle⟩
    have hcompare (r s : ℝ) : F r ≤ F s + dist r s := by
      obtain ⟨k, hk, _⟩ := hmax r
      obtain ⟨j, hj, hjle⟩ := hmax s
      have hd : dist (P (γ k (ℓ + s))) (P (γ k (ℓ + r))) ≤ dist r s := by
        calc
          _ ≤ dist (γ k (ℓ + s)) (γ k (ℓ + r)) := by
            simpa only [NNReal.coe_one, one_mul] using hP.dist_le_mul _ _
          _ ≤ dist (ℓ + s) (ℓ + r) := by
            simpa only [NNReal.coe_one, one_mul] using (hLip k).dist_le_mul (ℓ + s) (ℓ + r)
          _ = dist s r := by simp only [Real.dist_eq, add_sub_add_left_eq_sub]
          _ = dist r s := dist_comm s r
      calc
        F r = f r k := hk
        _ ≤ f s k + dist (P (γ k (ℓ + s))) (P (γ k (ℓ + r))) :=
          dist_triangle _ _ _
        _ ≤ F s + dist r s := add_le_add (hj ▸ hjle k) hd
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simp only [NNReal.coe_one, one_mul, Real.dist_eq (F r) (F s)]
    rw [abs_le]
    have hrs := hcompare r s
    have hsr := hcompare s r
    rw [dist_comm s r] at hsr
    constructor <;> linarith
  · intro Q h0 hclosed hext b hb
    let S : Set ℝ := {t | 0 ≤ t ∧ Q t}
    have hsub : Set.Icc (0 : ℝ) b ⊆ S := by
      refine (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
        ⟨le_rfl, h0⟩ ?_
      intro t ht htS
      obtain ⟨ε, hε, h⟩ := hext t ht.1 (fun x hx hxt => (htS ⟨hx, hxt⟩).2)
      filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right t hε)] with x hx
      have hx0 : 0 ≤ x := ht.1.trans hx.1.le
      exact ⟨hx0, h x hx0 hx.2⟩
    exact (hsub ⟨hb, le_rfl⟩).2
