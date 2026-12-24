import OMAStatements.S_mo_167918
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.SpecificLimits.Normed

namespace OMA.P_mo_167918
open OMA.S_mo_167918 Topology

lemma mul_mem_of_closed (K : AddSubgroup ℤ_[2]) (hK : IsClosed (K : Set ℤ_[2])) {x : ℤ_[2]}
    (hx : x ∈ K) (c : ℤ_[2]) : c * x ∈ K := by
  refine PadicInt.denseRange_natCast.induction_on c ?_ ?_
  · exact hK.preimage (continuous_id.mul continuous_const)
  · intro n
    show (n : ℤ_[2]) * x ∈ K
    rw [← nsmul_eq_mul]
    exact K.nsmul_mem hx n

def toIdeal (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) : Ideal ℤ_[2] where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' c _ hx := mul_mem_of_closed H hH hx c

lemma span_eq_ball (n : ℕ) : ((Ideal.span {(2 : ℤ_[2]) ^ n} : Ideal ℤ_[2]) : Set ℤ_[2]) =
    Metric.closedBall 0 ((2 : ℝ) ^ (-n : ℤ)) := by
  ext x
  simp only [SetLike.mem_coe, Metric.mem_closedBall, dist_zero_right]
  have := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) x n
  push_cast at this
  exact this.symm

lemma span_isOpen (n : ℕ) : IsOpen ((Ideal.span {(2 : ℤ_[2]) ^ n} : Ideal ℤ_[2]) : Set ℤ_[2]) := by
  rw [span_eq_ball]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by norm_num) _).ne'

lemma closed_structure (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) (hne : H ≠ ⊥) :
    ∃ n : ℕ, (H : Set ℤ_[2]) = ((Ideal.span {(2 : ℤ_[2]) ^ n} : Ideal ℤ_[2]) : Set ℤ_[2]) := by
  have : toIdeal H hH ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ toIdeal H hH := hx
    rw [h] at this
    simpa using this
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p this
  exact ⟨n, congrArg (fun J : Ideal ℤ_[2] => (J : Set ℤ_[2])) hn⟩

lemma hasRank_one (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) (hne : H ≠ ⊥) :
    HasRank H 1 := by
  obtain ⟨n, hn⟩ := closed_structure H hH hne
  have hmem : (2 : ℤ_[2]) ^ n ∈ H := by
    rw [← SetLike.mem_coe, hn]; exact Ideal.mem_span_singleton_self _
  constructor
  · refine ⟨{(2 : ℤ_[2]) ^ n}, Finset.card_singleton _, ?_⟩
    rw [Finset.coe_singleton]
    apply le_antisymm
    · apply AddSubgroup.topologicalClosure_minimal _ _ hH
      rw [AddSubgroup.closure_le]
      simpa using hmem
    · intro x hx
      rw [← SetLike.mem_coe, hn, SetLike.mem_coe, Ideal.mem_span_singleton'] at hx
      obtain ⟨c, rfl⟩ := hx
      exact mul_mem_of_closed _ (AddSubgroup.isClosed_topologicalClosure _)
        (AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure (Set.mem_singleton _))) c
  · intro S hS
    by_contra hlt
    have h0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h0
    apply hne
    rw [← hS, eq_bot_iff]
    apply AddSubgroup.topologicalClosure_minimal _ _ (by simp)
    simp

end OMA.P_mo_167918

open OMA.P_mo_167918 Topology

/-- ℤ₂: closed subgroups are the ideals 2ⁿℤ₂ (or 0), so it is Noetherian and just-infinite, every nonzero closed subgroup has rank 1, and Schreier's formula reads 0 = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_167918.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Infinite.of_injective (Nat.cast : ℕ → ℤ_[2]) Nat.cast_injective, ?_, ?_, ?_⟩
  · intro H hmono hcl
    let J : ℕ →o Ideal ℤ_[2] := ⟨fun i => toIdeal (H i) (hcl i), fun i j hij x hx => hmono hij hx⟩
    obtain ⟨n, hn⟩ := (wellFoundedGT_iff_monotone_chain_condition.1 inferInstance) J
    refine ⟨n, fun m hm => ?_⟩
    have := congrArg (fun J : Ideal ℤ_[2] => (J : Set ℤ_[2])) (hn m hm)
    exact SetLike.coe_injective this
  · intro N _ hcl hne
    obtain ⟨n, hn⟩ := closed_structure N hcl hne
    rw [hn]
    exact span_isOpen n
  · refine ⟨1, hasRank_one ⊤ isClosed_univ (by simp), fun H hH => ⟨1, ?_, by simp⟩⟩
    refine hasRank_one H (AddSubgroup.isClosed_of_isOpen H hH) ?_
    intro hbot
    have h0 : IsOpen ({0} : Set ℤ_[2]) := by
      have := hH; rw [hbot] at this; simpa using this
    have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℤ_[2]) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        have h2 := PadicInt.norm_p (p := 2)
        push_cast at h2
        rw [h2]; norm_num)
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (hlim (h0.mem_nhds rfl))
    have := hk k le_rfl
    simp at this
