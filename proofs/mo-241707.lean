import OMAStatements.S_mo_241707
import Mathlib.Topology.Algebra.InfiniteSum.Module

namespace OMA.S_mo_241707_aux

private lemma norm_iterate_le {K : Type*} [NontriviallyNormedField K]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace K M]
    (V : M →L[K] M) (hV : ‖V‖ ≤ 1) (x : M) (n : ℕ) :
    ‖V^[n] x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (V.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hV).trans ih)

end OMA.S_mo_241707_aux

theorem OMA.solution : type_of% @OMA.S_mo_241707.main := by
  intro K _ M _ _ _ U V hUV hV
  refine ⟨?_, ?_⟩
  · intro g μ hg hUg hμ
    refine ⟨?_, ?_⟩
    · intro hzero
      have hg_eq : g = μ • V g := sub_eq_zero.mp hzero
      have hle : ‖g‖ ≤ ‖μ‖ * ‖g‖ := by
        calc ‖g‖ = ‖μ • V g‖ := congrArg norm hg_eq
          _ = ‖μ‖ * ‖V g‖ := norm_smul μ (V g)
          _ ≤ ‖μ‖ * ‖g‖ :=
            mul_le_mul_of_nonneg_left
              ((V.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) hV))
              (norm_nonneg μ)
      exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hg) hμ).not_ge hle
    · rw [map_sub, map_smul, hUV, hUg, sub_self]
  · intro f₀ hf₀ hUf₀
    have hmain : ∀ c : K, ‖c‖ < 1 →
        let f : M := ∑' n : ℕ, c ^ n • V^[n] f₀
        Summable (fun n : ℕ => c ^ n • V^[n] f₀) ∧ f ≠ 0 ∧ U f = c • f := by
      intro c hc f
      have hsum : Summable (fun n : ℕ => c ^ n • V^[n] f₀) := by
        refine .of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg c) hc).mul_right ‖f₀‖)
          fun n => ?_
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (OMA.S_mo_241707_aux.norm_iterate_le V hV f₀ n) (pow_nonneg (norm_nonneg c) n)
      have hsplit : f = f₀ + c • V f := by
        have htail : (∑' k : ℕ, c ^ (k + 1) • V^[k + 1] f₀) = (c • V) f := by
          unfold f
          rw [(c • V).map_tsum hsum]
          refine tsum_congr fun k => ?_
          rw [ContinuousLinearMap.smul_apply, map_smul, Function.iterate_succ_apply',
            smul_smul, pow_succ']
        have h := hsum.tsum_eq_zero_add
        rw [pow_zero, one_smul, Function.iterate_zero_apply, htail] at h
        exact h
      refine ⟨hsum, ?_, ?_⟩
      · intro hf
        rw [hf, map_zero, smul_zero, add_zero] at hsplit
        exact hf₀ hsplit.symm
      · calc
          U f = U (f₀ + c • V f) := congrArg U hsplit
          _ = c • f := by rw [map_add, map_smul, hUV, hUf₀, zero_add]
    refine ⟨hmain, ?_⟩
    obtain ⟨r, hr0, hr1⟩ := NormedField.exists_norm_lt_one K
    have hr_ne : r ≠ 0 := norm_pos_iff.mp hr0
    let seq : ℕ → K := fun n => r ^ (n + 1)
    have hseq_inj : Function.Injective seq := by
      intro m n hmn
      have hnorm : ‖r‖ ^ (m + 1) = ‖r‖ ^ (n + 1) := by
        simpa [seq, norm_pow] using congrArg norm hmn
      exact Nat.succ.inj ((pow_right_strictAnti₀ hr0 hr1).injective hnorm)
    have hseq_sub : Set.range seq ⊆ {c : K | c ≠ 0 ∧ ∃ f : M, f ≠ 0 ∧ U f = c • f} := by
      rintro _ ⟨n, rfl⟩
      have hcn : ‖r ^ (n + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg r) hr1 (Nat.succ_ne_zero n)
      obtain ⟨_, hfne, hUf⟩ := hmain (r ^ (n + 1)) hcn
      exact ⟨pow_ne_zero (n + 1) hr_ne, _, hfne, hUf⟩
    exact (Set.infinite_range_of_injective hseq_inj).mono hseq_sub
