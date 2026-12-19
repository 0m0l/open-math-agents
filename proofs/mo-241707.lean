import OMAStatements.S_mo_241707
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_241707.main := by
  intro K _ M _ _ _ U V hUV hV
  have hV_iter : ∀ (n : ℕ) (x : M), ‖V^[n] x‖ ≤ ‖x‖ := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc ‖V (V^[n] x)‖
          ≤ ‖V‖ * ‖V^[n] x‖ := V.le_opNorm _
        _ ≤ 1 * ‖x‖ := mul_le_mul hV ih (norm_nonneg _) zero_le_one
        _ = ‖x‖ := one_mul _
  constructor
  · intro g μ hg hUg hμ
    constructor
    · intro h0
      have hgeq : g = μ • V g := sub_eq_zero.mp h0
      have hnorm : ‖g‖ ≤ ‖μ‖ * ‖g‖ := by
        calc ‖g‖ = ‖μ • V g‖ := congr_arg norm hgeq
          _ = ‖μ‖ * ‖V g‖ := norm_smul μ (V g)
          _ ≤ ‖μ‖ * (‖V‖ * ‖g‖) := mul_le_mul_of_nonneg_left (V.le_opNorm g) (norm_nonneg μ)
          _ ≤ ‖μ‖ * (1 * ‖g‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hV (norm_nonneg g)) (norm_nonneg μ)
          _ = ‖μ‖ * ‖g‖ := by rw [one_mul]
      have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      nlinarith
    · rw [map_sub, map_smul, hUg, hUV, sub_self]
  · intro f₀ hf₀ hUf₀
    have heig : ∀ c : K, ‖c‖ < 1 →
        let f : M := ∑' n : ℕ, c ^ n • (V^[n] f₀)
        Summable (fun n : ℕ => c ^ n • (V^[n] f₀)) ∧
        f ≠ 0 ∧
        U f = c • f := by
      intro c hc f
      have hsum : Summable (fun n : ℕ => c ^ n • (V^[n] f₀)) := by
        refine Summable.of_norm_bounded (g := fun n : ℕ => ‖c‖ ^ n * ‖f₀‖) ?_ ?_
        · exact (summable_geometric_of_lt_one (norm_nonneg c) hc).mul_right ‖f₀‖
        · intro n
          rw [norm_smul, norm_pow]
          exact mul_le_mul_of_nonneg_left (hV_iter n f₀) (pow_nonneg (norm_nonneg c) n)
      have hshift : f = f₀ + c • V f := by
        have hcV : c • V f = ∑' n : ℕ, c ^ (n + 1) • (V^[n + 1] f₀) := by
          have h1 : (c • V) f = ∑' n : ℕ, (c • V) (c ^ n • (V^[n] f₀)) :=
            (hsum.hasSum.map (c • V).toAddMonoidHom (c • V).continuous).tsum_eq.symm
          change (c • V) f = _
          rw [h1]
          congr 1
          funext n
          simp only [smul_apply, map_smul, smul_smul, pow_succ,
            Function.iterate_succ_apply', mul_comm]
        rw [hcV]
        simpa only [pow_zero, one_smul, Function.iterate_zero, id_eq] using hsum.tsum_eq_zero_add
      have hf_ne : f ≠ 0 := by
        intro h0
        rw [h0, map_zero, smul_zero, add_zero] at hshift
        exact hf₀ hshift.symm
      have hUf : U f = c • f := by
        conv_lhs => rw [hshift]
        rw [map_add, map_smul, hUf₀, zero_add, hUV]
      exact ⟨hsum, hf_ne, hUf⟩
    refine ⟨heig, ?_⟩
    obtain ⟨ϖ, hϖ_pos, hϖ_lt⟩ := NormedField.exists_norm_lt_one K
    have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ_pos
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ϖ ^ (n + 1)) ?_ ?_
    · intro m n hmn
      have hnorm := congr_arg norm hmn
      simp only [norm_pow] at hnorm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖ϖ‖ ^ (n + 1) < ‖ϖ‖ ^ (m + 1) :=
          pow_lt_pow_right_of_lt_one₀ hϖ_pos hϖ_lt (by omega)
        linarith
      · have : ‖ϖ‖ ^ (m + 1) < ‖ϖ‖ ^ (n + 1) :=
          pow_lt_pow_right_of_lt_one₀ hϖ_pos hϖ_lt (by omega)
        linarith
    · intro n
      have hn_lt : ‖ϖ ^ (n + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg ϖ) hϖ_lt (Nat.succ_ne_zero n)
      obtain ⟨_, hf_ne, hUf⟩ := heig (ϖ ^ (n + 1)) hn_lt
      exact ⟨pow_ne_zero (n + 1) hϖ_ne, _, hf_ne, hUf⟩
