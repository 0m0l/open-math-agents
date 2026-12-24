import OMAStatements.S_mo_241707
import Mathlib.Topology.Algebra.InfiniteSum.Module

open OMA.S_mo_241707
open Function

theorem OMA.solution : type_of% @OMA.S_mo_241707.main := by
  intro K _ M _ _ _ U V hUV hV
  have contract (x : M) : ‖V x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using V.le_of_opNorm_le_of_le hV (le_rfl : ‖x‖ ≤ ‖x‖)
  refine ⟨?_, ?_⟩
  · intro g μ hg he hμ
    refine ⟨?_, by rw [map_sub, map_smul, hUV, he, sub_self]⟩
    intro hz
    have heq : g = μ • V g := sub_eq_zero.mp hz
    have hlt : ‖g‖ < ‖g‖ := calc
      ‖g‖ = ‖μ • V g‖ := congrArg norm heq
      _ ≤ ‖μ‖ * ‖V g‖ := norm_smul_le _ _
      _ ≤ ‖μ‖ * ‖g‖ := mul_le_mul_of_nonneg_left (contract g) (norm_nonneg _)
      _ < ‖g‖ := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hμ (norm_pos_iff.mpr hg)
    exact (lt_irrefl _ hlt)
  · intro f₀ hf₀ hker
    have series (c : K) (hc : ‖c‖ < 1) :
        let f : M := ∑' n : ℕ, c ^ n • (V^[n] f₀)
        Summable (fun n : ℕ => c ^ n • (V^[n] f₀)) ∧ f ≠ 0 ∧ U f = c • f := by
      let a : ℕ → M := fun n => c ^ n • (V^[n] f₀)
      let f : M := ∑' n, a n
      change Summable a ∧ f ≠ 0 ∧ U f = c • f
      have hb (n : ℕ) : ‖V^[n] f₀‖ ≤ ‖f₀‖ := by
        induction n with
        | zero => exact le_rfl
        | succ n ih =>
          rw [iterate_succ_apply']
          exact (contract _).trans ih
      have hs : Summable a :=
        ((summable_geometric_of_lt_one (norm_nonneg c) hc).mul_right ‖f₀‖).of_norm_bounded
          (fun n => calc
            ‖a n‖ ≤ ‖c ^ n‖ * ‖V^[n] f₀‖ := norm_smul_le _ _
            _ ≤ ‖c‖ ^ n * ‖f₀‖ := by
              rw [norm_pow]
              exact mul_le_mul_of_nonneg_left (hb n) (pow_nonneg (norm_nonneg _) _))
      have ha (n : ℕ) : a (n + 1) = (c • V) (a n) := by
        simp [a, pow_succ, iterate_succ_apply', mul_smul, smul_comm c (c ^ n)]
      have split : f = f₀ + c • V f := calc
        f = a 0 + ∑' n : ℕ, a (n + 1) := hs.tsum_eq_zero_add
        _ = f₀ + c • V f := by
          simp only [ha, ← (c • V).map_tsum hs]
          simp [a, f]
      refine ⟨hs, ?_, ?_⟩
      · intro hz
        exact hf₀ (by simpa [hz] using split.symm)
      · conv_lhs => rw [split]
        rw [map_add, map_smul, hUV, hker, zero_add]
    refine ⟨series, ?_⟩
    obtain ⟨r, hr₀, hr⟩ := NormedField.exists_norm_lt_one K
    have hrne : r ≠ 0 := norm_pos_iff.mp hr₀
    let p : ℕ → K := fun n => r ^ (n + 1)
    have hp : StrictAnti (fun n => ‖p n‖) := by
      intro m n hmn
      simp only [p, norm_pow]
      exact pow_lt_pow_right_of_lt_one₀ hr₀ hr (Nat.succ_lt_succ hmn)
    have hinj : Injective p := fun _ _ h => hp.injective (congrArg norm h)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    have hpn : ‖p n‖ < 1 := by
      simp only [p, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hr (Nat.succ_ne_zero n)
    obtain ⟨_, hne, he⟩ := series (p n) hpn
    exact ⟨pow_ne_zero _ hrne, _, hne, he⟩
