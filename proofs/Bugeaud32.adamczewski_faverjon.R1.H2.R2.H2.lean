import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2.H2:
Diagonal q-Mahler orbit admissibility at rational points beta_i in (0, 1) with
Q-linearly independent logarithms, via unique dominant monomial extraction and
dominated convergence on absolutely summable multivariable complex series.
-/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H2

open Filter
open scoped BigOperators Classical Topology

private lemma monomial_weights {ι : Type*} [Fintype ι] (α : ι → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (hlog : LinearIndependent ℚ (fun i => Real.log (α i))) :
    let w := fun (m : ι → ℕ) => ∏ i, α i ^ m i
    Function.Injective w ∧ ∀ x : ℝ, 0 < x → {m | x ≤ w m}.Finite := by
  let w (m : ι → ℕ) := ∏ i, α i ^ m i
  have logw (m : ι → ℕ) : Real.log (w m) = ∑ i, (m i : ℚ) • Real.log (α i) := by
    rw [show Real.log (w m) = _ from Real.log_prod (fun i _ => pow_ne_zero (m i) (hα i).1.ne')]
    simp [Real.log_pow, Rat.smul_def]
  constructor
  · intro u v heq
    have hs : (∑ i, ((u i : ℚ) - v i) • Real.log (α i)) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← logw]
      exact sub_eq_zero.mpr (congrArg Real.log heq)
    ext i
    have hi := Fintype.linearIndependent_iff.mp hlog _ hs i
    exact_mod_cast sub_eq_zero.mp hi
  · intro x hx
    choose N hN using fun i => exists_pow_lt_of_lt_one hx (hα i).2
    refine (Set.Finite.pi' (fun i => Set.finite_Iio (N i))).subset ?_
    intro m hm i
    have hle : w m ≤ α i ^ m i := by
      simpa only [Finset.prod_singleton] using
        (Finset.prod_le_prod_of_subset_of_le_one (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
          (fun j _ => pow_nonneg (hα j).1.le (m j))
          (fun j _ _ => pow_le_one₀ (hα j).1.le (hα j).2.le))
    change m i < N i
    by_contra! h
    exact (hN i).not_ge (le_trans (le_trans hm hle)
      (pow_le_pow_of_le_one (hα i).1.le (hα i).2.le h))

private lemma dominant_monomial {M : Type*} (w : M → ℝ) (hw : ∀ m, 0 < w m)
    (hinj : Function.Injective w) (hfinite : ∀ x : ℝ, 0 < x → {m | x ≤ w m}.Finite)
    (c : M → ℂ) (hc : ∃ m, c m ≠ 0) {L : ℕ}
    (hsum : Summable (fun m => ‖c m‖ * w m ^ L)) :
    ∀ᶠ n : ℕ in atTop, (∑' m, w m ^ n • c m) ≠ 0 := by
  obtain ⟨b, hb⟩ := hc
  let S := {m | w b ≤ w m ∧ c m ≠ 0}
  have hS : S.Finite := (hfinite (w b) (hw b)).subset fun m hm => hm.1
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image w hS ⟨b, le_rfl, hb⟩
  have htop {m} (hm : c m ≠ 0) : w m ≤ w p := by
    by_cases h : w b ≤ w m
    · exact hmax m ⟨h, hm⟩
    · exact (le_of_not_ge h).trans hp.1
  let ratio (m : M) := w m / w p
  have hpos (m) : 0 < ratio m := div_pos (hw m) (hw p)
  have hlimit (m : M) :
      Tendsto (fun n : ℕ => ratio m ^ n • c m) atTop (𝓝 (if m = p then c p else 0)) := by
    by_cases heq : m = p
    · subst m
      simp [ratio, (hw p).ne']
    · rw [if_neg heq]
      by_cases hcm : c m = 0
      · simp [hcm]
      · have hlt : ratio m < 1 :=
          (div_lt_one (hw p)).mpr ((htop hcm).lt_of_ne fun h => heq (hinj h))
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hpos m).le hlt).smul_const (c m)
  have hs : Summable (fun m => ‖c m‖ * ratio m ^ L) := by
    simpa only [ratio, div_eq_mul_inv, mul_pow, inv_pow, mul_assoc] using (hsum.mul_right (w p ^ L)⁻¹)
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ m, ‖ratio m ^ n • c m‖ ≤ ‖c m‖ * ratio m ^ L := by
    filter_upwards [eventually_ge_atTop L] with n hn m
    by_cases hz : c m = 0
    · simp [hz]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hpos m).le n), mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (hpos m).le ((div_le_one (hw p)).mpr (htop hz)) hn) (norm_nonneg _)
  have hlim : Tendsto (fun n : ℕ => ∑' m, ratio m ^ n • c m) atTop (𝓝 (c p)) := by
    simpa only [tsum_ite_eq] using tendsto_tsum_of_dominated_convergence hs hlimit hbound
  filter_upwards [hlim.eventually_ne hp.2] with n hn
  contrapose! hn
  calc
    (∑' m, ratio m ^ n • c m) = (w p ^ n)⁻¹ • ∑' m, w m ^ n • c m := by
      rw [← tsum_const_smul'']
      apply tsum_congr
      intro m
      simp only [ratio, smul_smul, div_eq_inv_mul, mul_pow, inv_pow]
    _ = 0 := by rw [hn, smul_zero]

private lemma diagonal_nonvanishing {ι : Type*} [Fintype ι] (q : ℕ) (hq : 2 ≤ q)
    (α : ι → ℝ) (hα : ∀ i, 0 < α i ∧ α i < 1)
    (hlog : LinearIndependent ℚ (fun i => Real.log (α i)))
    (c : (ι → ℕ) → ℂ) (hc : ∃ m, c m ≠ 0) (L : ℕ)
    (hL : Summable (fun m => ‖c m‖ * (∏ i, α i ^ m i) ^ L)) :
    ∀ᶠ n : ℕ in atTop, (∑' m, (∏ i, α i ^ m i) ^ (q ^ n) • c m) ≠ 0 := by
  obtain ⟨hinj, hfinite⟩ := monomial_weights α hα hlog
  have h := dominant_monomial (fun m : ι → ℕ => ∏ i, α i ^ m i)
    (fun m => Finset.prod_pos fun i _ => pow_pos (hα i).1 _) hinj hfinite c hc hL
  exact (tendsto_pow_atTop_atTop_of_one_lt (show 1 < q from hq)).eventually h

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H2

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2.H2 := by
  intro ι _ q hq β hβ hlog coeff hne L hsum
  have hβR : ∀ i : ι, 0 < (β i : ℝ) ∧ (β i : ℝ) < 1 := fun i => by exact_mod_cast hβ i
  exact OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H2.diagonal_nonvanishing
    q hq (fun i => (β i : ℝ)) hβR hlog coeff hne L hsum
