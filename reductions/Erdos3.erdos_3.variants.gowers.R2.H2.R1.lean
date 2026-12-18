import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2
import Mathlib

/-!
# Reduction of the Gowers integer core `Erdos3.erdos_3.variants.gowers.R2.H2`

The step asks, for every `k ≥ 3`, for naturals `j ≥ 1`, `C`, `N₀` with
`r k N ^ j * log₂ log₂ N ≤ C ^ j * N ^ j` for `N ≥ N₀` (`log₂ = Nat.log 2`), the integer
core behind the Gowers bound `r_k(N) ≪ N (log log N)^(-c)` for `k ≥ 3`.

Both hypotheses are inputs the merged reduction
`reductions/Erdos3.erdos_3.variants.gowers.R1.lean` already conditions the real bound on,
restated here so that this branch closes on published/merged material alone:

* `H1` is the Leng–Sah–Sawhney upper bound (Thm of arXiv:2402.17995; the same statement is
  `H1` of the R1 reduction and the catalogued variant `Erdos3.erdos_3.variants.leng_sah_sawhney`):
  for every length `l ≥ 5` there is `c > 0` with `r_l(N) = O(N * exp(-(log log N)^c))`.
* `H2` is monotonicity of the progression-free density in the progression length, as the
  already-merged step `proofs/Erdos3.erdos_3.variants.gowers.R1.H2.lean` states it:
  truncating a progression gives `r k N ≤ r l N` for `2 ≤ k ≤ l`.

Proof of `main`: take `l = max 5 k`, unwrap the `O` to a constant `K ≥ 0`, and use `j = 1`,
`C = ⌈K⌉₊`. Monotonicity gives `r k N ≤ r l N`; the binary-log count satisfies
`log₂ log₂ N ≤ 2 log log N + 1` for `N ≥ 3` (since `2 ^ log₂ log₂ N ≤ log₂ N ≤ log N / log 2`
and `log 2 ≥ 1/2`), and `2 t + 1 ≤ exp(t^c)` eventually because `log t + log 4 = o(t^c)`
(`log = o[atTop] rpow c`), so `r k N * log₂ log₂ N ≤ K * N` once `N` is past the three
thresholds. No proof is inlined: only the two hypothesis statements and Mathlib.
-/
namespace OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1

open Erdos3 Asymptotics Filter Real Topology

/-- The Leng–Sah–Sawhney upper bound for `r l N`, `l ≥ 5` (Thm of arXiv:2402.17995), as
`H1` of the R1 reduction. -/
def H1 : Prop := ∀ l : ℕ, 5 ≤ l → ∃ c > (0 : ℝ),
  (fun N ↦ (r l N : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) * exp (-(log (log N) ^ c))

/-- Monotonicity of the progression-free density in the length: `r k N ≤ r l N` for
`2 ≤ k ≤ l`, as in the merged step `proofs/Erdos3.erdos_3.variants.gowers.R1.H2.lean`. -/
def H2 : Prop := ∀ k l N : ℕ, 2 ≤ k → k ≤ l → r k N ≤ r l N

/-- `Nat.log 2 N ≤ log N / log 2` for `N ≥ 1`: `2 ^ Nat.log 2 N ≤ N` and `log` is monotone. -/
lemma natLog_two_le (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ log N / log 2 := by
  have h2pos : 0 < log 2 := log_pos (by norm_num)
  have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hgoal : (Nat.log 2 N : ℝ) * log 2 ≤ log N := by
    have := (log_le_log_iff (show (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N from by positivity)
      (show (0 : ℝ) < (N : ℝ) from by exact_mod_cast (show 0 < N by omega))).mpr
      (by exact_mod_cast hpow)
    rwa [log_pow] at this
  exact (le_div_iff₀ h2pos).mpr hgoal

/-- `Nat.log 2 (Nat.log 2 N) ≤ 2 * log (log N) + 1` for `N ≥ 3`: iterate
`natLog_two_le` and use `log 2 ≥ 1/2` and `log N ≥ 1`. -/
lemma loglogNat_le (N : ℕ) (hN : 3 ≤ N) :
    (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ 2 * log (log N) + 1 := by
  have h2pos : 0 < log 2 := log_pos (by norm_num)
  have h2le : (1 : ℝ) ≤ 2 * log 2 := by linarith [log_two_gt_d9]
  have hlogN1 : 1 ≤ log N := by
    have h3 : (1 : ℝ) ≤ log 3 :=
      (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
    exact h3.trans ((log_le_log_iff (by norm_num)
      (show (0 : ℝ) < (N : ℝ) from by exact_mod_cast (show 0 < N by omega))).mpr
      (by exact_mod_cast hN))
  set L := Nat.log 2 N
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ N)
  have hLN : (L : ℝ) ≤ 2 * log N :=
    (natLog_two_le N (by omega)).trans ((div_le_iff₀ h2pos).mpr (by
      nlinarith [h2le, show 0 ≤ log N from le_trans zero_le_one hlogN1]))
  have hM : (Nat.log 2 L : ℝ) ≤ log L / log 2 := natLog_two_le L (by omega)
  calc (Nat.log 2 L : ℝ) ≤ log L / log 2 := hM
    _ ≤ log (2 * log N) / log 2 :=
      (div_le_div_iff₀ h2pos h2pos).mpr
        (mul_le_mul_of_nonneg_right
          ((log_le_log_iff (show (0 : ℝ) < (L : ℝ) from by exact_mod_cast (show 0 < L by omega))
              (show (0 : ℝ) < 2 * log N by linarith [hlogN1])).mpr hLN)
          h2pos.le)
    _ = (log 2 + log (log N)) / log 2 := by
      rw [log_mul (by norm_num) (show log N ≠ 0 from by linarith [hlogN1])]
    _ ≤ 2 * log (log N) + 1 := by
      rw [div_le_iff₀ h2pos]
      nlinarith [h2le, show 0 ≤ log (log N) from log_nonneg hlogN1,
        mul_nonneg (sub_nonneg.mpr h2le) (show 0 ≤ log (log N) from log_nonneg hlogN1)]

/-- A stretched exponential beats any fixed linear growth: `2 t + 1 ≤ exp(t^c)` eventually,
from `log t + log 4 = o(t^c)` (`log = o[atTop] rpow c`). -/
lemma eventually_two_mul_add_one_le_exp_rpow (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, 2 * t + 1 ≤ exp (t ^ c) := by
  have h1 : Tendsto (fun t : ℝ => log t / t ^ c) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero
  have hc2 : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have huc : Tendsto (fun t : ℝ => 2 * (log t / t ^ c)) atTop (𝓝 0) := by
    simpa using hc2.mul h1
  have h2 : Tendsto (fun t : ℝ => (log t + log 4) / t ^ c) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds huc ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
      have hpc : 0 < t ^ c := rpow_pos_of_pos (by linarith) c
      have hlog : log 4 ≤ log t :=
        (log_le_log_iff (by norm_num) (by linarith)).mpr (by linarith)
      have hlog0 : 0 ≤ log t := (log_nonneg (by norm_num)).trans hlog
      have hlog4 : 0 ≤ log 4 := log_nonneg (by norm_num)
      exact div_nonneg (by linarith) hpc.le
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
      have hlog : log 4 ≤ log t :=
        (log_le_log_iff (by norm_num) (by linarith)).mpr (by linarith)
      calc (log t + log 4) / t ^ c ≤ (log t + log t) / t ^ c := by gcongr
        _ = 2 * (log t / t ^ c) := by ring
  have h3 : ∀ᶠ t : ℝ in atTop, (log t + log 4) / t ^ c ≤ 1 :=
    h2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h3, eventually_ge_atTop (4 : ℝ)] with t ht ht4
  have hpc : 0 < t ^ c := rpow_pos_of_pos (by linarith) c
  have hle : log t + log 4 ≤ t ^ c := (div_le_one hpc).mp ht
  calc 2 * t + 1 ≤ 4 * t := by linarith
    _ = exp (log (4 * t)) := (exp_log (by positivity)).symm
    _ ≤ exp (t ^ c) :=
      exp_le_exp.mpr (by rw [log_mul (by norm_num) (show t ≠ 0 from by linarith)]; linarith)

/-- The integer core of the Gowers bound follows from the two published inputs above. -/
theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R2.H2 := by
  intro lss mono
  have key (k : ℕ) (hk : 3 ≤ k) : ∃ j C N₀ : ℕ, 0 < j ∧ ∀ N : ℕ, N₀ ≤ N →
      r k N ^ j * Nat.log 2 (Nat.log 2 N) ≤ C ^ j * N ^ j := by
    obtain ⟨c, hc, hO⟩ := lss (max 5 k) (le_max_left 5 k)
    obtain ⟨K, hK⟩ := isBigO_iff.1 hO
    let K' := max K 0
    have evB : ∀ᶠ N : ℕ in atTop,
        (r (max 5 k) N : ℝ) ≤ K' * ((N : ℝ) * exp (-(log (log N) ^ c))) := by
      filter_upwards [hK] with N hN
      rw [norm_of_nonneg (Nat.cast_nonneg _),
        norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (exp_pos _)))] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))
    have evM : ∀ᶠ N : ℕ in atTop,
        (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ exp (log (log N) ^ c) := by
      have htend : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
        tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hB : ∀ᶠ N : ℕ in atTop,
          (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ 2 * log (log N) + 1 := by
        filter_upwards [eventually_ge_atTop 3] with N hN
        exact loglogNat_le N hN
      filter_upwards [htend.eventually (eventually_two_mul_add_one_le_exp_rpow c hc), hB]
        with N hA hB
      exact hB.trans hA
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 evB
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 evM
    refine ⟨1, Nat.ceil K', max N1 (max N2 3), Nat.zero_lt_one, fun N hN => ?_⟩
    have e1 := hN1 N (by omega)
    have e2 := hN2 N (by omega)
    have e3 : (r k N : ℝ) ≤ (r (max 5 k) N : ℝ) := by
      exact_mod_cast mono k (max 5 k) N (by omega) (le_max_right 5 k)
    have e4 : (r k N : ℝ) * (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ (Nat.ceil K' : ℝ) * (N : ℝ) :=
      calc (r k N : ℝ) * (Nat.log 2 (Nat.log 2 N) : ℝ)
          ≤ (r (max 5 k) N : ℝ) * (Nat.log 2 (Nat.log 2 N) : ℝ) :=
            mul_le_mul_of_nonneg_right e3 (by positivity)
        _ ≤ K' * ((N : ℝ) * exp (-(log (log N) ^ c))) * exp (log (log N) ^ c) :=
            mul_le_mul e1 e2 (by positivity)
              (mul_nonneg (le_max_right K 0)
                (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (exp_pos _))))
        _ = K' * (N : ℝ) * (exp (-(log (log N) ^ c)) * exp (log (log N) ^ c)) := by ring
        _ = K' * (N : ℝ) := by
            rw [show exp (-(log (log N) ^ c)) * exp (log (log N) ^ c) = 1 from
              by rw [← exp_add, show -(log (log N) ^ c) + log (log N) ^ c = 0 from by ring,
                exp_zero]]
            ring
        _ ≤ (Nat.ceil K' : ℝ) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil K') (Nat.cast_nonneg _)
    simp only [pow_one]
    exact_mod_cast e4
  intro k hk
  exact key k hk

end OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1