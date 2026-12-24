import OMAStatements.S_mo_417847
import Mathlib

open scoped Topology
open OMA.S_mo_417847

private theorem key {m n : ℕ} {z : ℂ} (hz : z ∈ strip m) : z ∈ strip n ↔ n = m := by
  refine ⟨fun h => ?_, by rintro rfl; exact hz⟩
  simp only [strip, Set.mem_preimage, Set.mem_Ioo] at h hz
  have : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < m + 1)
  have : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < n + 1)
  omega

private theorem sum_strip {t : ℂ} (d : ℕ → ℂ) {m : ℕ} {z : ℂ} (hz : z ∈ strip m) :
    (∑' n, d n * system t n z) = d m * amplitude t m := by
  rw [tsum_eq_single m] <;> simp +contextual [system, key hz]

private theorem solving_iff (t : ℂ) (d : ℕ → ℂ) : solves t d ↔ ∀ n, d n * amplitude t n = 0 := by
  refine ⟨fun h n => ?_, fun h z hz => ?_⟩
  · have hc : (n : ℂ) ∈ strip n := by norm_num [strip]
    rw [← sum_strip d hc]; exact h _ (Set.mem_iUnion.2 ⟨n, hc⟩)
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
    rw [sum_strip d hn, h]

theorem OMA.solution : type_of% @OMA.S_mo_417847.main := by
  refine ⟨isOpen_iUnion fun n => isOpen_Ioo.preimage Complex.continuous_re, fun t ht => ⟨fun n z hz => ?_,
    fun n z => ?_⟩, fun t d z hz => ?_, fun d => ?_, fun ε hε => ?_⟩
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
    refine ((differentiableAt_const (system t n z)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hm] with w hw
    simp [system, key hm, key (show w ∈ strip m from hw)]
  · simp only [system, amplitude]; split_ifs <;> simp_all [norm_pow]
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
    exact summable_of_ne_finset_zero (s := {m}) (by simp +contextual [system, key hm])
  · rw [solving_iff]; refine forall_congr' fun n => ?_; by_cases n = 0 <;> simp [amplitude, *]
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / ε).trans hm
    have hm' : 0 < m := by exact_mod_cast hm0
    have hs := (one_div_lt hm0 hε).2 hm
    refine ⟨m, hm', ?_, fun n z => ?_, fun d => ?_⟩
    · simpa using inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hm')
    · simp only [system, amplitude]; split_ifs <;> simp_all
    · rw [solving_iff]
      refine ⟨fun h => funext fun n => (mul_eq_zero.1 (h n)).resolve_right ?_, by rintro rfl; simp⟩
      simp only [amplitude]; split_ifs <;> simp; omega
