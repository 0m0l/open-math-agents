import OMAStatements.S_mo_263670
import Mathlib

open Filter Topology Finset

theorem OMA.S_mo_263670.split (n : ℕ) (u : Fin (n + 1) → ℝ) (M h : ℝ) (hh : h ≠ 0) :
    h * Real.log (∑ j, Real.exp (u j / h)) =
      M + h * Real.log (∑ j, Real.exp ((u j - M) / h)) := by
  have hs : ∑ j, Real.exp (u j / h) = Real.exp (M / h) * ∑ j, Real.exp ((u j - M) / h) := by
    rw [Finset.mul_sum]
    congr 1; ext j
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hpos : 0 < ∑ j, Real.exp ((u j - M) / h) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  rw [hs, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  field_simp

theorem OMA.S_mo_263670.bounds (n : ℕ) (u : Fin (n + 1) → ℝ) (M h : ℝ) (j0 : Fin (n + 1))
    (hj0 : u j0 = M) (hle : ∀ j, (u j - M) / h ≤ 0) :
    0 ≤ Real.log (∑ j, Real.exp ((u j - M) / h)) ∧
      Real.log (∑ j, Real.exp ((u j - M) / h)) ≤ Real.log (n + 1) := by
  have h1 : 1 ≤ ∑ j, Real.exp ((u j - M) / h) := by
    have := Finset.single_le_sum (f := fun j => Real.exp ((u j - M) / h))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
    simp only [hj0, sub_self, zero_div, Real.exp_zero] at this
    exact this
  have h2 : ∑ j, Real.exp ((u j - M) / h) ≤ n + 1 := by
    calc ∑ j, Real.exp ((u j - M) / h) ≤ ∑ _j : Fin (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => Real.exp_le_one_iff.mpr (hle j))
      _ = n + 1 := by simp
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩

open OMA.S_mo_263670 in
theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  set M := univ.sup' univ_nonempty u with hM
  set m := univ.inf' univ_nonempty u with hm
  obtain ⟨jM, -, hjM⟩ := Finset.exists_mem_eq_sup' univ_nonempty u
  obtain ⟨jm, -, hjm⟩ := Finset.exists_mem_eq_inf' univ_nonempty u
  have hleM : ∀ j, u j ≤ M := fun j => Finset.le_sup' u (Finset.mem_univ j)
  have hgem : ∀ j, m ≤ u j := fun j => Finset.inf'_le u (Finset.mem_univ j)
  refine ⟨fun h hh => split n u M h hh.ne', fun h hh => split n u m h hh.ne, ?_, ?_⟩
  · have hc : Tendsto (fun h : ℝ => M + h * Real.log (n + 1)) (𝓝[>] 0) (𝓝 M) := by
      have : Tendsto (fun h : ℝ => M + h * Real.log (n + 1)) (𝓝 0) (𝓝 (M + 0 * Real.log (n + 1))) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh : (0:ℝ) < h := hh
      rw [split n u M h hh.ne']
      have := (bounds n u M h jM hjM.symm (fun j => div_nonpos_of_nonpos_of_nonneg
        (by linarith [hleM j]) hh.le)).1
      nlinarith
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh : (0:ℝ) < h := hh
      rw [split n u M h hh.ne']
      have := (bounds n u M h jM hjM.symm (fun j => div_nonpos_of_nonpos_of_nonneg
        (by linarith [hleM j]) hh.le)).2
      nlinarith
  · have hc : Tendsto (fun h : ℝ => m + h * Real.log (n + 1)) (𝓝[<] 0) (𝓝 m) := by
      have : Tendsto (fun h : ℝ => m + h * Real.log (n + 1)) (𝓝 0) (𝓝 (m + 0 * Real.log (n + 1))) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh : h < (0:ℝ) := hh
      rw [split n u m h hh.ne]
      have := (bounds n u m h jm hjm.symm (fun j => div_nonpos_of_nonneg_of_nonpos
        (by linarith [hgem j]) hh.le)).2
      nlinarith
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh : h < (0:ℝ) := hh
      rw [split n u m h hh.ne]
      have := (bounds n u m h jm hjm.symm (fun j => div_nonpos_of_nonneg_of_nonpos
        (by linarith [hgem j]) hh.le)).1
      nlinarith
