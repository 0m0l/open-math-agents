import OMAStatements.S_mo_5181
import Mathlib

namespace OMA.W243

noncomputable def wt (s t : ℝ) : ℝ := if s < t then 1 / (t - s) else 0

noncomputable def qF (F : Finset ℝ) (x : ℝ →₀ ℝ) : ℝ :=
  ∑ s ∈ F, ∑ t ∈ F, x s * x t * wt s t

noncomputable def q (x : ℝ →₀ ℝ) : ℝ := qF x.support x

theorem q_eq (x : ℝ →₀ ℝ) (F : Finset ℝ) (hF : x.support ⊆ F) : q x = qF F x := by
  unfold q qF
  rw [Finset.sum_subset hF]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_subset hF]
    intro t _ ht
    simp [Finsupp.notMem_support_iff.mp ht]
  · intro s _ hs
    simp [Finsupp.notMem_support_iff.mp hs]

theorem LF (c : ℝ → (ℝ →₀ ℝ))
    (hc : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, Continuous fun t => ψ (c t)) (t0 : ℝ) :
    ∃ F : Finset ℝ, ∃ n : ℕ, ∀ t, |t - t0| < 1 / ((n : ℝ) + 1) → (c t).support ⊆ F := by
  by_contra hcon
  push Not at hcon
  choose g hg1 hg2 using hcon
  let Fs : ℕ → Finset ℝ := fun n => Nat.rec ∅ (fun n F => F ∪ (c (g F n)).support) n
  have Fsucc : ∀ n, Fs (n + 1) = Fs n ∪ (c (g (Fs n) n)).support := fun n => rfl
  let x : ℕ → (ℝ →₀ ℝ) := fun n => c (g (Fs n) n)
  have hs : ∀ n, ∃ s, s ∈ (x n).support ∧ s ∉ Fs n :=
    fun n => Finset.not_subset.mp (hg2 (Fs n) n)
  choose s hs1 hs2 using hs
  have hmono : Monotone Fs :=
    monotone_nat_of_le_succ (fun n => by rw [Fsucc]; exact Finset.subset_union_left)
  have hsupp : ∀ i m, i < m → x i (s m) = 0 := by
    intro i m him
    by_contra h
    apply hs2 m
    apply hmono (Nat.succ_le_of_lt him)
    rw [Fsucc]
    apply Finset.mem_union_right
    exact Finsupp.mem_support_iff.mpr h
  have hli : LinearIndependent ℝ x := by
    rw [linearIndependent_iff']
    intro S gc hsum
    by_contra hne
    push Not at hne
    have hS' : (S.filter (fun i => gc i ≠ 0)).Nonempty := by
      obtain ⟨i, hi, hgi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    set m := (S.filter (fun i => gc i ≠ 0)).max' hS' with hmdef
    have hm := Finset.mem_filter.mp ((S.filter (fun i => gc i ≠ 0)).max'_mem hS')
    have hev := DFunLike.congr_fun hsum (s m)
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m] at hev
    · simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply,
        mul_eq_zero] at hev
      rcases hev with h | h
      · exact hm.2 h
      · exact (Finsupp.mem_support_iff.mp (hs1 m)) h
    · intro i hi him
      rcases lt_or_gt_of_ne him with h | h
      · simp [hsupp i m h]
      · have : gc i = 0 := by
          by_contra hg
          exact absurd ((S.filter (fun i => gc i ≠ 0)).le_max' i
            (Finset.mem_filter.mpr ⟨hi, hg⟩)) (not_le.mpr h)
        simp [this]
    · intro h; exact absurd hm.1 h
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℝ (fun n : ℕ => (n : ℝ))).comp hli.repr)
  have hval : ∀ n, ψ (x n) = n := by
    intro n
    have h1 := LinearMap.congr_fun hψ ⟨x n, Submodule.subset_span (Set.mem_range_self n)⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h1
    rw [h1, hli.repr_eq_single n _ rfl]
    simp
  have htend : Filter.Tendsto (fun n => g (Fs n) n) Filter.atTop (nhds t0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]
    exact (hg1 (Fs n) n).le
  have h2 := ((hc ψ).tendsto t0).comp htend
  have h3 : ((fun t => ψ (c t)) ∘ fun n => g (Fs n) n) = fun n : ℕ => (n : ℝ) := by
    funext n; exact hval n
  rw [h3] at h2
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ h2

open scoped ContDiff in
theorem smooth_q (c : ℝ → (ℝ →₀ ℝ))
    (hc : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t : ℝ => ψ (c t)) :
    ContDiff ℝ ∞ fun t : ℝ => q (c t) := by
  rw [contDiff_iff_contDiffAt]
  intro t0
  obtain ⟨F, n, hF⟩ := LF c (fun ψ => (hc ψ).continuous) t0
  have hsm : ContDiff ℝ ∞ (fun t => qF F (c t)) := by
    unfold qF
    apply ContDiff.sum
    intro s _
    apply ContDiff.sum
    intro t _
    have h1 : ContDiff ℝ ∞ (fun τ => c τ s) := hc (Finsupp.lapply s)
    have h2 : ContDiff ℝ ∞ (fun τ => c τ t) := hc (Finsupp.lapply t)
    exact (h1.mul h2).mul contDiff_const
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds t0 hpos] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  exact q_eq _ F (hF t ht)

theorem big (p : Seminorm ℝ (ℝ →₀ ℝ)) (M : ℕ) (s t : ℝ) (hst : s < t)
    (hs : p (Finsupp.single s 1) ≤ M) (ht : p (Finsupp.single t 1) ≤ M)
    (hfl : ⌊s * (2 * (M:ℝ) + 1) ^ 2⌋ = ⌊t * (2 * (M:ℝ) + 1) ^ 2⌋) :
    ∃ y : ℝ →₀ ℝ, p y < 1 ∧ 1 < q y := by
  set L : ℝ := 2 * (M:ℝ) + 1 with hL
  have hL1 : 1 ≤ L := by have : (0:ℝ) ≤ M := Nat.cast_nonneg M; linarith
  have hL0 : 0 < L := by linarith
  refine ⟨Finsupp.single s (1 / L) + Finsupp.single t (1 / L), ?_, ?_⟩
  · have e1 : ∀ u : ℝ, Finsupp.single u (1 / L) = (1 / L) • (Finsupp.single u (1:ℝ)) := by
      intro u; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hn : ‖(1 / L)‖ = 1 / L := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc p (Finsupp.single s (1 / L) + Finsupp.single t (1 / L))
        ≤ p (Finsupp.single s (1 / L)) + p (Finsupp.single t (1 / L)) := map_add_le_add p _ _
      _ = 1 / L * p (Finsupp.single s 1) + 1 / L * p (Finsupp.single t 1) := by
          rw [e1 s, e1 t, map_smul_eq_mul, map_smul_eq_mul, hn]
      _ ≤ 1 / L * M + 1 / L * M := by gcongr
      _ < 1 := by
          rw [← mul_add, one_div, inv_mul_lt_iff₀ hL0]; linarith
  · have hne : s ≠ t := hst.ne
    have hsub : (Finsupp.single s (1 / L) + Finsupp.single t (1 / L)).support ⊆ {s, t} := by
      intro u hu
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      apply Finsupp.mem_support_iff.mp hu
      simp [Ne.symm hmem.1, Ne.symm hmem.2]
    rw [q_eq _ _ hsub]
    unfold qF
    rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    have w1 : wt s s = 0 := by simp [wt]
    have w2 : wt t t = 0 := by simp [wt]
    have w3 : wt t s = 0 := by simp [wt, not_lt.mpr hst.le]
    have w4 : wt s t = 1 / (t - s) := by simp [wt, hst]
    rw [w1, w2, w3, w4]
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_true, if_neg hne, if_neg (Ne.symm hne),
      mul_zero, add_zero, zero_add]
    have h1 := Int.floor_le (s * L ^ 2)
    have h2 := Int.lt_floor_add_one (t * L ^ 2)
    rw [← hfl] at h2
    have h3 : (t - s) * L ^ 2 < 1 := by nlinarith
    have hts : 0 < t - s := by linarith
    rw [show 1 / L * (1 / L) * (1 / (t - s)) = 1 / ((t - s) * L ^ 2) by field_simp]
    rw [lt_div_iff₀ (by positivity)]
    linarith

end OMA.W243

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5181.main) := by
  intro h
  obtain ⟨p, hp⟩ := h OMA.W243.q OMA.W243.smooth_q 0 1 one_pos
  have hq0 : OMA.W243.q 0 = 0 := by simp [OMA.W243.q, OMA.W243.qF]
  suffices hex : ∃ y : ℝ →₀ ℝ, p y < 1 ∧ 1 < OMA.W243.q y by
    obtain ⟨y, hy1, hy2⟩ := hex
    have := hp y (by simpa using hy1)
    rw [hq0, sub_zero, abs_lt] at this
    linarith [this.2]
  by_contra hno
  have hcount : (Set.univ : Set ℝ).Countable := by
    have hcov : (Set.univ : Set ℝ) = ⋃ (mk : ℕ × ℤ),
        {s : ℝ | p (Finsupp.single s 1) ≤ mk.1 ∧ ⌊s * (2 * (mk.1:ℝ) + 1) ^ 2⌋ = mk.2} := by
      symm
      rw [Set.eq_univ_iff_forall]
      intro s
      obtain ⟨M, hM⟩ := exists_nat_ge (p (Finsupp.single s 1))
      exact Set.mem_iUnion.mpr ⟨(M, ⌊s * (2 * (M:ℝ) + 1) ^ 2⌋), hM, rfl⟩
    rw [hcov]
    apply Set.countable_iUnion
    intro mk
    apply Set.Subsingleton.countable
    intro s hs t ht
    by_contra hne
    apply hno
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact OMA.W243.big p mk.1 s t hlt hs.1 ht.1 (hs.2.trans ht.2.symm)
    · exact OMA.W243.big p mk.1 t s hlt ht.1 hs.1 (ht.2.trans hs.2.symm)
  exact Set.not_countable_univ hcount
