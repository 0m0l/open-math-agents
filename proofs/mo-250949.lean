import OMAStatements.S_mo_250949

namespace OMA.P250949

def cut {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : Fin d → ℝ := fun j => if j.val < n then x j else 0

theorem decomp {d k : ℕ} (R : (Fin d → ℝ) → ℝ) (hR : ContDiff ℝ k R) (h0 : R 0 = 0) :
    ∃ h : (Fin d → ℕ) → (Fin d → ℝ) → ℝ,
      (∀ x, R x = ∑ α ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
          (fun α => ∑ i, α i = k), h α x * ∏ i, x i ^ α i) ∧
      ∀ α ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter
          (fun α => ∑ i, α i = k),
        ContDiff ℝ k (fun x => h α x * ∏ i, x i ^ α i) := by
  classical
  let g : ℕ → (Fin d → ℝ) → ℝ := fun n x => R (cut (n + 1) x) - R (cut n x)
  have key : ∀ α x, (∑ i : Fin d, if α = Pi.single i k then g i x / x i ^ k else 0) *
      ∏ j, x j ^ α j = ∑ i : Fin d, if α = Pi.single i k then g i x else 0 := by
    intro α x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hα
    · subst hα
      by_cases hx : x i = 0
      · have : cut (i.val + 1) x = cut i.val x := by
          funext j
          unfold cut
          split_ifs <;> first | rfl | omega | (cases Fin.ext (by omega : j.val = i.val); simp_all)
        simp [g, this]
      · simp [Pi.single_apply, pow_ite, hx]
    · simp
  refine ⟨fun α x => ∑ i : Fin d, if α = Pi.single i k then g i x / x i ^ k else 0, fun x => ?_, fun α _ => ?_⟩
  · simp_rw [key]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq']
    simp [Pi.single_apply, apply_ite (· ≤ k)]
    rw [Fin.sum_univ_eq_sum_range (fun n => g n x) d, Finset.sum_range_sub (fun n => R (cut n x))]
    unfold cut; simp
    exact (sub_eq_self.2 h0).symm
  · simp_rw [key]
    exact ContDiff.sum fun i _ => by
      split_ifs
      · exact (hR.comp (contDiff_pi.2 fun j => by unfold cut; split_ifs <;> fun_prop)).sub (hR.comp (contDiff_pi.2 fun j => by unfold cut; split_ifs <;> fun_prop))
      · fun_prop

end OMA.P250949

theorem OMA.solution : type_of% @OMA.S_mo_250949.main := by
  intro d k hk f hf c hlo
  have hR : ContDiff ℝ k fun x => f x - ∑ α ∈ (Fintype.piFinset fun _ : Fin d =>
      Finset.range k).filter (fun α => ∑ i, α i ≤ k - 1), c α * ∏ i, x i ^ α i := by fun_prop
  exact OMA.P250949.decomp _ hR (tendsto_nhds_unique (hR.continuous.tendsto 0)
    ((Asymptotics.isLittleO_one_iff ℝ).1 (hlo.trans_isBigO
      (((by fun_prop : Continuous fun x : Fin d → ℝ => ‖x‖ ^ (k - 1)).tendsto 0).isBigO_one ℝ))))
