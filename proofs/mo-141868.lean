import OMAStatements.S_mo_141868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hdv
    dsimp only
    have hp : (fun t => (push t).symm (push t (v t))) = v :=
      funext fun t => Equiv.symm_apply_apply _ _
    rw [hp]
    refine ⟨hv, ?_⟩
    rw [show deriv v = dv from funext fun t => (hv t).deriv]
    exact hdv
  · intro X E _ _ D V u v du dv huv hD hu hv hcont
    have key : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
      intro t x
      have h1 : HasDerivAt (fun s => u (s, D s x)) (du t x (1, V t x)) t := by
        exact (hu t x).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hD t x))
      have h2 : (fun s => u (s, D s x)) = fun s => v s x := funext fun s => huv s x
      rw [h2] at h1
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact h1.unique (hv t x)
    refine ⟨key, fun x => ?_⟩
    simp_rw [key]
    exact hcont x
  · intro d w hd0 hdw hnc
    dsimp only
    refine ⟨fun x => by simp [hd0], fun t x => by ring, fun t x => ?_, fun t x => ?_,
      fun t x => ?_, ?_, ?_⟩
    · simpa using (hdw t).const_add x
    · simpa using (hdw t).const_sub x
    · simpa using (hasDerivAt_id x).sub_const (d t)
    · intro h
      apply hnc
      convert h.neg using 1
      funext t
      simp
    · simp only [neg_add_cancel]
      exact continuous_const
