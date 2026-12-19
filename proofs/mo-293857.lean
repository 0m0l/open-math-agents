import OMAStatements.S_mo_293857

open OMA.S_mo_293857 Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_293857.main := by
  refine ⟨{p : BaireSequences × BaireSequences | eventuallyEqualAtAllIndices p.1 p.2},
    ?_, ?_, ?_, ?_⟩
  · change MeasurableSet {p : BaireSequences × BaireSequences | ∃ N, ∀ n, N ≤ n → p.1 n = p.2 n}
    measurability
  · intro x y ⟨N, hN⟩
    ext z
    constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨max N M, fun n hn => ?_⟩ <;>
      have h := hN n (le_of_max_le_left hn) <;> have k := hM n (le_of_max_le_right hn) <;>
      first | exact h.symm.trans k | exact h.trans k
  · intro h
    obtain ⟨N, hN⟩ := (Set.ext_iff.1 (h (fun _ => 0) (fun _ => 1)) (fun _ => 0)).1 ⟨0, fun _ _ => rfl⟩
    exact Nat.one_ne_zero (hN N le_rfl)
  · intro S hS
    have hcount : S.Countable := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      have hsub : S ⊆ ⋃ N : ℕ, {y : BaireSequences | ∀ n, N ≤ n → x₀ n = y n} :=
        fun y hy => mem_iUnion.2 ((Set.ext_iff.1 (hS y hy x₀ hx₀) y).1 ⟨0, fun _ _ => rfl⟩)
      refine (countable_iUnion fun N => ?_).mono hsub
      rw [← countable_coe_iff]
      refine Function.Injective.countable
        (f := fun (y : {y : BaireSequences | ∀ n, N ≤ n → x₀ n = y n}) (i : Fin N) => y.1 i)
        fun a b h => ?_
      ext n
      by_cases hn : n < N
      · exact congrFun h ⟨n, hn⟩
      rw [← a.2 n (by omega), ← b.2 n (by omega)]
    refine ⟨?_, fun μ _ => hcount.measure_zero μ⟩
    rw [← biUnion_of_singleton S]
    refine isMeagre_biUnion hcount fun x _ => IsNowhereDense.isMeagre ?_
    rw [IsNowhereDense, isClosed_singleton.closure_eq, eq_empty_iff_forall_notMem]
    intro y hy
    obtain rfl := mem_singleton_iff.1 (interior_subset hy)
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 isOpen_interior _ hy
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset I
    have := hsub (show Function.update y m (y m + 1) ∈ (I : Set ℕ).pi u from fun i hi => by
      rw [Function.update_of_ne (by rintro rfl; exact hm hi)]; exact (hu i hi).2)
    simpa using congrFun (mem_singleton_iff.1 (interior_subset this)) m
