import OMAStatements.S_mo_326981
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_326981

theorem OMA.solution : type_of% @OMA.S_mo_326981.main := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y h
    funext n
    exact onePointNatEquiv.injective (congrFun h n)
  · intro y
    exact ⟨fun n => onePointNatEquiv.symm (y n),
      funext fun n => onePointNatEquiv.apply_symm_apply (y n)⟩
  · intro h
    have he : Continuous (onePointNatEquiv : OnePoint ℕ → ℕ) :=
      ((continuous_apply 0).comp h).comp (continuous_pi fun _ => continuous_id)
    have hc := isCompact_range he
    rw [Set.range_eq_univ.mpr onePointNatEquiv.surjective] at hc
    exact Set.infinite_univ (isCompact_iff_finite.mp hc)
  · intro X Y hXY hY
    obtain ⟨C, hC, hc⟩ := hY
    exact ⟨C, hXY.trans hC, hc⟩
  · intro U hU
    change ∀ k, ∃ C : ℕ → Set (ℕ → OnePoint ℕ),
      U k ⊆ ⋃ n, C n ∧ ∀ n, Continuous (fun p : C n => pawlikowski p.1) at hU
    choose C hC hc using hU
    refine ⟨fun i => C (Nat.pairEquiv.symm i).1 (Nat.pairEquiv.symm i).2, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hC k hk)
      apply Set.mem_iUnion.mpr
      exact ⟨Nat.pairEquiv (k, n), by simpa only [Equiv.symm_apply_apply] using hn⟩
    · intro i
      exact hc _ _
  · intro X hX
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hX
    refine ⟨fun n => {f n}, ?_, ?_⟩
    · intro x hx
      obtain ⟨n, rfl⟩ := Set.mem_range.mp (hf hx)
      exact Set.mem_iUnion_of_mem n rfl
    · intro n
      convert (continuous_const (y := pawlikowski (f n)) :
        Continuous (fun _ : ({f n} : Set (ℕ → OnePoint ℕ)) => pawlikowski (f n))) using 1
      funext p
      rw [Set.mem_singleton_iff.mp p.property]
