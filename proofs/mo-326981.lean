import OMAStatements.S_mo_326981
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_326981

theorem OMA.solution : type_of% @OMA.S_mo_326981.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x y hxy
      funext k
      exact onePointNatEquiv.injective (congrFun hxy k)
    · intro y
      refine ⟨fun k => onePointNatEquiv.symm (y k), ?_⟩
      funext k
      exact onePointNatEquiv.apply_symm_apply (y k)
  · intro hcont
    have hf : Continuous onePointNatEquiv := by
      have h1 : Continuous (fun a : OnePoint ℕ => (fun _ : ℕ => a)) :=
        continuous_pi (fun _ => continuous_id)
      have h2 : Continuous (fun y : ℕ → ℕ => y 0) := continuous_apply 0
      exact h2.comp (hcont.comp h1)
    have hopen : IsOpen (onePointNatEquiv ⁻¹' ({0} : Set ℕ)) :=
      (isOpen_discrete _).preimage hf
    have hpre : onePointNatEquiv ⁻¹' ({0} : Set ℕ) =
        ({(OnePoint.infty : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      ext x
      cases x with
      | infty =>
        change onePointNatEquiv Option.none = 0 ↔ OnePoint.infty = OnePoint.infty
        simp [onePointNatEquiv]
      | coe n =>
        change onePointNatEquiv (Option.some n) = 0 ↔ (n : OnePoint ℕ) = OnePoint.infty
        exact ⟨fun h => absurd h (Nat.succ_ne_zero n), fun h => absurd h (OnePoint.coe_ne_infty n)⟩
    rw [hpre, OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)] at hopen
    have huniv : ((OnePoint.some : ℕ → OnePoint ℕ) ⁻¹'
        ({(OnePoint.infty : OnePoint ℕ)} : Set (OnePoint ℕ)))ᶜ = (Set.univ : Set ℕ) := by
      ext n
      simp [OnePoint.coe_ne_infty]
    rw [huniv] at hopen
    have hfin : (Set.univ : Set ℕ).Finite := hopen.2.finite_of_discrete
    exact Set.infinite_univ hfin
  · rintro X Y hXY ⟨C, hcov, hC⟩
    exact ⟨C, hXY.trans hcov, hC⟩
  · intro U hU
    choose C hcov hC using hU
    refine ⟨fun n => C (Nat.unpair n).1 (Nat.unpair n).2, ?_, fun n => hC _ _⟩
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hcov k hk)
    refine Set.mem_iUnion.mpr ⟨Nat.pair k m, ?_⟩
    simpa [Nat.unpair_pair] using hm
  · intro X hX
    rcases X.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => ∅, Set.empty_subset _, fun _ => ?_⟩
      exact continuous_of_discreteTopology
    · obtain ⟨g, rfl⟩ := hX.exists_eq_range hne
      refine ⟨fun n => {g n}, ?_, fun n => continuous_of_discreteTopology⟩
      intro x hx
      obtain ⟨n, rfl⟩ := hx
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_singleton _⟩
