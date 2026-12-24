import OMAStatements.S_mo_180771
import Mathlib.Topology.Closure
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_180771

private lemma isClosed_and_empty_interior_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAc : IsClosed A) (hAi : interior A = ∅) (hBc : IsClosed B) (hBi : interior B = ∅) :
    IsClosed (A ∪ B) ∧ interior (A ∪ B) = ∅ := by
  refine ⟨hAc.union hBc, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hopen : IsOpen (interior (A ∪ B) \ A) := isOpen_interior.sdiff hAc
  have hsubB : interior (A ∪ B) \ A ⊆ B := by
    intro y ⟨hy1, hy2⟩
    rcases interior_subset hy1 with hyA | hyB
    · exact absurd hyA hy2
    · exact hyB
  have hempty : interior (A ∪ B) \ A = ∅ := by
    have hsub : interior (A ∪ B) \ A ⊆ interior B := interior_maximal hsubB hopen
    rw [hBi] at hsub
    exact Set.subset_empty_iff.mp hsub
  have hsubA : interior (A ∪ B) ⊆ A := Set.diff_eq_empty.mp hempty
  have hsub_intA : interior (A ∪ B) ⊆ interior A := interior_maximal hsubA isOpen_interior
  rw [hAi] at hsub_intA
  exact hsub_intA hx

end OMA.P_mo_180771

theorem OMA.solution : type_of% @OMA.S_mo_180771.main := by
  constructor
  · intro X G _ hne _ _ _ hfix
    classical
    let s : Finset G := Finset.univ.filter (· ≠ 1)
    have hunion : ∀ t : Finset G, (∀ g ∈ t, g ≠ 1) →
        IsClosed (⋃ g ∈ t, {x : X | g • x = x}) ∧ interior (⋃ g ∈ t, {x : X | g • x = x}) = ∅ := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        simp
      | insert a t ha ih =>
        intro hmem
        have ha1 : a ≠ 1 := hmem a (Finset.mem_insert_self a t)
        have ht1 : ∀ g ∈ t, g ≠ 1 := fun g hg => hmem g (Finset.mem_insert_of_mem hg)
        have h1 := hfix a ha1
        have h2 := ih ht1
        have hrew : (⋃ g ∈ insert a t, {x : X | g • x = x}) =
            {x : X | a • x = x} ∪ (⋃ g ∈ t, {x : X | g • x = x}) := by
          ext x; simp
        rw [hrew]
        exact OMA.P_mo_180771.isClosed_and_empty_interior_union h1.1 h1.2 h2.1 h2.2
    have hs := hunion s (fun g hg => (Finset.mem_filter.mp hg).2)
    have hnot_univ : (⋃ g ∈ s, {x : X | g • x = x}) ≠ Set.univ := by
      intro heq
      have hint := hs.2
      rw [heq, interior_univ] at hint
      rcases hne with ⟨x₀⟩
      have : x₀ ∈ (∅ : Set X) := by rw [← hint]; trivial
      exact this
    have hex : ∃ x : X, x ∉ ⋃ g ∈ s, {x : X | g • x = x} := by
      by_contra hall
      push_neg at hall
      apply hnot_univ
      ext x
      simp [hall x]
    rcases hex with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro g₁ g₂ hEq
    by_contra hne_g
    have hne1 : g₂⁻¹ * g₁ ≠ 1 := by
      intro h1
      apply hne_g
      have := congr_arg (g₂ * ·) h1
      simpa [mul_assoc] using this
    have hfixed : (g₂⁻¹ * g₁) • x = x := by
      dsimp only at hEq
      rw [mul_smul, hEq, inv_smul_smul]
    have hmem : x ∈ ⋃ g ∈ s, {x : X | g • x = x} := by
      refine Set.mem_iUnion.mpr ⟨g₂⁻¹ * g₁, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩, hfixed⟩⟩
    exact hx hmem
  · intro N
    refine ⟨?_, ?_, ?_⟩
    · intro σ x
      exact Fintype.sum_equiv σ⁻¹ (fun i => x (σ⁻¹ i)) x fun _ => rfl
    · intro σ x y
      exact Fintype.sum_equiv σ⁻¹ (fun i => x (σ⁻¹ i) * y (σ⁻¹ i)) (fun i => x i * y i) fun _ => rfl
    · dsimp only
      let x₀ : Fin N → ℝ := fun i => (i.1 : ℝ) - ((N : ℝ) - 1) / 2
      constructor
      · have hrev : ∑ i : Fin N, x₀ (Fin.rev i) = ∑ i : Fin N, x₀ i :=
          Fintype.sum_equiv Fin.revPerm (fun i => x₀ (Fin.rev i)) x₀ fun _ => rfl
        have hpair : ∀ i : Fin N, x₀ i + x₀ (Fin.rev i) = 0 := by
          intro i
          dsimp only [x₀]
          have hval : ((Fin.rev i).1 : ℝ) = (N : ℝ) - 1 - (i.1 : ℝ) := by
            have hnat : (Fin.rev i).1 + i.1 + 1 = N := by
              simp [Fin.val_rev]
              omega
            have hcast : ((Fin.rev i).1 : ℝ) + (i.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hnat
            linarith
          rw [hval]
          linarith
        have h2sum : (∑ i : Fin N, x₀ i) + (∑ i : Fin N, x₀ i) = 0 := by
          calc (∑ i : Fin N, x₀ i) + (∑ i : Fin N, x₀ i)
              = (∑ i : Fin N, x₀ i) + (∑ i : Fin N, x₀ (Fin.rev i)) := by rw [hrev]
            _ = ∑ i : Fin N, (x₀ i + x₀ (Fin.rev i)) := (Finset.sum_add_distrib).symm
            _ = ∑ _ : Fin N, (0 : ℝ) := Finset.sum_congr rfl fun i _ => hpair i
            _ = 0 := Finset.sum_const_zero
        linarith
      · intro σ τ hEq
        have hinv : σ⁻¹ = τ⁻¹ := by
          ext i
          have hi := congr_fun hEq i
          dsimp only [x₀] at hi
          have hcast : ((σ⁻¹ i).1 : ℝ) = ((τ⁻¹ i).1 : ℝ) := by linarith
          exact Nat.cast_injective hcast
        exact inv_injective hinv
