import OMAReductions.R_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter_R1
import Mathlib.Order.Filter.Cofinite

-- Problem: opg-several-ways-to-apply-a-multivalued-multiargument-function-to-a-family-of-filter (statement written in this run, statements/opg-several-ways-to-apply-a-multivalued-multiargument-function-to-a-family-of-filter.lean)
-- Credit: @julianibarz

open Filter
open OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter

namespace FilterApplicationWitnesses

private theorem relImage_eq {α : Type*} (S : Set α) :
    relImage (fun x y : α => x = y) S = S := by
  ext y
  simp [relImage]

private theorem applyFuncoid_eq {α : Type*} (F : Filter α) :
    applyFuncoid (fun x y : α => x = y) F = F := by
  simp only [applyFuncoid, relImage_eq]
  apply le_antisymm
  · intro S hS
    exact mem_iInf_of_mem S (mem_iInf_of_mem hS (mem_principal_self S))
  · exact le_iInf fun S => le_iInf fun hS => le_principal_iff.2 hS

private theorem mem_item3_of_mem_up {ι : Type*} {U : ι → Type*}
    {X : ∀ i, Filter (U i)} {S : Set (∀ i, U i)} (hS : S ∈ upFCDStaroidProd X) :
    S ∈ item3 (fun x y => x = y) X := by
  simp only [item3, relImage_eq]
  exact mem_iInf_of_mem S (mem_iInf_of_mem hS (mem_principal_self S))

private def pointFilters : ℕ → Filter Bool := fun _ => pure false

private def zeroSequence : ℕ → Bool := fun _ => false

private theorem zero_mem_box : {zeroSequence} ∈
    reloidalProd (U := fun _ => Bool) pointFilters := by
  have hA : ∀ i, ({false} : Set Bool) ∈ pointFilters i :=
    fun _ => mem_pure.2 rfl
  refine mem_iInf_of_mem (fun _ => ({false} : Set Bool)) (mem_iInf_of_mem hA ?_)
  apply mem_principal.2
  intro x hx
  apply Set.mem_singleton_iff.2
  funext i
  exact Set.mem_singleton_iff.1 (hx i (Set.mem_univ i))

private theorem zero_mem_up : {zeroSequence} ∈
    upFCDStaroidProd (U := fun _ => Bool) pointFilters := by
  intro L hL A hA
  refine ⟨zeroSequence, ?_, Set.mem_singleton _⟩
  intro i _
  have hzero : ({false} : Set Bool) ∈ pointFilters i ⊓ L i :=
    mem_inf_of_left (mem_pure.2 rfl)
  obtain ⟨b, hb, hbA⟩ :=
    (hL i).nonempty_of_mem (inter_mem hzero (mem_inf_of_right (hA i)))
  change false ∈ A i
  exact (Set.mem_singleton_iff.1 hb) ▸ hbA

private def spike (n i : ℕ) : Bool := decide (i = n)

private theorem zero_notMem_starred : {zeroSequence} ∉
    starredReloidalProd (U := fun _ => Bool) pointFilters := by
  classical
  have hspike : map spike cofinite ≤ starredReloidalProd (U := fun _ => Bool) pointFilters := by
    unfold starredReloidalProd
    refine le_iInf fun m => le_iInf fun A => le_iInf fun hA => le_principal_iff.2 ?_
    apply mem_map.2
    refine mem_of_superset (m.finite_toSet.compl_mem_cofinite) ?_
    intro n hn i hi
    have hne : i ≠ n := fun h => hn (h ▸ hi)
    simpa [spike, hne] using (mem_pure.1 (hA i hi))
  intro h
  have hpre := mem_map.1 (hspike h)
  obtain ⟨n, hn⟩ := nonempty_of_mem hpre
  have heq : spike n = zeroSequence := Set.mem_singleton_iff.1 hn
  have hbad := congrFun heq n
  simp [spike, zeroSequence] at hbad

private def cofiniteFilters : Bool → Filter ℕ := fun _ => cofinite

private def offDiagonal : Set (Bool → ℕ) := {x | x false ≠ x true}

private theorem offDiagonal_mem_up : offDiagonal ∈
    upFCDStaroidProd (U := fun _ => ℕ) cofiniteFilters := by
  intro L hL A hA
  have hInf (i : Bool) : (A i).Infinite :=
    cofinite_inf_principal_neBot_iff.1
      ((hL i).mono (inf_le_inf_left _ (le_principal_iff.2 (hA i))))
  obtain ⟨a, ha⟩ := (hInf false).nonempty
  obtain ⟨b, hb, hne⟩ := (hInf true).exists_notMem_finite (Set.finite_singleton a)
  refine ⟨fun i => if i then b else a, ?_, ?_⟩
  · intro i _
    cases i
    · exact ha
    · exact hb
  · exact (fun h => hne (Set.mem_singleton_iff.2 h.symm))

private theorem offDiagonal_notMem_box : offDiagonal ∉
    reloidalProd (U := fun _ => ℕ) cofiniteFilters := by
  let diagonal (n : ℕ) : Bool → ℕ := fun _ => n
  have hdiag : map diagonal cofinite ≤ reloidalProd (U := fun _ => ℕ) cofiniteFilters := by
    unfold reloidalProd
    refine le_iInf fun A => le_iInf fun hA => le_principal_iff.2 (mem_map.2 ?_)
    refine mem_of_superset (inter_mem (hA false) (hA true)) ?_
    intro n hn i _
    cases i
    · exact hn.1
    · exact hn.2
  intro h
  obtain ⟨_, hn⟩ := nonempty_of_mem (mem_map.1 (hdiag h))
  exact hn rfl

end FilterApplicationWitnesses

open FilterApplicationWitnesses

theorem vend_root_main : type_of% @OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := h ℕ (fun _ => Bool) (ℕ → Bool) (fun x y => x = y) pointFilters
    simp only [item1, item2, applyFuncoid_eq] at he
    exact zero_notMem_starred (he ▸ zero_mem_box)
  · intro h
    have he := h Bool (fun _ => ℕ) (Bool → ℕ) (fun x y => x = y) cofiniteFilters
    simp only [item1, applyFuncoid_eq] at he
    exact offDiagonal_notMem_box (he.symm ▸ mem_item3_of_mem_up offDiagonal_mem_up)
  · intro h
    have he := h ℕ (fun _ => Bool) (ℕ → Bool) (fun x y => x = y) pointFilters
    simp only [item2, applyFuncoid_eq] at he
    exact zero_notMem_starred (he.symm ▸ mem_item3_of_mem_up zero_mem_up)

-- Step H1 of the merged reduction reductions/opg-several-ways-to-apply-a-multivalued-multiargument-function-to-a-family-of-filter.R1.lean: conjunct 1 of 3 of the
-- root statement; the vendored root above proves the whole conjunction.
theorem OMA.solution : OMA.R_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter_R1.H1 := by
  unfold OMA.R_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter_R1.H1
  exact vend_root_main.1
