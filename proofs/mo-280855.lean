import OMAStatements.S_mo_280855
import Mathlib

-- Problem: mo-280855
-- Upstream: https://mathoverflow.net/questions/280855
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_280855
open OMA.S_mo_280855 Submodule
open scoped Classical
variable {I : Type} [Fintype I] (v : I → I → ℂ) (f : (I → ℂ) →ₗ[ℂ] ℂ)

lemma nonzero {j : I} (h : pivot f v = some j) : f (v j) ≠ 0 := by
  unfold pivot at h
  have hj := List.find?_some h
  simpa using hj

lemma step : span ℂ (Set.range (cut v f)) =
    span ℂ (Set.range v) ⊓ LinearMap.ker f := by
  unfold cut
  cases h : pivot f v with
  | none =>
    apply (inf_eq_left.mpr ?_).symm
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    unfold pivot at h
    simpa [LinearMap.mem_ker] using List.find?_eq_none.mp h i (by simp)
  | some j =>
    have hj := nonzero v f h
    have hv : v j ∈ span ℂ (Set.range v) := subset_span (Set.mem_range_self j)
    change span ℂ (Set.range (clearAt f (v j) ∘ v)) = _
    rw [Set.range_comp, ← map_span]
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      constructor
      · exact sub_mem hx (smul_mem _ _ (smul_mem _ _ hv))
      · simp [LinearMap.mem_ker, clearAt, hj]
    · intro x hx
      obtain ⟨hx, hk⟩ := hx
      exact mem_map.mpr ⟨x, hx, by simp [clearAt, LinearMap.mem_ker.mp hk]⟩

lemma fold (l : List ((I → ℂ) →ₗ[ℂ] ℂ)) (x : I → ℂ) :
    x ∈ span ℂ (Set.range (l.foldl cut v)) ↔
      x ∈ span ℂ (Set.range v) ∧ ∀ g ∈ l, g x = 0 := by
  induction l generalizing v with
  | nil => simp
  | cons g l ih =>
    simp only [List.foldl_cons, ih, step, mem_inf, LinearMap.mem_ker, List.mem_cons]
    grind

lemma basis (l : List I) (sep : ∀ x ∈ span ℂ (Set.range v),
    (∀ i ∈ l, x i = 0) → x = 0) :
    LinearIndepOn ℂ id (collect l v : Set (I → ℂ)) ∧
    span ℂ (collect l v : Set (I → ℂ)) = span ℂ (Set.range v) := by
  induction l generalizing v with
  | nil =>
    simp only [collect, Finset.coe_empty, span_empty]
    refine ⟨linearIndepOn_empty _ _, (eq_bot_iff.mpr ?_).symm⟩
    intro x hx
    rw [sep x hx (by simp)]
    exact zero_mem _
  | cons i l ih =>
    let g : (I → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
    have res := ih (cut v g) (by
      rw [step]
      intro x hx hz
      apply sep x hx.1
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact LinearMap.mem_ker.mp hx.2
      · exact hz k hk)
    rw [step] at res
    cases h : pivot g v with
    | none =>
      have e : cut v g = v := by simp [cut, h]
      have s := step v g
      rw [e] at s
      rw [e, ← s] at res
      simpa only [collect, show LinearMap.proj i = g from rfl, h] using res
    | some j =>
      have hj := nonzero v g h
      have e : collect (i :: l) v = insert (v j) (collect l (cut v g)) := by
        simp only [collect, cut, show LinearMap.proj i = g from rfl, h]
      rw [e, Finset.coe_insert]
      constructor
      · apply res.1.insert
        rw [Set.image_id, res.2]
        exact fun hx => hj (LinearMap.mem_ker.mp hx.2)
      · rw [span_insert, res.2]
        have hv : v j ∈ span ℂ (Set.range v) := subset_span (Set.mem_range_self j)
        refine le_antisymm (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr hv)) inf_le_left) ?_
        intro x hx
        refine mem_sup.mpr ⟨(g x / g (v j)) • v j, smul_mem _ _ (mem_span_singleton_self _),
          x - (g x / g (v j)) • v j, ⟨sub_mem hx (smul_mem _ _ hv), ?_⟩, by abel⟩
        simp [LinearMap.mem_ker, hj]
 
lemma finish {C : Type} [Fintype C] (t : C → (I → ℂ) →ₗ[ℂ] ℂ) :
    let w := (Finset.univ.toList.map t).foldl cut v
    LinearIndepOn ℂ id (collect Finset.univ.toList w : Set (I → ℂ)) ∧
    span ℂ (collect Finset.univ.toList w : Set (I → ℂ)) =
      span ℂ (Set.range v) ⊓ ⨅ c, LinearMap.ker (t c) := by
  intro w
  have b := basis w Finset.univ.toList (fun x _ hx => funext fun i => hx i (by simp))
  refine ⟨b.1, b.2.trans ?_⟩
  ext x
  unfold w
  rw [fold, mem_inf, mem_iInf]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    LinearMap.mem_ker]
  grind

end OMA.Aux_mo_280855

open OMA.S_mo_280855 OMA.Aux_mo_280855 Submodule
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_280855.main := by
  intro n μ _
  exact finish (young μ n) (traceEq μ n)
