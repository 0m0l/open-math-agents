import OMAStatements.S_mse_391917
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.PrimitiveElement

open scoped BigOperators

namespace OMA.Mse391917

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem exists_coefficient (S : Finset (IntermediateField k F)) (C : Finset k)
    (hcard : S.card < C.card) (a b : F) :
    ∃ t ∈ C, ∀ M ∈ S, b ∉ M → a + algebraMap k F t * b ∉ M := by
  classical
  by_contra! h
  have hbad (t : C) :
      ∃ M : S, b ∉ (M : IntermediateField k F) ∧
        a + algebraMap k F t.val * b ∈ (M : IntermediateField k F) := by
    obtain ⟨M, hM, hb, ht⟩ := h t.val t.property
    exact ⟨⟨M, hM⟩, hb, ht⟩
  choose bad hbad using hbad
  have hinj : Function.Injective bad := by
    intro t u heq
    apply Subtype.ext
    by_contra hne
    let M : IntermediateField k F := (bad t).val
    have ht : a + algebraMap k F t.val * b ∈ M := (hbad t).2
    have hu : a + algebraMap k F u.val * b ∈ M := by
      rw [show M = (bad u).val from congrArg Subtype.val heq]
      exact (hbad u).2
    have hd : algebraMap k F (t.val - u.val) * b ∈ M := by
      convert M.sub_mem ht hu using 1
      rw [map_sub]
      ring
    have hn : algebraMap k F (t.val - u.val) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap k F).injective).2 (sub_ne_zero.mpr hne)
    exact (hbad t).1 (by
      simpa only [mul_div_cancel_left₀ b hn] using
        M.div_mem hd (M.algebraMap_mem (t.val - u.val)))
  exact (not_le_of_gt hcard) (Finset.card_le_card_of_injective hinj)

theorem exists_combination (S : Finset (IntermediateField k F)) (C : Finset k)
    (hcard : S.card < C.card) (r : ℕ) (g : Fin (r + 1) → F) :
    ∃ c : Fin (r + 1) → k,
      c 0 = 1 ∧ (∀ i, i ≠ 0 → c i ∈ C) ∧
      ∀ M ∈ S, (∃ i, g i ∉ M) →
        (∑ i, algebraMap k F (c i) * g i) ∉ M := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, rfl, ?_, ?_⟩
    · intro i hi
      exact (hi (Fin.fin_one_eq_zero i)).elim
    · rintro M _ ⟨i, hi⟩
      simpa [Fin.fin_one_eq_zero i] using hi
  | succ r ih =>
    obtain ⟨c, hc₀, hc, hav⟩ := ih (fun i => g i.castSucc)
    let a := ∑ i, algebraMap k F (c i) * g i.castSucc
    let b := g (Fin.last (r + 1))
    obtain ⟨t, ht, htav⟩ := exists_coefficient S C hcard a b
    refine ⟨Fin.snoc c t, ?_, ?_, ?_⟩
    · simpa only [Fin.snoc_apply_zero] using hc₀
    · intro i hi
      refine Fin.lastCases ?_ (fun j hj => ?_) i hi
      · intro _
        simpa only [Fin.snoc_last] using ht
      · rw [Fin.snoc_castSucc]
        exact hc j (fun e => hj (by simp [e]))
    · intro M hM hg
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      change a + algebraMap k F t * b ∉ M
      by_cases hb : b ∈ M
      · have ha : a ∉ M := by
          apply hav M hM
          obtain ⟨i, hi⟩ := hg
          refine Fin.lastCases ?_ (fun j hj => ⟨j, hj⟩) i hi
          intro h
          exact (h hb).elim
        intro h
        have hm := M.sub_mem h (M.mul_mem (M.algebraMap_mem t) hb)
        exact ha (by simpa only [add_sub_cancel_right] using hm)
      · exact htav M hM hb

end OMA.Mse391917

theorem OMA.solution : type_of% @OMA.S_mse_391917.main := by
  intro k F _ _ _ S hS
  constructor
  · intro C hcard r g hg
    have hout (M : IntermediateField k F) (hM : M ∈ S) : ∃ i, g i ∉ M := by
      by_contra! h
      have hle : IntermediateField.adjoin k (Set.range g) ≤ M :=
        IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
      exact (hS M).mp hM (top_le_iff.mp (hg ▸ hle))
    obtain ⟨c, hc₀, hc, hav⟩ := OMA.Mse391917.exists_combination S C hcard r g
    refine ⟨c, hc₀, hc, ?_⟩
    by_contra h
    let x := ∑ i, algebraMap k F (c i) * g i
    let M := IntermediateField.adjoin k {x}
    have hM : M ∈ S := (hS M).mpr h
    exact hav M hM (hout M hM) (IntermediateField.mem_adjoin_simple_self k x)
  · intro hk hF
    have : Finite F := Module.finite_of_finite k
    obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top k F
    refine ⟨inferInstance, α, ?_, hα⟩
    intro M hM hmem
    have hle : IntermediateField.adjoin k {α} ≤ M :=
      IntermediateField.adjoin_le_iff.mpr (by simpa using hmem)
    exact (hS M).mp hM (top_le_iff.mp (hα ▸ hle))
