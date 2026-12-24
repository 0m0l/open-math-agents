import OMAStatements.S_mse_391917
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mse_391917
open IntermediateField

namespace OMA.P_mse_391917

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma pick (S : Finset (IntermediateField k F)) (C : Finset k)
    (hc : S.card < C.card) (a b : F) :
    ∃ t ∈ C, ∀ M ∈ S, a + t • b ∈ M → a ∈ M ∧ b ∈ M := by
  classical
  have hu (M : IntermediateField k F) (x y : k)
      (hx : a + x • b ∈ M) (hy : a + y • b ∈ M) (hne : x ≠ y) : b ∈ M := by
    have hd := M.sub_mem hx hy
    rw [show (a + x • b) - (a + y • b) = (x - y) • b by rw [sub_smul]; abel] at hd
    have h := M.smul_mem hd (x := (x-y)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h
  have he : ∃ t ∈ C, ∀ M ∈ S, b ∉ M → a + t • b ∉ M := by
    by_contra! h
    have hex (t : C) : ∃ M : S, b ∉ (M : IntermediateField k F) ∧
        a + (t : k) • b ∈ (M : IntermediateField k F) := by
      obtain ⟨M, hm, hb, ht⟩ := h t t.property
      exact ⟨⟨M, hm⟩, hb, ht⟩
    choose f hf using hex
    have hi : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      by_contra hn
      have hy := (hf y).2
      rw [← hxy] at hy
      exact (hf x).1 (hu (f x) x y (hf x).2 hy hn)
    exact hc.not_ge (Finset.card_le_card_of_injective hi)
  obtain ⟨t, ht, h⟩ := he
  refine ⟨t, ht, fun M hm hs => ?_⟩
  have hb : b ∈ M := by
    by_contra hn
    exact h M hm hn hs
  refine ⟨?_, hb⟩
  simpa using M.sub_mem hs (M.smul_mem hb (x := t))

lemma greedy (S : Finset (IntermediateField k F)) (C : Finset k)
    (hc : S.card < C.card) (r : ℕ) (g : Fin (r+1) → F) :
    ∃ c : Fin (r+1) → k, c 0 = 1 ∧
      (∀ i, i ≠ 0 → c i ∈ C) ∧
      (∀ M ∈ S, (∑ i, c i • g i) ∈ M → ∀ i, g i ∈ M) := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, rfl, ?_, ?_⟩
    · intro i hi
      exact (hi ((Fin.eq_zero i))).elim
    · intro M hm hs i
      simpa [Fin.sum_univ_one, (Fin.eq_zero i)] using hs
  | succ r ih =>
    obtain ⟨c, h0, hC, hM⟩ := ih (fun i => g i.castSucc)
    obtain ⟨t, ht, h⟩ := pick S C hc (∑ i, c i • g i.castSucc) (g (Fin.last (r+1)))
    refine ⟨Fin.snoc c t, ?_, ?_, ?_⟩
    · simpa only [Fin.snoc_apply_zero] using h0
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro _
        simpa only [Fin.snoc_last] using ht
      · intro hj
        rw [Fin.snoc_castSucc]
        apply hC
        intro hz
        apply hj
        rw [hz, Fin.castSucc_zero']
    · intro M hm hs
      rw [Fin.sum_univ_castSucc] at hs
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hs
      obtain ⟨ha, hb⟩ := h M hm hs
      intro i
      exact Fin.lastCases hb (fun j => hM M hm ha j) i

end OMA.P_mse_391917

open OMA.P_mse_391917

theorem OMA.solution : type_of% @OMA.S_mse_391917.main := by
  classical
  intro k F _ _ _ S hS
  constructor
  · intro C hc r g hg
    obtain ⟨c, h0, hC, hM⟩ := greedy S C hc r g
    refine ⟨c, h0, hC, ?_⟩
    rw [← show (∑ i, c i • g i) = ∑ i, algebraMap k F (c i) * g i by simp [Algebra.smul_def]]
    let a := ∑ i, c i • g i
    change adjoin k {a} = ⊤
    by_contra hn
    have hm := (hS (adjoin k {a})).mpr hn
    have h : ∀ i, g i ∈ adjoin k {a} :=
      hM _ hm (mem_adjoin_simple_self k a)
    have hle : adjoin k (Set.range g) ≤ adjoin k {a} :=
      adjoin_le_iff.mpr (by rintro x ⟨i, rfl⟩; exact h i)
    rw [hg] at hle
    exact hn (top_le_iff.mp hle)
  · intro hk hF
    let := hk
    let := hF
    have : Finite F := Module.finite_of_finite k
    obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top k F
    refine ⟨inferInstance, a, ?_, ha⟩
    intro M hm hmem
    have hl : adjoin k {a} ≤ M := adjoin_simple_le_iff.mpr hmem
    rw [ha] at hl
    exact (hS M).mp hm (top_le_iff.mp hl)
