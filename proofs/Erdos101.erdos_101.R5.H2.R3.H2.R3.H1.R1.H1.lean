-- Adapted from merged Apache-2.0 proofs/Erdos101.erdos_101.R5.H2.R3.H2.R3.H1.lean
import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1
import Mathlib

namespace OMAProofR5H1R1H1

open scoped Classical

private lemma exists_tuple {α : Type} (V W : Finset α) (P : α → Prop)
    (hcard : (V.filter P).card = 4) (hW : ∃ x ∈ W, x ∈ V ∧ P x) :
    ∃ p : Fin 4 → α, Function.Injective p ∧ (∀ i, p i ∈ V) ∧ p 0 ∈ W ∧ ∀ i, P (p i) := by
  obtain ⟨x0, hx0W, hx0V, hx0P⟩ := hW
  have hx0_mem : x0 ∈ V.filter P := Finset.mem_filter.mpr ⟨hx0V, hx0P⟩
  have h3 : ((V.filter P).erase x0).card = 3 := by
    rw [Finset.card_erase_of_mem hx0_mem, hcard]
  obtain ⟨x1, x2, x3, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp h3
  have hm : ∀ y ∈ ({x1, x2, x3} : Finset α), y ≠ x0 ∧ y ∈ V ∧ P y := by
    intro y hy
    rw [← heq] at hy
    obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyV, hyP⟩ := Finset.mem_filter.mp hf
    exact ⟨hne, hyV, hyP⟩
  have h1 := hm x1 (by simp)
  have h2 := hm x2 (by simp)
  have h3' := hm x3 (by simp)
  refine ⟨![x0, x1, x2, x3], ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i
    fin_cases i
    · exact hx0V
    · exact h1.2.1
    · exact h2.2.1
    · exact h3'.2.1
  · exact hx0W
  · intro i
    fin_cases i
    · exact hx0P
    · exact h1.2.2
    · exact h2.2.2
    · exact h3'.2.2

theorem main : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1.H1 := by
  intro α β V W A r hblocks hlin
  by_cases hA : A.Nonempty
  · obtain ⟨b0, hb0⟩ := hA
    have hspec : ∀ b ∈ A, ∃ p : Fin 4 → α,
        Function.Injective p ∧ (∀ i, p i ∈ V) ∧ p 0 ∈ W ∧ ∀ i, r (p i) b := fun b hb =>
      exists_tuple V W (fun x => r x b) (hblocks b hb).1 (hblocks b hb).2
    let f : β → (Fin 4 → α) := fun b =>
      if h : b ∈ A then (hspec b h).choose else (hspec b0 hb0).choose
    have hf_prop : ∀ b ∈ A, Function.Injective (f b) ∧ (∀ i, f b i ∈ V) ∧
        f b 0 ∈ W ∧ ∀ i, r (f b i) b := by
      intro b hb
      simp only [f, dif_pos hb]
      exact (hspec b hb).choose_spec
    have huniq : ∀ b ∈ A, ∀ c ∈ A, ∀ i j : Fin 4, i < j →
        f b i = f c i → f b j = f c j → b = c := by
      intro b hb c hc i j hij hi hj
      have hne : f b i ≠ f b j := fun h => hij.ne ((hf_prop b hb).1 h)
      exact hlin b hb c hc (f b i) ((hf_prop b hb).2.1 i) (f b j) ((hf_prop b hb).2.1 j)
        hne ((hf_prop b hb).2.2.2 i) ((hf_prop b hb).2.2.2 j)
        (hi ▸ (hf_prop c hc).2.2.2 i) (hj ▸ (hf_prop c hc).2.2.2 j)
    have hfinj : Set.InjOn f (A : Set β) := by
      intro b hb c hc heq
      have h0 : f b 0 = f c 0 := congrFun heq 0
      have h1 : f b 1 = f c 1 := congrFun heq 1
      exact huniq b (Finset.mem_coe.mp hb) c (Finset.mem_coe.mp hc) 0 1 (by decide) h0 h1
    refine ⟨A.image f, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hfinj]
    · intro p hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hinj, hV, hW0, hr⟩ := hf_prop b hb
      exact ⟨hinj, hV, hW0, b, hb, hr⟩
    · intro p hp q hq i j hij hi hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
      rw [huniq b hb c hc i j hij hi hj]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    refine ⟨∅, by simp, by simp, by simp⟩

end OMAProofR5H1R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1.H1 := OMAProofR5H1R1H1.main
