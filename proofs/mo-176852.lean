import OMAStatements.S_mo_176852
import Mathlib

namespace OMA.W276d

open OMA.S_mo_176852

theorem part1 : ∀ {ι κ : Type} [Fintype ι] (r : ℕ) (color : ι → κ) (a : ι → Fin r),
      smallColors color r → rainbow color a →
      ∃ b : ι → Fin r, (∀ i, b i ≠ a i) ∧
        ∀ f : ι → Fin r, inJoin a b f → rainbow color f := by
  intro ι κ _ r color a hs ha
  classical
  let S : κ → Finset (Fin r) := fun c => (Finset.univ.filter (fun i => color i = c)).image a
  have hemb : ∀ c : κ, Nonempty ({i // color i = c} ↪ {j : Fin r // j ∈ (S c)ᶜ}) := by
    intro c
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    have h1 : (S c).card ≤ Fintype.card {i // color i = c} := by
      rw [Fintype.card_subtype]; exact Finset.card_image_le
    have h2 := hs c
    rw [Nat.card_eq_fintype_card] at h2
    omega
  let e : ∀ c, {i // color i = c} ↪ {j : Fin r // j ∈ (S c)ᶜ} := fun c => (hemb c).some
  let b : ι → Fin r := fun i => (e (color i) ⟨i, rfl⟩).1
  have hb : ∀ i c (h : color i = c), b i = (e c ⟨i, h⟩).1 := by
    intro i c h; subst h; rfl
  have hbS : ∀ i j, color j = color i → b i ≠ a j := by
    intro i j hij heq
    have := (e (color i) ⟨i, rfl⟩).2
    rw [Finset.mem_compl] at this
    apply this
    show b i ∈ S (color i)
    rw [heq]
    exact Finset.mem_image.2 ⟨j, by simp [hij], rfl⟩
  have hbinj : ∀ i j, color i = color j → b i = b j → i = j := by
    intro i j hij hbij
    rw [hb i (color j) hij, hb j (color j) rfl] at hbij
    have := (e (color j)).injective (Subtype.ext hbij)
    exact congrArg Subtype.val this
  refine ⟨b, fun i => hbS i i rfl, ?_⟩
  intro f hf i j hc hfij
  rcases hf i with hi | hi <;> rcases hf j with hj | hj <;> rw [hi, hj] at hfij
  · exact ha i j hc hfij
  · exact absurd hfij.symm (hbS j i hc)
  · exact absurd hfij (hbS i j hc.symm)
  · exact hbinj i j hc hfij

theorem swap_fin2 : ∀ u v : Fin 2, v ≠ u → Equiv.swap (0 : Fin 2) 1 u = v := by decide

theorem part2 : (∃ (x : Fin 3 → ℝ) (a : Fin 3 → Fin 2),
      Function.Injective x ∧ smallColors (id : Fin 3 → Fin 3) 2 ∧ rainbow id a ∧
      (∃ z, partitionPoint x a z) ∧
      ∀ b : Fin 3 → Fin 2, (∀ i, b i ≠ a i) →
        ∃ σ : Equiv.Perm (Fin 2), σ ∘ a ≠ a ∧ inJoin a b (σ ∘ a)) := by
  refine ⟨![-1, 0, 1], ![0, 1, 0], ?_, ?_, ?_, ⟨0, ?_⟩, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num at h)
  · intro c
    have : Nat.card {i : Fin 3 // id i = c} = 1 := by
      simp
    rw [this]
  · intro i j h _; exact h
  · intro j
    fin_cases j
    · have hseg : (0 : ℝ) ∈ segment ℝ (-1) 1 := by
        rw [segment_eq_Icc (by norm_num)]; norm_num
      refine segment_subset_convexHull ?_ ?_ hseg
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
    · apply subset_convexHull
      exact ⟨1, by simp, by simp⟩
  · intro b hb
    refine ⟨Equiv.swap 0 1, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · intro i
      right
      exact swap_fin2 _ _ (hb i)

end OMA.W276d

theorem OMA.solution : type_of% @OMA.S_mo_176852.main := ⟨OMA.W276d.part1, OMA.W276d.part2⟩
