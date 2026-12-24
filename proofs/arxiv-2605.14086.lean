import OMAStatements.S_arxiv_2605_14086
import Mathlib

open OMA.S_arxiv_2605_14086

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_14086.main := by
  have hRefl : ∀ U : Ultrafilter ℕ, rkLe U U := fun U => ⟨id, Ultrafilter.map_id U⟩
  have hTrans : ∀ U V W : Ultrafilter ℕ, rkLe U V → rkLe V W → rkLe U W := by
    rintro U V W ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f ∘ g, by rw [Ultrafilter.map_map]⟩
  have hConst : ∀ (n : ℕ) (G : Ultrafilter ℕ), Ultrafilter.map (fun _ : ℕ => n) G = pure n := by
    intro n G
    ext A
    rw [Ultrafilter.mem_map, Ultrafilter.mem_pure]
    by_cases h : n ∈ A
    · have hp : (fun _ : ℕ => n) ⁻¹' A = Set.univ := by ext x; simp [h]
      rw [hp]
      exact ⟨fun _ => h, fun _ => Filter.univ_mem⟩
    · have hp : (fun _ : ℕ => n) ⁻¹' A = ∅ := by ext x; simp [h]
      rw [hp]
      exact ⟨fun hem => False.elim (G.empty_notMem hem), fun hn => False.elim (h hn)⟩
  have hMinChar : ∀ F : Ultrafilter ℕ,
      (∀ G : Ultrafilter ℕ, rkLe F G) ↔ (⋂₀ {A : Set ℕ | A ∈ F}).Nonempty := by
    intro F
    constructor
    · intro hle
      obtain ⟨f, hf⟩ := hle (pure 0)
      refine ⟨f 0, ?_⟩
      intro A hA
      have hA' : A ∈ Ultrafilter.map f (pure 0) := by rwa [hf]
      have hA'' : A ∈ (pure (f 0) : Ultrafilter ℕ) := by
        simpa [Ultrafilter.map_pure] using hA'
      exact hA''
    · rintro ⟨n, hn⟩ G
      have hFeq : F = pure n := by
        ext A
        constructor
        · intro hA
          exact hn A hA
        · intro hna
          by_contra hnot
          have hcompl : Aᶜ ∈ F := F.compl_mem_iff_notMem.mpr hnot
          exact (hn Aᶜ hcompl) hna
      exact ⟨fun _ => n, by rw [hFeq, hConst]⟩
  have hM : ∀ G : Ultrafilter ℕ, rkLe (pure 0) G := fun G => ⟨fun _ => 0, hConst 0 G⟩
  refine ⟨hRefl, hTrans, pure 0, hM, ?_⟩
  intro F
  refine ⟨?_, hMinChar F⟩
  rw [← hMinChar F]
  constructor
  · intro hEq G
    exact hTrans F (pure 0) G hEq.1 (hM G)
  · intro hAll
    exact ⟨hAll (pure 0), hM F⟩
