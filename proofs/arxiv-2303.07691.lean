import OMAStatements.S_arxiv_2303_07691

open Set
open scoped Pointwise

namespace OMA_Helpers

open OMA.S_arxiv_2303_07691

theorem intermediate_mono {X : Type*} {α β : Set X → Set X}
    (hα : Monotone α) (hβ : Monotone β) (finite : Bool) :
    Monotone (intermediate α β finite) := by
  intro A B hAB z hz D hD hDF
  let E : ℕ → Set X := fun n => D n ∩ A
  have hE : (⋃ n, E n) = A := by
    ext y
    simp only [mem_iUnion, E, mem_inter_iff]
    constructor
    · rintro ⟨n, _, hy⟩
      exact hy
    · intro hy
      have hyB := hAB hy
      rw [← hD, mem_iUnion] at hyB
      obtain ⟨n, hn⟩ := hyB
      exact ⟨n, hn, hy⟩
  have hEF : finite = true → ∃ N : ℕ, ∀ n ≥ N, E n = ∅ := by
    intro hf
    obtain ⟨N, hN⟩ := hDF hf
    exact ⟨N, fun n hn => by simp [E, hN n hn]⟩
  exact hβ (iUnion_mono fun n => hα (show E n ⊆ D n from inter_subset_left))
    (hz E hE hEF)

theorem intermediate_add_mem {X : Type*} [AddCommGroup X] {α β : Set X → Set X}
    (hα : ∀ x A, α (OMA.S_arxiv_2303_07691.translate x A) = OMA.S_arxiv_2303_07691.translate x (α A))
    (hβ : ∀ x A, β (OMA.S_arxiv_2303_07691.translate x A) = OMA.S_arxiv_2303_07691.translate x (β A))
    {finite : Bool} (x : X) {A : Set X} {z : X}
    (hz : z ∈ intermediate α β finite A) :
    x + z ∈ intermediate α β finite (OMA.S_arxiv_2303_07691.translate x A) := by
  intro E hE hEF
  let D : ℕ → Set X := fun n => (x + ·) ⁻¹' E n
  have hD : (⋃ n, D n) = A := by
    ext y
    rw [mem_iUnion]
    change (∃ n, x + y ∈ E n) ↔ y ∈ A
    rw [← mem_iUnion, hE]
    change x + y ∈ (x + ·) '' A ↔ y ∈ A
    constructor
    · rintro ⟨w, hw, he⟩
      rwa [add_left_cancel he] at hw
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hDF : finite = true → ∃ N : ℕ, ∀ n ≥ N, D n = ∅ := by
    intro hf
    obtain ⟨N, hN⟩ := hEF hf
    exact ⟨N, fun n hn => by simp [D, hN n hn]⟩
  have hDE (n : ℕ) : OMA.S_arxiv_2303_07691.translate x (D n) = E n := by
    ext y
    change y ∈ (x + ·) '' D n ↔ y ∈ E n
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hy
      have he : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
      refine ⟨y - x, ?_, he⟩
      change x + (y - x) ∈ E n
      rwa [he]
  have hCover : OMA.S_arxiv_2303_07691.translate x (⋃ n, α (D n)) = ⋃ n, α (E n) := by
    change ((x + ·) '' (⋃ n, α (D n))) = ⋃ n, α (E n)
    rw [image_iUnion]
    apply iUnion_congr
    intro n
    change OMA.S_arxiv_2303_07691.translate x (α (D n)) = α (E n)
    rw [← hα, hDE]
  rw [← hCover, hβ]
  exact ⟨z, hz D hD hDF, rfl⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_07691.main := by
  intro 𝕜 X _ _ _ α β _ _ _ _ hαMono hβUnion _ hαTr hβTr finite A B
  have hβMono : Monotone β := by
    intro C D hCD
    have h := hβUnion C D
    rw [union_eq_right.mpr hCD] at h
    rw [h]
    exact subset_union_left
  have hm := OMA_Helpers.intermediate_mono hαMono hβMono finite
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hSub : OMA.S_arxiv_2303_07691.translate a B ⊆
      OMA.S_arxiv_2303_07691.intermediate α β finite (A + B) := by
    rintro _ ⟨y, hy, rfl⟩
    have hSubA : OMA.S_arxiv_2303_07691.translate y A ⊆ A + B := by
      rintro _ ⟨x, hx, rfl⟩
      change y + x ∈ A + B
      rw [add_comm y x]
      exact add_mem_add hx hy
    change a + y ∈ _
    rw [add_comm a y]
    exact hm hSubA (OMA_Helpers.intermediate_add_mem hαTr hβTr y ha)
  exact hm hSub (OMA_Helpers.intermediate_add_mem hαTr hβTr a hb)
