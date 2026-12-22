import OMAStatements.S_mo_166228
import Mathlib

namespace OMA.S_mo_166228

section Proof

private lemma not_mem_convexHull_of_linear {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (a b c : ℝ) (hS : ∀ q ∈ S, a * q.1 + b * q.2 ≤ c) (hp : c < a * p.1 + b * p.2) :
    p ∉ convexHull ℝ S := by
  intro hmem
  have hconv : Convex ℝ {q : ℝ × ℝ | a * q.1 + b * q.2 ≤ c} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hx hy ⊢
    have hlin : a * (u * x.1 + v * y.1) + b * (u * x.2 + v * y.2) =
        u * (a * x.1 + b * x.2) + v * (a * y.1 + b * y.2) := by ring
    rw [hlin]
    calc u * (a * x.1 + b * x.2) + v * (a * y.1 + b * y.2)
        ≤ u * c + v * c := add_le_add (mul_le_mul_of_nonneg_left hx hu)
          (mul_le_mul_of_nonneg_left hy hv)
      _ = c := by rw [← add_mul, huv, one_mul]
  have hsub : convexHull ℝ S ⊆ {q : ℝ × ℝ | a * q.1 + b * q.2 ≤ c} :=
    convexHull_min hS hconv
  have hle : a * p.1 + b * p.2 ≤ c := hsub hmem
  linarith

private lemma mem_convexHull_of_seg {S : Set (ℝ × ℝ)} {p q r : ℝ × ℝ}
    (hq : q ∈ S) (hr : r ∈ S) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hp : u • q + v • r = p) : p ∈ convexHull ℝ S := by
  rw [← hp]
  exact convex_convexHull ℝ S (subset_convexHull ℝ S hq) (subset_convexHull ℝ S hr) hu hv huv

private theorem solution_aux :
    (∀ p ∈ G₁, IsCorner G₁ p) ∧ (∀ p ∈ G₂, IsCorner G₂ p) ∧
      ∀ p ∈ ({(1, 0), (1, 1), (2, 0), (2, 1)} : Set (ℝ × ℝ)), ¬ IsCorner (G₁ ∪ G₂) p := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · refine not_mem_convexHull_of_linear (-1) (-1) (-1) ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine not_mem_convexHull_of_linear 1 (-1) 0 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine not_mem_convexHull_of_linear 1 1 1 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine not_mem_convexHull_of_linear (-1) 1 0 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp
    refine ⟨hp, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · refine not_mem_convexHull_of_linear (-1) (-1) (-3) ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine not_mem_convexHull_of_linear 1 (-1) 2 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine not_mem_convexHull_of_linear 1 1 3 ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine not_mem_convexHull_of_linear (-1) 1 (-2) ?_ (by norm_num)
      rintro q ⟨hq, hne⟩
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp hcorner
    apply hcorner.2
    rcases hp with rfl | rfl | rfl | rfl
    · refine mem_convexHull_of_seg (q := (0, 0)) (r := (3, 0)) ?_ ?_ (2 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by ext <;> norm_num)
      · exact ⟨Or.inl (by simp [G₁]), by simp⟩
      · exact ⟨Or.inr (by simp [G₂]), by simp⟩
    · refine mem_convexHull_of_seg (q := (0, 1)) (r := (3, 1)) ?_ ?_ (2 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by ext <;> norm_num)
      · exact ⟨Or.inl (by simp [G₁]), by simp⟩
      · exact ⟨Or.inr (by simp [G₂]), by simp⟩
    · refine mem_convexHull_of_seg (q := (0, 0)) (r := (3, 0)) ?_ ?_ (1 / 3) (2 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by ext <;> norm_num)
      · exact ⟨Or.inl (by simp [G₁]), by simp⟩
      · exact ⟨Or.inr (by simp [G₂]), by simp⟩
    · refine mem_convexHull_of_seg (q := (0, 1)) (r := (3, 1)) ?_ ?_ (1 / 3) (2 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by ext <;> norm_num)
      · exact ⟨Or.inl (by simp [G₁]), by simp⟩
      · exact ⟨Or.inr (by simp [G₂]), by simp⟩

end Proof

end OMA.S_mo_166228

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := OMA.S_mo_166228.solution_aux
