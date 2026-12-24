import OMAStatements.S_mo_171968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_171968.main := by
  classical
  intro k S _ z hz X hX hcl
  have hzb : ∀ b : S, z * b = z := by
    intro b
    have h1 : z * z * z = z := hz z z z
    calc z * b = (z * z * z) * b := by rw [h1]
      _ = z := hz (z * z) z b
  have hbz : ∀ a : S, a * z = z := by
    intro a
    have h1 : z * z * z = z := hz z z z
    calc a * z = a * (z * z * z) := by rw [h1]
      _ = (a * z * z) * z := by simp [mul_assoc]
      _ = z := hz _ _ _
  let T : Finset S := X ∪ Finset.image₂ (· * ·) X X ∪ {z}
  have hT : ∀ s : S, s ∈ T := by
    intro s
    have hs : s ∈ Subsemigroup.closure (X : Set S) := by rw [hcl]; trivial
    induction hs using Subsemigroup.closure_induction with
    | mem x hx =>
      have hx' : x ∈ X := hx
      simp [T, hx']
    | mul a b _ _ ha hb =>
      simp only [T, Finset.mem_union, Finset.mem_image₂, Finset.mem_singleton] at ha hb ⊢
      rcases ha with (ha | ⟨x, hx, y, hy, rfl⟩) | rfl
      · rcases hb with (hb | ⟨x, hx, y, hy, rfl⟩) | rfl
        · exact Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩)
        · right; rw [← mul_assoc]; exact hz _ _ _
        · right; exact hbz _
      · right; exact hz _ _ _
      · right; exact hzb _
  have hfin : Finite S := by
    refine Finite.of_surjective (fun t : T => (t : S)) (fun s => ⟨⟨s, hT s⟩, rfl⟩)
  refine ⟨hfin, ?_⟩
  have : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card S = (Finset.univ : Finset S).card := rfl
    _ ≤ T.card := Finset.card_le_card (fun s _ => hT s)
    _ ≤ (X ∪ Finset.image₂ (· * ·) X X).card + 1 := Finset.card_union_le _ _ |>.trans (by simp)
    _ ≤ X.card + (Finset.image₂ (· * ·) X X).card + 1 := by
        have := Finset.card_union_le X (Finset.image₂ (· * ·) X X); omega
    _ ≤ k + k ^ 2 + 1 := by
        have h2 : (Finset.image₂ (· * ·) X X).card ≤ X.card * X.card := Finset.card_image₂_le _ _ _
        have : X.card * X.card ≤ k * k := Nat.mul_le_mul hX hX
        nlinarith
    _ = k ^ 2 + k + 1 := by ring
