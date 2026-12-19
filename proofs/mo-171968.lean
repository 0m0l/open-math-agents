import OMAStatements.S_mo_171968
import Mathlib

open OMA.S_mo_171968


theorem OMA.solution : type_of% @OMA.S_mo_171968.main := by
  intro k S _ z hz X hX hcl
  classical
  have key : ∀ u v b : S, (u * v) * b = z := fun u v b => hz u v b
  have key2 : ∀ a u v : S, a * (u * v) = z := fun a u v => by rw [← mul_assoc]; exact hz a u v
  have hzz : z = z * z * z := (hz z z z).symm
  set T : Finset S := X ∪ (X ×ˢ X).image (fun p => p.1 * p.2) ∪ {z} with hT
  have hzT : z ∈ T := by simp [hT]
  have hprod : ∀ b ∈ T, b ∉ X → ∃ u v : S, b = u * v := by
    intro b hb hbX
    simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_singleton] at hb
    rcases hb with (hb | ⟨p, _, hp⟩) | hb
    · exact absurd hb hbX
    · exact ⟨p.1, p.2, hp.symm⟩
    · rw [hb]; exact ⟨_, _, hzz⟩
  let U : Subsemigroup S :=
    { carrier := (T : Set S)
      mul_mem' := by
        intro a b ha hb
        by_cases haX : a ∈ X
        · by_cases hbX : b ∈ X
          · show a * b ∈ T
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haX, hbX⟩, rfl⟩))
          · obtain ⟨u, v, rfl⟩ := hprod b hb hbX
            rw [key2]; exact hzT
        · obtain ⟨u, v, rfl⟩ := hprod a ha haX
          rw [key]; exact hzT }
  have hle : Subsemigroup.closure (X : Set S) ≤ U :=
    Subsemigroup.closure_le.mpr fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hall : ∀ s : S, s ∈ T := by
    intro s
    have hs : s ∈ Subsemigroup.closure (X : Set S) := by rw [hcl]; exact Subsemigroup.mem_top s
    exact hle hs
  have hsurj : Function.Surjective (fun x : T => (x : S)) := fun s => ⟨⟨s, hall s⟩, rfl⟩
  haveI : Finite S := Finite.of_surjective _ hsurj
  refine ⟨inferInstance, ?_⟩
  have h1 : Nat.card S ≤ Nat.card T := Nat.card_le_card_of_surjective _ hsurj
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  have h2 : T.card ≤ X.card + ((X ×ˢ X).image (fun p => p.1 * p.2)).card + 1 := by
    have a1 := Finset.card_union_le (X ∪ (X ×ˢ X).image (fun p => p.1 * p.2)) {z}
    have a2 := Finset.card_union_le X ((X ×ˢ X).image (fun p => p.1 * p.2))
    rw [Finset.card_singleton] at a1
    rw [hT]; omega
  have h3 := Finset.card_image_le (s := X ×ˢ X) (f := fun p => p.1 * p.2)
  rw [Finset.card_product] at h3
  have h4 : X.card * X.card ≤ k * k := Nat.mul_le_mul hX hX
  rw [sq]
  linarith
