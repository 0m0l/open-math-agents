import OMAReductions.R_mo_429783_R1

open Finset OMA.S_mo_429783

lemma S_eq_sqrt (x : ℕ) :
    S x = ∑ p ∈ (range (x.sqrt + 1)).filter Nat.Prime, p := by
  unfold S
  congr 1
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, hp, hx⟩
    refine ⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hx), hp⟩
  · rintro ⟨hlt, hp⟩
    have h1 : p ≤ x.sqrt := Nat.le_of_lt_succ hlt
    have h2 : p ^ 2 ≤ x := Nat.le_sqrt'.mp h1
    have h3 : p ≤ x := le_trans h1 (Nat.sqrt_le_self x)
    exact ⟨Nat.lt_succ_of_le h3, hp, h2⟩

theorem OMA.solution : OMA.R_mo_429783_R1.H2 := by
  intro n
  let T : ℕ → ℕ := fun s => ∑ p ∈ (range (s + 1)).filter Nat.Prime, p
  have himg : ((Icc 1 n).filter fun x => S x = x.primeCounting).image Nat.primeCounting ⊆
      (range (n.sqrt + 1)).image T := by
    intro k hk
    rw [mem_image] at hk ⊢
    obtain ⟨x, hx, rfl⟩ := hk
    rw [mem_filter, mem_Icc] at hx
    refine ⟨x.sqrt, ?_, ?_⟩
    · rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hx.1.2)
    · rw [← hx.2, S_eq_sqrt]
  calc _ ≤ ((range (n.sqrt + 1)).image T).card := card_le_card himg
    _ ≤ (range (n.sqrt + 1)).card := card_image_le
    _ = n.sqrt + 1 := card_range _
